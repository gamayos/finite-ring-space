import FrcCore.Theme.KurepaCycles

/-!
# FrcCore.Theme.CountLaw — the reduced forms of a shell, counted (48-monster)

On a prime shell `p = 4κ + 1` the reduced forms `(a, b, c)`, `a c = p + b²`, `−a < 2b ≤ a ≤ c`, number fewer
than `κ/3` once `3·129² ≤ 4p` (`law_of_counts`). The proof is in integers.

- A reduced form has `3a² ≤ 4p` (`form_range`).
- For `0 < a < p` the residues `b` modulo `a` with `a ∣ b² + p` number at most the divisors of `a` (`roots_le`).
  A root `b` is sent to the largest common divisor of `a` and `b − b₀`, with `b₀` a fixed root. The map is
  injective: the divisor and its cofactor share no divisor from `2` on, because `p` is prime and `4` divides no
  `b² + p` on a shell `4κ + 1`. No greatest common divisor of the library is used: the largest common divisor is
  found by search (`lcd`), and coprimality is the form of `FRC.Kurepa.coprime_cancel`.
- The divisors of the numbers up to `A` number at most `L·A` for `A < 2^L` (`divsum_le`), by blocks of divisors
  between powers of two.
- `16 (L + 1) + 1 ≤ A` for `A ≥ 129` with `2^L ≤ A < 2^(L+1)` (`threshold`).

No axioms.
-/

namespace FRC

namespace CountLaw

/-! ## Residues `x % d = 0` -/

theorem factor {d x : Nat} (hd : 0 < d) (h : x % d = 0) : ∃ q, x = d * q := by
  obtain ⟨q, hq⟩ := FRC.Nat.mod_spec d hd x
  rw [h, Nat.add_zero] at hq
  exact ⟨q, hq⟩

theorem mz_add {d x y : Nat} (hd : 0 < d) (hx : x % d = 0) (hy : y % d = 0) : (x + y) % d = 0 := by
  rw [FRC.Nat.add_mod x y d hd, hx, hy]; rfl

theorem mz_mul_right {d x : Nat} (hd : 0 < d) (hx : x % d = 0) (y : Nat) : (x * y) % d = 0 :=
  FRC.Nat.mul_mod_eq_zero_left hd hx

theorem mz_mul_left {d y : Nat} (hd : 0 < d) (hy : y % d = 0) (x : Nat) : (x * y) % d = 0 := by
  rw [Nat.mul_comm]; exact mz_mul_right hd hy x

theorem mz_cancel {d x y : Nat} (hd : 0 < d) (h : (x + y) % d = 0) (hx : x % d = 0) : y % d = 0 :=
  FRC.Kurepa.mod_cancel_left hd (by rw [h, hx])

theorem mz_trans {c a x : Nat} (hc : 0 < c) (ha : 0 < a) (hx : x % a = 0) (hac : a % c = 0) : x % c = 0 := by
  obtain ⟨q, hq⟩ := factor ha hx
  rw [hq]; exact mz_mul_right hc hac q

theorem mod_one_zero (x : Nat) : x % 1 = 0 :=
  Nat.le_antisymm (Nat.le_of_lt_succ (Nat.mod_lt x (Nat.zero_lt_succ 0))) (Nat.zero_le _)

theorem pos_left_of_mul {a d e : Nat} (ha : 0 < a) (h : a = d * e) : 0 < d := by
  cases d with
  | zero => rw [Nat.zero_mul] at h; rw [h] at ha; exact absurd ha (Nat.lt_irrefl 0)
  | succ d => exact Nat.succ_pos d

theorem pos_right_of_mul {a d e : Nat} (ha : 0 < a) (h : a = d * e) : 0 < e :=
  pos_left_of_mul ha (by rw [h, Nat.mul_comm])

/-! ## Counting -/

/-- The number of `k < n` with `P k`. -/
def cnt (P : Nat → Prop) [DecidablePred P] : Nat → Nat
  | 0 => 0
  | n + 1 => cnt P n + (if P n then 1 else 0)

theorem cnt_succ (P : Nat → Prop) [DecidablePred P] (n : Nat) :
    cnt P (n + 1) = cnt P n + (if P n then 1 else 0) := rfl

theorem ind_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    (if p then 1 else 0 : Nat) = (if q then 1 else 0) := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun hq => hp (h.mpr hq))]

theorem cnt_congr {P Q : Nat → Prop} [DecidablePred P] [DecidablePred Q] (n : Nat)
    (h : ∀ k, k < n → (P k ↔ Q k)) : cnt P n = cnt Q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cnt_succ, cnt_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), ind_congr (h n (Nat.lt_succ_self n))]

theorem cnt_remove (Q : Nat → Prop) [DecidablePred Q] (m : Nat) : ∀ M, m < M → Q m →
    cnt (fun x => Q x ∧ x ≠ m) M + 1 = cnt Q M := by
  intro M
  induction M with
  | zero => intro h; exact absurd h (Nat.not_lt_zero m)
  | succ M ih =>
    intro hm hq
    rw [cnt_succ, cnt_succ]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with
    | inr hmM =>
      have e : cnt (fun x => Q x ∧ x ≠ m) M = cnt Q M :=
        cnt_congr M (fun k hk => ⟨fun h => h.1, fun h => ⟨h, fun e => by
          rw [e, hmM] at hk; exact Nat.lt_irrefl M hk⟩⟩)
      have e1 : (if Q M ∧ M ≠ m then 1 else 0 : Nat) = 0 := ite_eq_right (fun h => h.2 hmM.symm)
      have e2 : (if Q M then 1 else 0 : Nat) = 1 := ite_eq_left (hmM ▸ hq)
      rw [e, e1, e2]
    | inl hlt =>
      have e : (if Q M ∧ M ≠ m then 1 else 0 : Nat) = (if Q M then 1 else 0) :=
        ind_congr ⟨fun h => h.1, fun h => ⟨h, fun e => by rw [e] at hlt; exact Nat.lt_irrefl m hlt⟩⟩
      rw [e, Nat.add_right_comm, ih hlt hq]

/-- The pigeonhole: an injection of the indices of `P` below `n` into the indices of `Q` below `M`. -/
theorem cnt_inj (f : Nat → Nat) (M : Nat) : ∀ (n : Nat) (P : Nat → Prop) [DecidablePred P] (Q : Nat → Prop)
    [DecidablePred Q], (∀ k, k < n → P k → f k < M ∧ Q (f k)) →
    (∀ j k, j < n → k < n → P j → P k → f j = f k → j = k) → cnt P n ≤ cnt Q M := by
  intro n
  induction n with
  | zero => intro P _ Q _ _ _; exact Nat.zero_le _
  | succ n ih =>
    intro P _ Q _ hf hinj
    rw [cnt_succ]
    have hf' : ∀ k, k < n → P k → f k < M ∧ Q (f k) := fun k hk hp => hf k (Nat.lt_succ_of_lt hk) hp
    have hinj' : ∀ j k, j < n → k < n → P j → P k → f j = f k → j = k :=
      fun j k hj hk => hinj j k (Nat.lt_succ_of_lt hj) (Nat.lt_succ_of_lt hk)
    by_cases hp : P n
    · obtain ⟨hm, hq⟩ := hf n (Nat.lt_succ_self n) hp
      have h1 : cnt P n ≤ cnt (fun x => Q x ∧ x ≠ f n) M := by
        apply ih P (fun x => Q x ∧ x ≠ f n)
        · intro k hk hpk
          obtain ⟨h2, h3⟩ := hf' k hk hpk
          refine ⟨h2, h3, fun e => ?_⟩
          have e' := hinj k n (Nat.lt_succ_of_lt hk) (Nat.lt_succ_self n) hpk hp e
          rw [e'] at hk; exact Nat.lt_irrefl n hk
        · exact hinj'
      rw [ite_eq_left hp, ← cnt_remove Q (f n) M hm hq]
      exact Nat.add_le_add_right h1 1
    · rw [ite_eq_right hp]; exact ih P Q hf' hinj'

theorem cnt_exists (P : Nat → Prop) [DecidablePred P] : ∀ n, 0 < cnt P n → ∃ k, k < n ∧ P k := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (Nat.lt_irrefl 0)
  | succ n ih =>
    intro h
    by_cases hp : P n
    · exact ⟨n, Nat.lt_succ_self n, hp⟩
    · rw [cnt_succ, ite_eq_right hp] at h
      obtain ⟨k, hk, hpk⟩ := ih h
      exact ⟨k, Nat.lt_succ_of_lt hk, hpk⟩

/-! ## The largest common divisor, by search -/

/-- The largest `d ≤ n` that divides `a` and `u`, and `0` when there is none. -/
def lcd (u a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if a % (n + 1) = 0 ∧ u % (n + 1) = 0 then n + 1 else lcd u a n

theorem lcd_le (u a : Nat) : ∀ n, lcd u a n ≤ n := by
  intro n
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    show (if a % (n + 1) = 0 ∧ u % (n + 1) = 0 then n + 1 else lcd u a n) ≤ n + 1
    by_cases h : a % (n + 1) = 0 ∧ u % (n + 1) = 0
    · rw [ite_eq_left h]; exact Nat.le_refl _
    · rw [ite_eq_right h]; exact Nat.le_succ_of_le ih

theorem lcd_dvd (u a : Nat) : ∀ n, 0 < lcd u a n → a % lcd u a n = 0 ∧ u % lcd u a n = 0 := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (Nat.lt_irrefl 0)
  | succ n ih =>
    show 0 < (if a % (n + 1) = 0 ∧ u % (n + 1) = 0 then n + 1 else lcd u a n) →
      a % (if a % (n + 1) = 0 ∧ u % (n + 1) = 0 then n + 1 else lcd u a n) = 0 ∧
      u % (if a % (n + 1) = 0 ∧ u % (n + 1) = 0 then n + 1 else lcd u a n) = 0
    by_cases h : a % (n + 1) = 0 ∧ u % (n + 1) = 0
    · rw [ite_eq_left h]; intro _; exact h
    · rw [ite_eq_right h]; exact ih

theorem lcd_max (u a : Nat) : ∀ n c, 0 < c → c ≤ n → a % c = 0 → u % c = 0 → c ≤ lcd u a n := by
  intro n
  induction n with
  | zero => intro c hc hcn; exact absurd (Nat.lt_of_lt_of_le hc hcn) (Nat.lt_irrefl 0)
  | succ n ih =>
    intro c hc hcn ha hu
    show c ≤ (if a % (n + 1) = 0 ∧ u % (n + 1) = 0 then n + 1 else lcd u a n)
    by_cases h : a % (n + 1) = 0 ∧ u % (n + 1) = 0
    · rw [ite_eq_left h]; exact hcn
    · rw [ite_eq_right h]
      cases Nat.lt_or_eq_of_le hcn with
      | inl hlt => exact ih c hc (Nat.le_of_lt_succ hlt) ha hu
      | inr heq => rw [heq] at ha hu; exact absurd ⟨ha, hu⟩ h

theorem lcd_pos (u a : Nat) {n : Nat} (hn : 0 < n) : 0 < lcd u a n :=
  lcd_max u a n 1 (Nat.zero_lt_succ 0) hn (mod_one_zero a) (mod_one_zero u)

/-! ## The roots of `b² + p` modulo `a` -/

theorem swap4 (X p Y Z : Nat) : X + p + (Y + Z) = Y + p + (Z + X) := by
  rw [Nat.add_comm (X + p) (Y + Z), Nat.add_assoc Y Z (X + p), ← Nat.add_assoc Z X p, Nat.add_comm (Z + X) p,
    ← Nat.add_assoc Y p (Z + X)]

/-- With `b₀ + c₀ = a`: `(b + c₀)(b + b₀) ≡ b² − b₀²` modulo `a`. -/
theorem product_identity (p b b0 c0 : Nat) :
    (b0 * b0 + p) + (b + c0) * (b + b0) = (b * b + p) + (b0 + c0) * (b + b0) := by
  rw [FRC.Nat.add_mul b c0 (b + b0), FRC.Nat.add_mul b0 c0 (b + b0), ← Nat.add_assoc, ← Nat.add_assoc,
    Nat.left_distrib b b b0, Nat.left_distrib b0 b b0, Nat.mul_comm b0 b, swap4]

theorem sum_identity (x b0 c0 : Nat) : (x + c0) + (x + b0) = (b0 + c0) + 2 * x := by
  rw [FRC.Nat.add_add_add_comm x c0 x b0, Nat.add_comm (x + x) (c0 + b0), Nat.add_comm c0 b0, Nat.two_mul]

theorem square_mod_four : ∀ r, r < 4 → ((r * r) % 4 + 1) % 4 ≠ 0 := by decide

/-- On a shell `p = 4κ + 1` no root exists modulo a multiple of four. -/
theorem no_root_mod_four {p x : Nat} (hp4 : p % 4 = 1) : (x * x + p) % 4 ≠ 0 := by
  have h4 : 0 < 4 := Nat.zero_lt_succ 3
  rw [FRC.Nat.add_mod _ _ 4 h4, FRC.Nat.mul_mod x x 4 h4, hp4]
  exact square_mod_four (x % 4) (Nat.mod_lt x h4)

/-- The two factors of `a` that a root defines share no divisor from `2` on. -/
theorem factors_coprime {p a d e x b0 c0 : Nat} (hp : FRC.Nat.isPrime p) (hp4 : p % 4 = 1) (ha : 0 < a)
    (hap : a < p) (hx : (x * x + p) % a = 0) (hde : a = d * e) (hsum : b0 + c0 = a)
    (hu : (x + c0) % d = 0) (hv : (x + b0) % e = 0) : ∀ t, 2 ≤ t → e % t = 0 → d % t ≠ 0 := by
  intro t ht het hdt
  have ht0 : 0 < t := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) ht
  have hd0 : 0 < d := pos_left_of_mul ha hde
  have he0 : 0 < e := pos_right_of_mul ha hde
  have hat : a % t = 0 := by rw [hde]; exact mz_mul_right ht0 hdt e
  have hut : (x + c0) % t = 0 := mz_trans ht0 hd0 hu hdt
  have hvt : (x + b0) % t = 0 := mz_trans ht0 he0 hv het
  have h1 : (a + 2 * x) % t = 0 := by
    have := mz_add ht0 hut hvt
    rw [sum_identity, hsum] at this; exact this
  have h2 : (2 * x) % t = 0 := mz_cancel ht0 h1 hat
  have h3 : (2 * x * x) % t = 0 := mz_mul_right ht0 h2 x
  have h4 : (2 * (x * x + p)) % t = 0 := mz_mul_left ht0 (mz_trans ht0 ha hx hat) 2
  rw [Nat.left_distrib, ← FRC.Nat.mul_assoc] at h4
  have h5 : (2 * p) % t = 0 := mz_cancel ht0 h4 h3
  have hc : ∀ s, 2 ≤ s → t % s = 0 → p % s ≠ 0 := fun s hs hts =>
    hp.2 s (Nat.lt_of_le_of_lt (Nat.le_trans (FRC.Kurepa.le_of_mod_zero ht0 hts) (FRC.Kurepa.le_of_mod_zero ha hat)) hap) hs
  have h6 : 2 % t = 0 := (FRC.Kurepa.coprime_cancel ht0 hc 2).mp (by rw [Nat.mul_comm]; exact h5)
  have ht2 : t = 2 := Nat.le_antisymm (FRC.Kurepa.le_of_mod_zero (Nat.zero_lt_succ 1) h6) ht
  rw [ht2] at het hdt
  obtain ⟨d1, hd1⟩ := factor (Nat.zero_lt_succ 1) hdt
  obtain ⟨e1, he1⟩ := factor (Nat.zero_lt_succ 1) het
  have ha4 : a % 4 = 0 := by
    have e4 : a = 4 * (d1 * e1) := by
      rw [hde, hd1, he1, FRC.Nat.mul_assoc 2 d1 (2 * e1), FRC.Nat.mul_left_comm d1 2 e1, ← FRC.Nat.mul_assoc 2 2]
    rw [e4]; exact FRC.Kurepa.mul_self_mod 4 _ (Nat.zero_lt_succ 3)
  exact no_root_mod_four hp4 (mz_trans (Nat.zero_lt_succ 3) ha hx ha4)

/-- The cofactor of the largest common divisor of `a` and `b − b₀` divides `b + b₀`. -/
theorem cofactor_dvd {p a b b0 c0 e : Nat} (ha : 0 < a) (hb0 : (b0 * b0 + p) % a = 0)
    (hb : (b * b + p) % a = 0) (hsum : b0 + c0 = a) (hde : a = lcd (b + c0) a a * e) : (b + b0) % e = 0 := by
  have hd0 : 0 < lcd (b + c0) a a := lcd_pos (b + c0) a ha
  have he0 : 0 < e := pos_right_of_mul ha hde
  obtain ⟨hda, hdu⟩ := lcd_dvd (b + c0) a a hd0
  have hmax := lcd_max (b + c0) a a
  generalize lcd (b + c0) a a = d at hde hd0 hda hdu hmax
  -- `a` divides the product
  have hprod : ((b + c0) * (b + b0)) % a = 0 := by
    have h1 : ((b * b + p) + (b0 + c0) * (b + b0)) % a = 0 := by
      rw [hsum]; exact mz_add ha hb (FRC.Kurepa.mul_self_mod a _ ha)
    rw [← product_identity] at h1
    exact mz_cancel ha h1 hb0
  obtain ⟨u1, hu1⟩ := factor hd0 hdu
  obtain ⟨q, hq⟩ := factor ha hprod
  have hc : ∀ t, 2 ≤ t → e % t = 0 → u1 % t ≠ 0 := by
    intro t ht het hut
    have ht0 : 0 < t := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) ht
    obtain ⟨e2, he2⟩ := factor ht0 het
    obtain ⟨u2, hu2⟩ := factor ht0 hut
    have hdt0 : 0 < d * t := Nat.mul_pos hd0 ht0
    have h1 : a % (d * t) = 0 := by
      rw [hde, he2, ← FRC.Nat.mul_assoc]; exact FRC.Kurepa.mul_self_mod (d * t) e2 hdt0
    have h2 : (b + c0) % (d * t) = 0 := by
      rw [hu1, hu2, ← FRC.Nat.mul_assoc]; exact FRC.Kurepa.mul_self_mod (d * t) u2 hdt0
    have h3 : d * t ≤ d := hmax (d * t) hdt0 (FRC.Kurepa.le_of_mod_zero ha h1) h1 h2
    have h4 : d * 1 < d * t := Nat.mul_lt_mul_of_pos_left ht hd0
    rw [Nat.mul_one] at h4
    exact Nat.lt_irrefl d (Nat.lt_of_lt_of_le h4 h3)
  have h7 : u1 * (b + b0) = e * q := by
    apply Nat.eq_of_mul_eq_mul_left hd0
    rw [← FRC.Nat.mul_assoc, ← hu1, ← FRC.Nat.mul_assoc, ← hde]; exact hq
  have h8 : (u1 * (b + b0)) % e = 0 := by rw [h7]; exact FRC.Kurepa.mul_self_mod e q he0
  exact (FRC.Kurepa.coprime_cancel he0 hc (b + b0)).mp h8

/-- Two roots with the same largest common divisor are equal. -/
theorem root_inj_le {p a b0 c0 x m : Nat} (hp : FRC.Nat.isPrime p) (hp4 : p % 4 = 1) (ha : 0 < a) (hap : a < p)
    (hb0 : (b0 * b0 + p) % a = 0) (hsum : b0 + c0 = a) (hx : (x * x + p) % a = 0)
    (hy : ((x + m) * (x + m) + p) % a = 0) (hya : x + m < a)
    (hd : lcd (x + c0) a a = lcd (x + m + c0) a a) : m = 0 := by
  have hd0 : 0 < lcd (x + c0) a a := lcd_pos (x + c0) a ha
  obtain ⟨hda, hdu⟩ := lcd_dvd (x + c0) a a hd0
  obtain ⟨e, he⟩ := factor hd0 hda
  have hvx := cofactor_dvd ha hb0 hx hsum he
  have hvy := cofactor_dvd ha hb0 hy hsum (hd ▸ he)
  have hduy : (x + m + c0) % lcd (x + c0) a a = 0 := by
    have := (lcd_dvd (x + m + c0) a a (hd ▸ hd0)).2
    rw [← hd] at this; exact this
  generalize lcd (x + c0) a a = d at hd0 hda hdu he hduy
  have he0 : 0 < e := pos_right_of_mul ha he
  have hmd : m % d = 0 := by
    rw [Nat.add_right_comm x m c0] at hduy; exact mz_cancel hd0 hduy hdu
  have hme : m % e = 0 := by
    rw [Nat.add_right_comm x m b0] at hvy; exact mz_cancel he0 hvy hvx
  have hc := factors_coprime hp hp4 ha hap hx he hsum hdu hvx
  obtain ⟨m1, hm1⟩ := factor hd0 hmd
  have hm1e : m1 % e = 0 := (FRC.Kurepa.coprime_cancel he0 hc m1).mp (hm1 ▸ hme)
  obtain ⟨m2, hm2⟩ := factor he0 hm1e
  have hma : m = a * m2 := by rw [hm1, hm2, ← FRC.Nat.mul_assoc, ← he]
  cases m2 with
  | zero => rw [hma]; rfl
  | succ m2 =>
    have h1 : a ≤ m := by rw [hma]; exact Nat.le_mul_of_pos_right a (Nat.succ_pos m2)
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_add_left m x)) hya) (Nat.lt_irrefl a)

/-- The residues `b < a` with `a ∣ b² + p`. -/
def rho (p a : Nat) : Nat := cnt (fun b => (b * b + p) % a = 0) a

/-- The divisors of `a`. -/
def dv (a : Nat) : Nat := cnt (fun k => 0 < k ∧ a % k = 0) (a + 1)

/-- **48:C2, the roots.** On a shell `p = 4κ + 1` and for `0 < a < p`, the roots of `b² + p` modulo `a` number at most
the divisors of `a`. -/
theorem roots_le {p a : Nat} (hp : FRC.Nat.isPrime p) (hp4 : p % 4 = 1) (ha : 0 < a) (hap : a < p) :
    rho p a ≤ dv a := by
  unfold rho dv
  cases Nat.eq_zero_or_pos (cnt (fun b => (b * b + p) % a = 0) a) with
  | inl h0 => rw [h0]; exact Nat.zero_le _
  | inr hpos =>
    obtain ⟨b0, hb0a, hb0⟩ := cnt_exists _ a hpos
    obtain ⟨c0, hsum⟩ := Nat.le.dest (Nat.le_of_lt hb0a)
    apply cnt_inj (fun b => lcd (b + c0) a a) (a + 1) a
    · intro k _ _
      exact ⟨Nat.lt_succ_of_le (lcd_le (k + c0) a a), lcd_pos (k + c0) a ha,
        (lcd_dvd (k + c0) a a (lcd_pos (k + c0) a ha)).1⟩
    · intro j k hj hk hpj hpk hf
      cases Nat.le_total j k with
      | inl hjk =>
        obtain ⟨m, hm⟩ := Nat.le.dest hjk
        have h0 : m = 0 := root_inj_le hp hp4 ha hap hb0 hsum hpj (by rw [hm]; exact hpk) (by rw [hm]; exact hk)
          (by rw [hm]; exact hf)
        rw [h0, Nat.add_zero] at hm; exact hm
      | inr hkj =>
        obtain ⟨m, hm⟩ := Nat.le.dest hkj
        have h0 : m = 0 := root_inj_le hp hp4 ha hap hb0 hsum hpk (by rw [hm]; exact hpj) (by rw [hm]; exact hj)
          (by rw [hm]; exact hf.symm)
        rw [h0, Nat.add_zero] at hm; exact hm.symm

/-! ## Sums -/

def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem sumTo_succ (f : Nat → Nat) (n : Nat) : sumTo f (n + 1) = sumTo f n + f n := rfl

theorem sumTo_le {f g : Nat → Nat} (n : Nat) (h : ∀ k, k < n → f k ≤ g k) : sumTo f n ≤ sumTo g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    exact Nat.add_le_add (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h n (Nat.lt_succ_self n))

theorem sumTo_congr {f g : Nat → Nat} (n : Nat) (h : ∀ k, k < n → f k = g k) : sumTo f n = sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem sumTo_zero {f : Nat → Nat} (n : Nat) (h : ∀ k, k < n → f k = 0) : sumTo f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem sumTo_add_fn (g h : Nat → Nat) (m : Nat) :
    sumTo (fun j => g j + h j) m = sumTo g m + sumTo h m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sumTo_succ, sumTo_succ, sumTo_succ, ih, FRC.Nat.add_add_add_comm]

theorem sumTo_add (f : Nat → Nat) (m n : Nat) :
    sumTo f (m + n) = sumTo f m + sumTo (fun k => f (m + k)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumTo f (m + n) + f (m + n) = sumTo f m + (sumTo (fun k => f (m + k)) n + f (m + n))
    rw [ih, Nat.add_assoc]

theorem sumTo_mono_upper (f : Nat → Nat) {n m : Nat} (h : n ≤ m) : sumTo f n ≤ sumTo f m := by
  obtain ⟨k, hk⟩ := Nat.le.dest h
  rw [← hk, sumTo_add]; exact Nat.le_add_right _ _

theorem sum_comm (f : Nat → Nat → Nat) (n m : Nat) :
    sumTo (fun i => sumTo (fun j => f i j) m) n = sumTo (fun j => sumTo (fun i => f i j) n) m := by
  induction n with
  | zero => exact (sumTo_zero m (fun _ _ => rfl)).symm
  | succ n ih =>
    show sumTo (fun i => sumTo (fun j => f i j) m) n + sumTo (fun j => f n j) m
       = sumTo (fun j => sumTo (fun i => f i j) n + f n j) m
    rw [sumTo_add_fn, ih]

/-- If every term times `c` is at most `B`, the sum times `c` is at most `n B`. -/
theorem sumTo_mul_le {f : Nat → Nat} {c B : Nat} (n : Nat) (h : ∀ i, i < n → f i * c ≤ B) :
    sumTo f n * c ≤ n * B := by
  induction n with
  | zero => show 0 * c ≤ 0 * B; rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl 0
  | succ n ih =>
    rw [sumTo_succ, FRC.Nat.add_mul, Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem cnt_eq_sum (P : Nat → Prop) [DecidablePred P] (n : Nat) :
    cnt P n = sumTo (fun k => if P k then 1 else 0) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cnt_succ, sumTo_succ, ih]

theorem cnt_mono {P Q : Nat → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ k, P k → Q k) (n : Nat) :
    cnt P n ≤ cnt Q n := by
  rw [cnt_eq_sum, cnt_eq_sum]
  apply sumTo_le
  intro k _
  by_cases hp : P k
  · rw [ite_eq_left hp, ite_eq_left (h k hp)]; exact Nat.le_refl 1
  · rw [ite_eq_right hp]; exact Nat.zero_le _

theorem cnt_zero (P : Nat → Prop) [DecidablePred P] (n : Nat) (h : ∀ k, k < n → ¬ P k) : cnt P n = 0 := by
  rw [cnt_eq_sum]; exact sumTo_zero n (fun k hk => ite_eq_right (h k hk))

/-! ## The divisors of the numbers up to `A` -/

/-- The multiples of `k` among `1, …, A`, for `k` from `1` on. -/
def mult (k A : Nat) : Nat := sumTo (fun a => if 0 < k ∧ (a + 1) % k = 0 then 1 else 0) A

theorem mult_zero (A : Nat) : mult 0 A = 0 :=
  sumTo_zero A (fun _ _ => ite_eq_right (fun h => Nat.lt_irrefl 0 h.1))

/-- The multiples of `k` up to `A` number at most `A / k`. -/
theorem mult_mul_le (k : Nat) : ∀ A, mult k A * k ≤ A := by
  intro A
  induction A with
  | zero => show 0 * k ≤ 0; rw [Nat.zero_mul]; exact Nat.le_refl 0
  | succ A ih =>
    show (mult k A + (if 0 < k ∧ (A + 1) % k = 0 then 1 else 0)) * k ≤ A + 1
    by_cases h : 0 < k ∧ (A + 1) % k = 0
    · rw [ite_eq_left h]
      obtain ⟨q, hq⟩ := factor h.1 h.2
      have h1 : k * mult k A < k * q := by
        rw [← hq, Nat.mul_comm]; exact Nat.lt_succ_of_le ih
      have h2 : mult k A < q := by
        cases Nat.lt_or_ge (mult k A) q with
        | inl hlt => exact hlt
        | inr hge => exact absurd (Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left k hge)) (Nat.lt_irrefl _)
      rw [hq, Nat.mul_comm k q]
      exact Nat.mul_le_mul_right k (Nat.succ_le_of_lt h2)
    · rw [ite_eq_right h, Nat.add_zero]; exact Nat.le_succ_of_le ih

/-- The divisors of `a`, read on any range that holds them. -/
theorem dv_eq {a A : Nat} (ha : 0 < a) (haA : a ≤ A) :
    dv a = sumTo (fun k => if 0 < k ∧ a % k = 0 then 1 else 0) (A + 1) := by
  unfold dv
  rw [cnt_eq_sum]
  obtain ⟨m, hm⟩ := Nat.le.dest (Nat.succ_le_succ haA)
  have hm' : a + 1 + m = A + 1 := hm
  rw [← hm', sumTo_add _ (a + 1) m]
  have h0 : sumTo (fun k => if 0 < a + 1 + k ∧ a % (a + 1 + k) = 0 then 1 else 0) m = 0 :=
    sumTo_zero m (fun k _ => ite_eq_right (fun h => by
      have hlt : a < a + 1 + k := Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.le_add_right _ _)
      rw [FRC.Nat.mod_eq_of_lt hlt] at h
      rw [h.2] at ha; exact Nat.lt_irrefl 0 ha))
  rw [h0]; rfl

/-- The divisors of the numbers `1, …, A`. -/
def divsum (A : Nat) : Nat := sumTo (fun a => dv (a + 1)) A

theorem divsum_eq (A : Nat) : divsum A = sumTo (fun k => mult k A) (A + 1) := by
  unfold divsum
  have h1 : sumTo (fun a => dv (a + 1)) A
      = sumTo (fun a => sumTo (fun k => if 0 < k ∧ (a + 1) % k = 0 then 1 else 0) (A + 1)) A :=
    sumTo_congr A (fun a ha => dv_eq (Nat.succ_pos a) (Nat.succ_le_of_lt ha))
  rw [h1, sum_comm (fun a k => if 0 < k ∧ (a + 1) % k = 0 then 1 else 0) A (A + 1)]
  rfl

/-- **The divisors, by blocks of `k` between powers of two.** -/
theorem harm_block (A : Nat) : ∀ j, sumTo (fun k => mult k A) (2 ^ j) ≤ j * A := by
  intro j
  induction j with
  | zero =>
    show sumTo (fun k => mult k A) 0 + mult 0 A ≤ 0 * A
    rw [mult_zero, Nat.zero_mul]; exact Nat.le_refl 0
  | succ j ih =>
    have hpos : 0 < 2 ^ j := Nat.pow_pos (Nat.zero_lt_succ 1)
    rw [FRC.Nat.pow_succ', Nat.mul_two, sumTo_add, Nat.succ_mul]
    have hb : sumTo (fun i => mult (2 ^ j + i) A) (2 ^ j) * 2 ^ j ≤ 2 ^ j * A :=
      sumTo_mul_le (2 ^ j) (fun i _ =>
        Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right (2 ^ j) i)) (mult_mul_le (2 ^ j + i) A))
    rw [Nat.mul_comm] at hb
    exact Nat.add_le_add ih (Nat.le_of_mul_le_mul_left hb hpos)

/-- **48:C3, the divisors.** For `A < 2^L` the divisors of the numbers up to `A` number at most `L·A`. -/
theorem divsum_le {A L : Nat} (h : A < 2 ^ L) : divsum A ≤ L * A := by
  rw [divsum_eq]
  exact Nat.le_trans (sumTo_mono_upper _ (Nat.succ_le_of_lt h)) (harm_block A L)

/-! ## The threshold -/

/-- Every positive number lies between two consecutive powers of two. -/
theorem bit_length : ∀ A, 0 < A → ∃ L, 2 ^ L ≤ A ∧ A < 2 ^ (L + 1) := by
  intro A
  induction A with
  | zero => intro h; exact absurd h (Nat.lt_irrefl 0)
  | succ n ih =>
    intro _
    cases Nat.eq_zero_or_pos n with
    | inl h0 => rw [h0]; exact ⟨0, by decide, by decide⟩
    | inr hpos =>
      obtain ⟨L, h1, h2⟩ := ih hpos
      cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt h2) with
      | inl hlt => exact ⟨L, Nat.le_succ_of_le h1, hlt⟩
      | inr heq =>
        have heq' : n + 1 = 2 ^ (L + 1) := heq
        refine ⟨L + 1, by rw [← heq']; exact Nat.le_refl _, ?_⟩
        have hp : 0 < 2 ^ (L + 1) := Nat.pow_pos (Nat.zero_lt_succ 1)
        rw [heq', FRC.Nat.pow_succ' 2 (L + 1), Nat.mul_two]
        exact Nat.lt_add_of_pos_right hp

theorem pow_big : ∀ n, 16 * (n + 9) + 1 ≤ 2 ^ (n + 8) := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have h16 : 16 ≤ 2 ^ (n + 8) :=
      Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_right 16 (Nat.succ_pos (n + 8))) (Nat.le_succ _)) ih
    rw [Nat.add_right_comm n 1 9, Nat.mul_succ, Nat.add_right_comm (16 * (n + 9)) 16 1, Nat.add_right_comm n 1 8,
      FRC.Nat.pow_succ', Nat.mul_two]
    exact Nat.add_le_add ih h16

/-- **The threshold.** `16 (L + 1) + 1 ≤ A` for `A ≥ 129` with `2^L ≤ A < 2^(L+1)`. -/
theorem threshold {A L : Nat} (h1 : 2 ^ L ≤ A) (h2 : A < 2 ^ (L + 1)) (h129 : 129 ≤ A) :
    16 * (L + 1) + 1 ≤ A := by
  cases Nat.lt_or_ge L 7 with
  | inl hlt =>
    have h3 : 2 ^ (L + 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (Nat.succ_le_of_lt hlt)
    have h4 : (129 : Nat) < 2 ^ 7 := Nat.lt_of_le_of_lt h129 (Nat.lt_of_lt_of_le h2 h3)
    exact absurd h4 (by decide)
  | inr hge =>
    cases Nat.lt_or_eq_of_le hge with
    | inr heq => rw [← heq]; exact h129
    | inl hlt =>
      obtain ⟨n, hn⟩ := Nat.le.dest (Nat.succ_le_of_lt hlt)
      have hL : L = n + 8 := by rw [← hn, Nat.add_comm]
      rw [hL] at h1 ⊢
      exact Nat.le_trans (pow_big n) h1

/-! ## The bound -/

/-- The pairs `(a, b)`, `1 ≤ a ≤ A`, `b < a`, with `a ∣ b² + p`. -/
def total (p A : Nat) : Nat := sumTo (fun a => rho p (a + 1)) A

theorem total_le {p A : Nat} (hp : FRC.Nat.isPrime p) (hp4 : p % 4 = 1) (hA : A < p) :
    total p A ≤ divsum A :=
  sumTo_le A (fun k hk => roots_le hp hp4 (Nat.succ_pos k) (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hk) hA))

theorem lt_of_square {p A : Nat} (hA : 3 * A * A ≤ 4 * p) (h129 : 129 ≤ A) : A < p := by
  cases Nat.lt_or_ge A p with
  | inl h => exact h
  | inr hge =>
    have hA0 : 0 < A := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 128) h129
    have h1 : 2 * A ≤ A * A := Nat.mul_le_mul_right A (Nat.le_trans (by decide) h129)
    have h2 : 3 * (2 * A) ≤ 3 * (A * A) := Nat.mul_le_mul_left 3 h1
    rw [← FRC.Nat.mul_assoc 3 2 A, ← FRC.Nat.mul_assoc 3 A A] at h2
    have h3 : 4 * A < 3 * 2 * A := Nat.mul_lt_mul_of_pos_right (by decide) hA0
    have h4 : 4 * p ≤ 4 * A := Nat.mul_le_mul_left 4 hge
    exact absurd (Nat.lt_of_lt_of_le h3 (Nat.le_trans h2 (Nat.le_trans hA h4))) (Nat.lt_irrefl _)

/-- **The bound.** On a shell `p = 4κ + 1` with `3A² ≤ 4p` and `A ≥ 129`, twelve times the count is below
`p − 1`. -/
theorem count_bound {p A : Nat} (hp : FRC.Nat.isPrime p) (hp4 : p % 4 = 1) (hA : 3 * A * A ≤ 4 * p)
    (h129 : 129 ≤ A) : 12 * total p A + 1 < p := by
  have hA0 : 0 < A := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 128) h129
  obtain ⟨L, hL1, hL2⟩ := bit_length A hA0
  have h1 : total p A ≤ (L + 1) * A :=
    Nat.le_trans (total_le hp hp4 (lt_of_square hA h129)) (divsum_le hL2)
  have h3 : A * (16 * (L + 1) + 1) ≤ A * A := Nat.mul_le_mul_left A (threshold hL1 hL2 h129)
  rw [Nat.left_distrib, Nat.mul_one, FRC.Nat.mul_left_comm A 16 (L + 1), Nat.mul_comm A (L + 1)] at h3
  -- `16 T + A ≤ A²`, so `48 T + 3A ≤ 4p`
  have h4 : 16 * total p A + A ≤ A * A :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 16 h1) A) h3
  have h5 : 3 * (16 * total p A + A) ≤ 4 * p := by
    have := Nat.mul_le_mul_left 3 h4
    rw [← FRC.Nat.mul_assoc 3 A A] at this
    exact Nat.le_trans this hA
  rw [Nat.left_distrib, ← FRC.Nat.mul_assoc 3 16] at h5
  cases Nat.lt_or_ge (12 * total p A + 1) p with
  | inl h => exact h
  | inr hge =>
    have h6 : 4 * p ≤ 4 * (12 * total p A + 1) := Nat.mul_le_mul_left 4 hge
    rw [Nat.left_distrib, ← FRC.Nat.mul_assoc 4 12] at h6
    have h7 : 3 * 129 ≤ 3 * A := Nat.mul_le_mul_left 3 h129
    have h8 : 3 * 16 * total p A + 3 * 129 ≤ 4 * 12 * total p A + 4 * 1 :=
      Nat.le_trans (Nat.add_le_add_left h7 _) (Nat.le_trans h5 h6)
    exact absurd (FRC.Nat.le_of_add_le_add_left h8) (by decide)

/-! ## The reduced forms -/

/-- The square of the middle coefficient, read from its residue `r`: `b = r` when `2r ≤ a`, and `b = r − a`
otherwise. -/
def bsq (a r : Nat) : Nat := if 2 * r ≤ a then r * r else (a - r) * (a - r)

/-- The residue `r` gives a reduced form `(a, b, c)` of `p`: `a c = p + b²`, `−a < 2b ≤ a ≤ c`, and `b ≥ 0` when
`a = c`. The third coefficient is not named: `a ≤ c` reads `a² ≤ b² + p`. -/
def isForm (p a r : Nat) : Prop :=
  (r * r + p) % a = 0 ∧ (a * a < bsq a r + p ∨ (a * a = bsq a r + p ∧ 2 * r ≤ a))

instance (p a r : Nat) : Decidable (isForm p a r) := by unfold isForm; exact inferInstance

/-- 48:B1: the reduced forms of `p` with first coefficient at most `A`; `forms p p` counts them all. -/
def forms (p A : Nat) : Nat := sumTo (fun a => cnt (isForm p (a + 1)) (a + 1)) A

theorem forms_le_total (p A : Nat) : forms p A ≤ total p A :=
  sumTo_le A (fun a _ => cnt_mono (fun _ h => h.1) (a + 1))

theorem four_square (s : Nat) : 2 * s * (2 * s) = 4 * (s * s) := by
  rw [FRC.Nat.mul_assoc 2 s (2 * s), FRC.Nat.mul_left_comm s 2 s, ← FRC.Nat.mul_assoc 2 2 (s * s)]

/-- **48:C1, the range.** A reduced form has `3a² ≤ 4p`. -/
theorem form_range {p a r : Nat} (h : isForm p a r) : 3 * a * a ≤ 4 * p := by
  have hc : a * a ≤ bsq a r + p := by
    cases h.2 with
    | inl h3 => exact Nat.le_of_lt h3
    | inr h3 => rw [h3.1]; exact Nat.le_refl _
  have h6 : 4 * bsq a r ≤ a * a := by
    unfold bsq
    by_cases hr : 2 * r ≤ a
    · rw [ite_eq_left hr, ← four_square]; exact Nat.mul_le_mul hr hr
    · rw [ite_eq_right hr, ← four_square]
      have hs : 2 * (a - r) ≤ a := by
        cases Nat.le_total r a with
        | inl hra =>
          have h1 : a - r ≤ r := FRC.Nat.sub_le_of_le_add (by
            rw [← Nat.two_mul]; exact Nat.le_of_lt (Nat.lt_of_not_le hr))
          rw [Nat.two_mul]
          have h2 := Nat.add_le_add_left h1 (a - r)
          rw [FRC.Nat.sub_add_cancel hra] at h2; exact h2
        | inr har => rw [FRC.Nat.sub_eq_zero_of_le har]; exact Nat.zero_le _
      exact Nat.mul_le_mul hs hs
  have h7 : 4 * (a * a) ≤ a * a + 4 * p := by
    have := Nat.mul_le_mul_left 4 hc
    rw [Nat.left_distrib] at this
    exact Nat.le_trans this (Nat.add_le_add_right h6 _)
  rw [Nat.succ_mul 3 (a * a), Nat.add_comm (a * a) (4 * p)] at h7
  rw [FRC.Nat.mul_assoc 3 a a]
  exact FRC.Nat.le_of_add_le_add_right h7

theorem sumTo_extend (f : Nat → Nat) {n m : Nat} (h : n ≤ m) (hf : ∀ k, n ≤ k → f k = 0) :
    sumTo f m = sumTo f n := by
  obtain ⟨k, hk⟩ := Nat.le.dest h
  rw [← hk, sumTo_add, sumTo_zero k (fun i _ => hf (n + i) (Nat.le_add_right n i)), Nat.add_zero]

/-- No reduced form has a first coefficient above `A` when `4p < 3(A + 1)²`. -/
theorem forms_cut {p A B : Nat} (hAB : A ≤ B) (h : 4 * p < 3 * (A + 1) * (A + 1)) : forms p B = forms p A := by
  unfold forms
  apply sumTo_extend _ hAB
  intro k hk
  apply cnt_zero
  intro r _ hr
  have h1 := form_range hr
  have hle : A + 1 ≤ k + 1 := Nat.succ_le_succ hk
  have h2 : 3 * (A + 1) * (A + 1) ≤ 3 * (k + 1) * (k + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 3 hle) hle
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.le_trans h2 h1))

/-- **48:C4, the law of counts above the threshold.** On a prime shell `p = 4κ + 1` with `A` the largest
number with `3A² ≤ 4p`, and `A ≥ 129`, the reduced forms of `p` number fewer than `κ/3`. -/
theorem law_of_counts {p κ A : Nat} (hp : FRC.Nat.isPrime p) (hκ : p = 4 * κ + 1) (hA : 3 * A * A ≤ 4 * p)
    (hA' : 4 * p < 3 * (A + 1) * (A + 1)) (h129 : 129 ≤ A) : 3 * forms p p < κ := by
  have hp4 : p % 4 = 1 := by
    rw [hκ]; exact FRC.Nat.add_mul_mod_self_left 1 κ 4 (Nat.zero_lt_succ 3)
  have h1 : 12 * forms p p + 1 < p := by
    rw [forms_cut (Nat.le_of_lt (lt_of_square hA h129)) hA']
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (forms_le_total p A)) 1)
      (count_bound hp hp4 hA h129)
  have h2 : 4 * (3 * forms p p) < 4 * κ := by
    rw [← FRC.Nat.mul_assoc 4 3]
    exact Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_le h1 (Nat.le_of_eq hκ))
  cases Nat.lt_or_ge (3 * forms p p) κ with
  | inl hlt => exact hlt
  | inr hge => exact absurd (Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_left 4 hge)) (Nat.lt_irrefl _)

end CountLaw

end FRC
