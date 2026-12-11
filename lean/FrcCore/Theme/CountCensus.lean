import FrcCore.Theme.CountLaw

/-!
# FrcCore.Theme.CountCensus — the census of the reduced forms below 12481, decided by the kernel (the countlaw theme)

`law_of_counts` gives `3F < κ` on every prime shell `p = 4κ + 1` from 12481 on. Below 12481 the kernel counts the
reduced forms of each prime shell (`census`, 48:C5): with `N = ⌈κ/3⌉`, `F ≤ 2N` on each, and `F = 2N` exactly on 5,
13, 17, 29 and 41. The two together give the statement on every prime shell (`five_shells`, 48:C6). The count runs
in Boolean and kernel-evaluated operations (`formsB`), proved equal to `forms`; a number with a divisor below 112 is
skipped, and a prime has none. The capacities 1 to 3120 are decided in thirteen ranges of 240, each cut at the
least `A` with `4p < 3(A + 1)²` on its range. No axioms.
-/

namespace FRC.CountLaw

/-! ## The count in Boolean operations -/

/-- `bsq` in Boolean and kernel-evaluated operations. -/
def bsqB (a r : Nat) : Nat := cond (Nat.ble (Nat.mul 2 r) a) (Nat.mul r r) (Nat.mul (Nat.sub a r) (Nat.sub a r))
/-- The residue `r` gives a reduced form with first coefficient `a`, as a Boolean. -/
def formB (p a r : Nat) : Bool :=
  Nat.beq (Nat.mod (Nat.add (Nat.mul r r) p) a) 0 &&
    (Nat.blt (Nat.mul a a) (Nat.add (bsqB a r) p) ||
      (Nat.beq (Nat.mul a a) (Nat.add (bsqB a r) p) && Nat.ble (Nat.mul 2 r) a))
def cntB (p a n : Nat) : Nat := Nat.rec 0 (fun r acc => Nat.add acc (cond (formB p a r) 1 0)) n
def formsB (p n : Nat) : Nat := Nat.rec 0 (fun a acc => Nat.add acc (cntB p (Nat.succ a) (Nat.succ a))) n
def divB (n m : Nat) : Bool :=
  Nat.rec false (fun d acc => acc || (Nat.ble 2 d && Nat.blt d n && Nat.beq (Nat.mod n d) 0)) m
def cap3 (κ : Nat) : Nat := Nat.add κ (cond (Nat.beq (Nat.mod κ 3) 0) 0 (cond (Nat.beq (Nat.mod κ 3) 1) 2 1))
def fiveB (p : Nat) : Bool := Nat.beq p 5 || (Nat.beq p 13 || (Nat.beq p 17 || (Nat.beq p 29 || Nat.beq p 41)))
def cutOf (p A : Nat) : Nat := cond (Nat.ble p A) p A
/-- The verdict on a shell from its count `F3 = 3F`, read once. -/
def judge (p N2 F3 : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) (Nat.ble 0 N2 && (Nat.beq 0 N2 == fiveB p))
    (fun k _ => Nat.ble (Nat.succ k) N2 && (Nat.beq (Nat.succ k) N2 == fiveB p)) F3
def rowB (p κ A : Nat) : Bool := judge p (Nat.mul 2 (cap3 κ)) (Nat.mul 3 (formsB p (cutOf p A)))
def chunkB (lo A len : Nat) : Bool :=
  Nat.rec true (fun n acc => acc &&
    (divB (Nat.succ (Nat.mul 4 (Nat.add lo n))) 112 || rowB (Nat.succ (Nat.mul 4 (Nat.add lo n))) (Nat.add lo n) A)) len

/-! ## The Boolean operations agree with the propositions -/

theorem beq_self : ∀ a : Nat, Nat.beq a a = true
  | 0 => rfl
  | a + 1 => beq_self a

theorem beq_iff (a b : Nat) : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ beq_self a⟩

theorem ble_iff (a b : Nat) : Nat.ble a b = true ↔ a ≤ b := ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

theorem blt_iff (a b : Nat) : Nat.blt a b = true ↔ a < b := ble_iff (a + 1) b

theorem and_true_iff (x y : Bool) : (x && y) = true ↔ x = true ∧ y = true := by cases x <;> cases y <;> decide

theorem or_true_iff (x y : Bool) : (x || y) = true ↔ x = true ∨ y = true := by cases x <;> cases y <;> decide

theorem eq_false_of_not {b : Bool} (h : ¬ b = true) : b = false := by
  cases b with
  | false => rfl
  | true => exact absurd rfl h

theorem bool_eq_of_beq {x y : Bool} (h : (x == y) = true) : x = y := by
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

theorem bsqB_eq (a r : Nat) : bsqB a r = bsq a r := by
  show cond (Nat.ble (2 * r) a) (r * r) ((a - r) * (a - r)) = (if 2 * r ≤ a then r * r else (a - r) * (a - r))
  by_cases h : 2 * r ≤ a
  · rw [Nat.ble_eq_true_of_le h, ite_eq_left h]; rfl
  · rw [eq_false_of_not (fun e => h (Nat.le_of_ble_eq_true e)), ite_eq_right h]; rfl

theorem formB_iff (p a r : Nat) : formB p a r = true ↔ isForm p a r := by
  show (Nat.beq ((r * r + p) % a) 0 && (Nat.blt (a * a) (bsqB a r + p) ||
    (Nat.beq (a * a) (bsqB a r + p) && Nat.ble (2 * r) a))) = true ↔ isForm p a r
  rw [bsqB_eq]
  exact (and_true_iff _ _).trans (and_congr (beq_iff _ _) ((or_true_iff _ _).trans (or_congr (blt_iff _ _)
    ((and_true_iff _ _).trans (and_congr (beq_iff _ _) (ble_iff _ _))))))

theorem cntB_eq (p a : Nat) : ∀ n, cntB p a n = cnt (isForm p a) n
  | 0 => rfl
  | n + 1 => by
    show cntB p a n + cond (formB p a n) 1 0 = cnt (isForm p a) n + (if isForm p a n then 1 else 0)
    rw [cntB_eq p a n]
    by_cases h : isForm p a n
    · rw [(formB_iff p a n).2 h, ite_eq_left h]; rfl
    · rw [eq_false_of_not (fun e => h ((formB_iff p a n).1 e)), ite_eq_right h]; rfl

theorem formsB_eq (p : Nat) : ∀ n, formsB p n = forms p n
  | 0 => rfl
  | n + 1 => by
    show formsB p n + cntB p (n + 1) (n + 1) = forms p n + cnt (isForm p (n + 1)) (n + 1)
    rw [formsB_eq p n, cntB_eq]

/-- A number that `divB` flags has a divisor `d` with `2 ≤ d < n`. -/
theorem divB_sound (n : Nat) : ∀ m, divB n m = true → ∃ d, 2 ≤ d ∧ d < n ∧ n % d = 0
  | 0, h => Bool.noConfusion (h : false = true)
  | m + 1, h => by
    have h' : (divB n m || (Nat.ble 2 m && Nat.blt m n && Nat.beq (n % m) 0)) = true := h
    rcases (or_true_iff _ _).1 h' with e | e
    · exact divB_sound n m e
    · obtain ⟨e1, e3⟩ := (and_true_iff _ _).1 e
      obtain ⟨e1, e2⟩ := (and_true_iff _ _).1 e1
      exact ⟨m, (ble_iff _ _).1 e1, (blt_iff _ _).1 e2, (beq_iff _ _).1 e3⟩

theorem divB_prime {n : Nat} (hp : FRC.Nat.isPrime n) (m : Nat) : divB n m = false :=
  eq_false_of_not (fun e => match divB_sound n m e with | ⟨d, h2, hd, h0⟩ => hp.2 d hd h2 h0)

/-- The five shells. -/
def five (p : Nat) : Prop := p = 5 ∨ (p = 13 ∨ (p = 17 ∨ (p = 29 ∨ p = 41)))

theorem fiveB_iff (p : Nat) : fiveB p = true ↔ five p :=
  (or_true_iff _ _).trans (or_congr (beq_iff _ _) ((or_true_iff _ _).trans (or_congr (beq_iff _ _)
    ((or_true_iff _ _).trans (or_congr (beq_iff _ _) ((or_true_iff _ _).trans (or_congr (beq_iff _ _) (beq_iff _ _))))))))

theorem judge_eq (p N2 : Nat) : ∀ F3, judge p N2 F3 = (Nat.ble F3 N2 && (Nat.beq F3 N2 == fiveB p))
  | 0 => rfl
  | _ + 1 => rfl

/-- The statement of the census on the shell `4κ + 1`, with `cap3 κ = 3⌈κ/3⌉`. -/
def Row (κ : Nat) : Prop :=
  3 * forms (4 * κ + 1) (4 * κ + 1) ≤ 2 * cap3 κ ∧ (3 * forms (4 * κ + 1) (4 * κ + 1) = 2 * cap3 κ ↔ five (4 * κ + 1))

theorem cut_forms {p A : Nat} (h : 4 * p < 3 * (A + 1) * (A + 1)) : forms p (cutOf p A) = forms p p := by
  show forms p (cond (Nat.ble p A) p A) = forms p p
  by_cases hpA : p ≤ A
  · rw [Nat.ble_eq_true_of_le hpA]; rfl
  · rw [eq_false_of_not (fun e => hpA (Nat.le_of_ble_eq_true e))]
    exact (forms_cut (Nat.le_of_lt (Nat.lt_of_not_le hpA)) h).symm

theorem rowB_sound {κ A : Nat} (hcut : 4 * (4 * κ + 1) < 3 * (A + 1) * (A + 1)) (h : rowB (4 * κ + 1) κ A = true) :
    Row κ := by
  have h' : (Nat.ble (3 * formsB (4 * κ + 1) (cutOf (4 * κ + 1) A)) (2 * cap3 κ) &&
      (Nat.beq (3 * formsB (4 * κ + 1) (cutOf (4 * κ + 1) A)) (2 * cap3 κ) == fiveB (4 * κ + 1))) = true :=
    (judge_eq _ _ _).symm.trans h
  rw [formsB_eq, cut_forms hcut] at h'
  obtain ⟨e1, e2⟩ := (and_true_iff _ _).1 h'
  refine ⟨(ble_iff _ _).1 e1, ?_⟩
  have e3 := bool_eq_of_beq e2
  exact ⟨fun e => (fiveB_iff _).1 (e3 ▸ (beq_iff _ _).2 e), fun e => (beq_iff _ _).1 (e3.symm ▸ (fiveB_iff _).2 e)⟩

theorem chunk_step (lo A : Nat) : ∀ len, chunkB lo A len = true → ∀ n, n < len →
    (divB (4 * (lo + n) + 1) 112 || rowB (4 * (lo + n) + 1) (lo + n) A) = true
  | 0, _, n, hn => absurd hn (Nat.not_lt_zero n)
  | len + 1, h, n, hn => by
    have h' : (chunkB lo A len && (divB (4 * (lo + len) + 1) 112 || rowB (4 * (lo + len) + 1) (lo + len) A)) = true := h
    obtain ⟨e1, e2⟩ := (and_true_iff _ _).1 h'
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hlt | heq
    · exact chunk_step lo A len e1 n hlt
    · rw [heq]; exact e2

/-- A decided range gives the census on each of its prime shells. -/
theorem chunk_rows {lo A len : Nat} (hc : chunkB lo A len = true)
    (hcut : 4 * (4 * (lo + len) + 1) < 3 * (A + 1) * (A + 1)) {κ : Nat} (h1 : lo ≤ κ) (h2 : κ < lo + len)
    (hp : FRC.Nat.isPrime (4 * κ + 1)) : Row κ := by
  obtain ⟨n, hn⟩ := Nat.le.dest h1
  have hlt : n < len := by
    rcases Nat.lt_or_ge n len with h | h
    · exact h
    · exact absurd (Nat.lt_of_le_of_lt (Nat.add_le_add_left h lo) (hn ▸ h2)) (Nat.lt_irrefl _)
  have hs := chunk_step lo A len hc n hlt
  rw [hn] at hs
  rcases (or_true_iff _ _).1 hs with e | e
  · rw [divB_prime hp 112] at e; exact absurd e (by decide)
  · have hle : 4 * (4 * κ + 1) ≤ 4 * (4 * (lo + len) + 1) :=
      Nat.mul_le_mul_left 4 (Nat.succ_le_succ (Nat.mul_le_mul_left 4 (Nat.le_of_lt h2)))
    exact rowB_sound (Nat.lt_of_le_of_lt hle hcut) e

/-! ## The thirteen ranges, decided by the kernel -/

theorem range_0 : chunkB 1 35 240 = true := by decide +kernel
theorem range_1 : chunkB 241 50 240 = true := by decide +kernel
theorem range_2 : chunkB 481 62 240 = true := by decide +kernel
theorem range_3 : chunkB 721 71 240 = true := by decide +kernel
theorem range_4 : chunkB 961 80 240 = true := by decide +kernel
theorem range_5 : chunkB 1201 87 240 = true := by decide +kernel
theorem range_6 : chunkB 1441 94 240 = true := by decide +kernel
theorem range_7 : chunkB 1681 101 240 = true := by decide +kernel
theorem range_8 : chunkB 1921 107 240 = true := by decide +kernel
theorem range_9 : chunkB 2161 113 240 = true := by decide +kernel
theorem range_10 : chunkB 2401 118 240 = true := by decide +kernel
theorem range_11 : chunkB 2641 123 240 = true := by decide +kernel
theorem range_12 : chunkB 2881 129 240 = true := by decide +kernel

/-- 48:C5, the census in the form with `cap3 κ = 3⌈κ/3⌉`: on a prime shell `p = 4κ + 1` below 12481, `3F ≤ 2·cap3 κ`,
with equality exactly on 5, 13, 17, 29 and 41. -/
theorem census_rows {κ : Nat} (hp : FRC.Nat.isPrime (4 * κ + 1)) (hlt : 4 * κ + 1 < 12481) : Row κ := by
  have h1 : 1 ≤ κ := by
    cases κ with
    | zero => exact absurd hp.1 (by decide)
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  rcases Nat.lt_or_ge κ 241 with h | h0
  · exact chunk_rows range_0 (by decide) h1 h hp
  rcases Nat.lt_or_ge κ 481 with h | h1
  · exact chunk_rows range_1 (by decide) h0 h hp
  rcases Nat.lt_or_ge κ 721 with h | h2
  · exact chunk_rows range_2 (by decide) h1 h hp
  rcases Nat.lt_or_ge κ 961 with h | h3
  · exact chunk_rows range_3 (by decide) h2 h hp
  rcases Nat.lt_or_ge κ 1201 with h | h4
  · exact chunk_rows range_4 (by decide) h3 h hp
  rcases Nat.lt_or_ge κ 1441 with h | h5
  · exact chunk_rows range_5 (by decide) h4 h hp
  rcases Nat.lt_or_ge κ 1681 with h | h6
  · exact chunk_rows range_6 (by decide) h5 h hp
  rcases Nat.lt_or_ge κ 1921 with h | h7
  · exact chunk_rows range_7 (by decide) h6 h hp
  rcases Nat.lt_or_ge κ 2161 with h | h8
  · exact chunk_rows range_8 (by decide) h7 h hp
  rcases Nat.lt_or_ge κ 2401 with h | h9
  · exact chunk_rows range_9 (by decide) h8 h hp
  rcases Nat.lt_or_ge κ 2641 with h | h10
  · exact chunk_rows range_10 (by decide) h9 h hp
  rcases Nat.lt_or_ge κ 2881 with h | h11
  · exact chunk_rows range_11 (by decide) h10 h hp
  rcases Nat.lt_or_ge κ 3121 with h | h12
  · exact chunk_rows range_12 (by decide) h11 h hp
  · exact absurd (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.mul_le_mul_left 4 (Nat.le_trans (by decide : 3120 ≤ 3121) h12))) hlt) (Nat.lt_irrefl _)

/-! ## The census with `N = ⌈κ/3⌉`, and the five shells -/

theorem lt_three {r : Nat} (h : r < 3) : r = 0 ∨ r = 1 ∨ r = 2 :=
  match r, h with
  | 0, _ => .inl rfl
  | 1, _ => .inr (.inl rfl)
  | 2, _ => .inr (.inr rfl)
  | r + 3, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 r))

theorem three_pin {q N : Nat} (lo : 3 * q ≤ 3 * N) (hi : 3 * N < 3 * (q + 1)) : N = q := by
  have h1 : q ≤ N := Nat.le_of_mul_le_mul_left lo (by decide)
  rcases Nat.lt_or_ge N (q + 1) with h | h
  · exact Nat.le_antisymm (Nat.le_of_lt_succ h) h1
  · exact absurd (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 3 h) hi) (Nat.lt_irrefl _)

theorem three_up {q N : Nat} (h : 3 * q < 3 * N) : q + 1 ≤ N := by
  rcases Nat.lt_or_ge q N with h' | h'
  · exact h'
  · exact absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left 3 h')) (Nat.lt_irrefl _)

/-- `cap3 κ = 3N` for `N = ⌈κ/3⌉`, that is `κ ≤ 3N < κ + 3`. -/
theorem cap3_spec {κ N : Nat} (h1 : κ ≤ 3 * N) (h2 : 3 * N < κ + 3) : cap3 κ = 3 * N := by
  obtain ⟨q, hq⟩ := FRC.Nat.mod_spec 3 (by decide) κ
  have hc : cap3 κ = κ + cond (Nat.beq (κ % 3) 0) 0 (cond (Nat.beq (κ % 3) 1) 2 1) := rfl
  rcases lt_three (FRC.Nat.mod_lt' κ (by decide : 0 < 3)) with hr | hr | hr
  · rw [hr] at hq hc
    have e : κ = 3 * q := hq
    rw [e] at h1 h2
    have hN : N = q := three_pin h1 h2
    rw [hc, e, hN]; rfl
  · rw [hr] at hq hc
    have e : κ = 3 * q + 1 := hq
    rw [e] at h1 h2
    have hN : N = q + 1 := three_pin (Nat.mul_le_mul_left 3 (three_up (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1)))
      (Nat.lt_of_lt_of_le h2 (Nat.le_add_right (3 * q + 4) 2))
    rw [hc, e, hN]; rfl
  · rw [hr] at hq hc
    have e : κ = 3 * q + 2 := hq
    rw [e] at h1 h2
    have hN : N = q + 1 := three_pin (Nat.mul_le_mul_left 3 (three_up (Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_succ _)) h1)))
      (Nat.lt_of_lt_of_le h2 (Nat.le_add_right (3 * q + 5) 1))
    rw [hc, e, hN]; rfl

/-- 48:C5, the census: on a prime shell `p = 4κ + 1` below 12481, with `N = ⌈κ/3⌉`, the reduced forms number at
most `2N`, and exactly `2N` on 5, 13, 17, 29 and 41 and on no other. The kernel counts the forms of each shell. -/
theorem census {p κ N : Nat} (hp : FRC.Nat.isPrime p) (hκ : p = 4 * κ + 1) (hlt : p < 12481) (h1 : κ ≤ 3 * N)
    (h2 : 3 * N < κ + 3) : forms p p ≤ 2 * N ∧ (forms p p = 2 * N ↔ five p) := by
  subst hκ
  obtain ⟨r1, r2⟩ := census_rows hp hlt
  rw [cap3_spec h1 h2, Nat.mul_left_comm 2 3 N] at r1 r2
  exact ⟨Nat.le_of_mul_le_mul_left r1 (by decide),
    ⟨fun e => r2.1 (by rw [e]), fun e => Nat.eq_of_mul_eq_mul_left (by decide) (r2.2 e)⟩⟩

/-- The cut of a number: the largest `A` with `3A² ≤ n`. -/
theorem exists_cut : ∀ n : Nat, ∃ A, 3 * A * A ≤ n ∧ n < 3 * (A + 1) * (A + 1)
  | 0 => ⟨0, Nat.le_refl 0, by decide⟩
  | n + 1 => by
    obtain ⟨A, hA1, hA2⟩ := exists_cut n
    rcases Nat.lt_or_ge (n + 1) (3 * (A + 1) * (A + 1)) with h | h
    · exact ⟨A, Nat.le_succ_of_le hA1, h⟩
    · have s1 : 3 * (A + 1) < 3 * (A + 1 + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by decide)
      have s2 : 3 * (A + 1) * (A + 1) < 3 * (A + 1 + 1) * (A + 1) := Nat.mul_lt_mul_of_pos_right s1 (Nat.zero_lt_succ A)
      have s3 : 3 * (A + 1 + 1) * (A + 1) ≤ 3 * (A + 1 + 1) * (A + 1 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      exact ⟨A + 1, h, Nat.lt_of_le_of_lt hA2 (Nat.lt_of_lt_of_le s2 s3)⟩

/-- 48:C6, the five shells: on a prime shell `p = 4κ + 1`, with `N = ⌈κ/3⌉`, the reduced forms number `2N` exactly
on 5, 13, 17, 29 and 41. Below 12481 this is the census; from 12481 on, `law_of_counts` gives `3F < κ`. -/
theorem five_shells {p κ N : Nat} (hp : FRC.Nat.isPrime p) (hκ : p = 4 * κ + 1) (h1 : κ ≤ 3 * N)
    (h2 : 3 * N < κ + 3) : forms p p = 2 * N ↔ five p := by
  rcases Nat.lt_or_ge p 12481 with hlt | hge
  · exact (census hp hκ hlt h1 h2).2
  · obtain ⟨A, hA1, hA2⟩ := exists_cut (4 * p)
    have h129 : 129 ≤ A := by
      rcases Nat.lt_or_ge A 129 with h | h
      · have h3 : 3 * (A + 1) * (A + 1) ≤ 3 * 129 * 129 := Nat.mul_le_mul (Nat.mul_le_mul_left 3 h) h
        have h4 : 3 * 129 * 129 < 4 * p :=
          Nat.lt_of_lt_of_le (by decide : 3 * 129 * 129 < 4 * 12481) (Nat.mul_le_mul_left 4 hge)
        exact absurd (Nat.lt_trans (Nat.lt_of_lt_of_le hA2 h3) h4) (Nat.lt_irrefl _)
      · exact h
    have hlaw := law_of_counts hp hκ hA1 hA2 h129
    constructor
    · intro e
      rw [e] at hlaw
      have h5 : 3 * N ≤ 3 * (2 * N) := Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_left N (by decide))
      exact absurd (Nat.lt_of_lt_of_le hlaw h1) (Nat.not_lt_of_le h5)
    · intro e
      have h41 : p ≤ 41 := by
        rcases e with e | e | e | e | e <;> rw [e] <;> decide
      exact absurd (Nat.le_trans hge h41) (by decide)

end FRC.CountLaw
