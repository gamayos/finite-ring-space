import FrcCore.Theme.KurepaWilson

/-!
# FrcCore.Theme.KurepaVector — the vector `f(a) = Σ k! a^k` on an odd prime shell (24-kurepa)

The sums of the powers over the nonzero residues of a prime shell: `Σ x^m = 0` for `0 < m < p - 1`, and `-1` when
every power is `1`. The vector `f` sums to zero over the nonzero residues (24:E3). With `c j` the inverse of `j!`,
`f(a) = -Σ c j (-1/a)^j` (24:E3), and at `a = 1` the left factorial is minus the alternating sum of the inverse
factorials (24:E7). No generator and no axioms.
-/

namespace FRC

namespace Kurepa

variable {p : Nat} [Pos p]

theorem sum_swap (F : Nat → Nat → Shell p) (n : Nat) : ∀ m,
    Shell.sumRange (fun j => Shell.sumRange (fun k => F j k) n) m =
    Shell.sumRange (fun k => Shell.sumRange (fun j => F j k) m) n
  | 0 => by
    rw [Shell.sumRange_zero]
    exact (Shell.sum_zero n (fun k _ => Shell.sumRange_zero _)).symm
  | m + 1 => by
    rw [Shell.sumRange_succ, sum_swap F n m, ← Shell.sum_add]
    exact Shell.sum_congr n (fun k _ => (Shell.sumRange_succ _ m).symm)

theorem sum_one : ∀ n, Shell.sumRange (fun _ => (1 : Shell p)) n = Shell.ofNat n
  | 0 => rfl
  | n + 1 => by
    rw [Shell.sumRange_succ, sum_one n]
    exact ofNat_add' n 1

theorem ofNat_pred : (Shell.ofNat (p - 1) : Shell p) = -1 := by
  apply Shell.eq_neg_of_add_eq_zero
  show (Shell.ofNat (p - 1) : Shell p) + Shell.ofNat 1 = 0
  rw [ofNat_add', FRC.Nat.sub_add_cancel Shell.hp]
  exact ofNat_self

/-- The sum of the `m`-th powers of the nonzero residues is `-1` when every one of them is `1`. -/
theorem pow_sum_of_one {m : Nat} (h : ∀ j, j < p - 1 → (Shell.Prime.nonzero j : Shell p) ^ m = 1) :
    Shell.sumRange (fun j => (Shell.Prime.nonzero j : Shell p) ^ m) (p - 1) = -1 := by
  rw [Shell.sum_congr (p - 1) h, sum_one]
  exact ofNat_pred

/-- The sum of the `m`-th powers of the nonzero residues of a prime shell is zero for `0 < m < p - 1`. -/
theorem pow_sum_zero (hp : FRC.Nat.isPrime p) {m : Nat} (hm : 0 < m) (hlt : m < p - 1) :
    Shell.sumRange (fun j => (Shell.Prime.nonzero j : Shell p) ^ m) (p - 1) = 0 := by
  obtain ⟨a, ha, ham⟩ := Shell.Prime.exists_pow_ne_one hp hm hlt
  have hv : ∀ j, j < p - 1 → 0 < (a * Shell.Prime.nonzero j).val := fun j hj =>
    Shell.Prime.val_pos (Shell.Prime.mul_ne_zero hp ha (Shell.Prime.nonzero_ne_zero hj))
  have hlt' : ∀ j, j < p - 1 → Shell.Prime.nonzeroIndex a j < p - 1 := fun j hj =>
    FRC.Nat.pred_lt_pred (hv j hj) (a * Shell.Prime.nonzero j).lt
  have hinj : ∀ i j, i < p - 1 → j < p - 1 →
      Shell.Prime.nonzeroIndex a i = Shell.Prime.nonzeroIndex a j → i = j := fun i j hi hj e => by
    have e2 : (Shell.Prime.nonzero i : Shell p) = Shell.Prime.nonzero j :=
      Shell.Prime.mul_left_cancel hp ha (Shell.ext (FRC.Nat.eq_of_pred_eq (hv i hi) (hv j hj) e))
    exact Nat.succ.inj (Shell.Poly.Frame.ofNat_inj_lt (FRC.Nat.succ_lt_of_lt_pred hi)
      (FRC.Nat.succ_lt_of_lt_pred hj) e2)
  have hF : ∀ j, j < p - 1 → (Shell.Prime.nonzero (Shell.Prime.nonzeroIndex a j) : Shell p) ^ m =
      a ^ m * Shell.Prime.nonzero j ^ m := fun j hj => by
    have e : (Shell.Prime.nonzero (Shell.Prime.nonzeroIndex a j) : Shell p) = a * Shell.Prime.nonzero j := by
      show Shell.ofNat ((a * Shell.Prime.nonzero j).val - 1 + 1) = a * Shell.Prime.nonzero j
      rw [FRC.Nat.sub_add_cancel (hv j hj), Shell.ofNat_val]
    rw [e, Shell.mul_pow]
  have hperm : Shell.sumRange (fun j => (Shell.Prime.nonzero (Shell.Prime.nonzeroIndex a j) : Shell p) ^ m) (p - 1) =
      Shell.sumRange (fun j => (Shell.Prime.nonzero j : Shell p) ^ m) (p - 1) :=
    Shell.sum_perm (fun j => (Shell.Prime.nonzero j : Shell p) ^ m) (Shell.Prime.nonzeroIndex a) (p - 1) hlt' hinj
  rw [Shell.sum_congr (p - 1) hF, Shell.sum_mul_left] at hperm
  generalize Shell.sumRange (fun j => (Shell.Prime.nonzero j : Shell p) ^ m) (p - 1) = S at hperm ⊢
  have hz : (a ^ m + -1) * S = 0 := by
    rw [Shell.right_distrib, hperm, ← Shell.neg_mul, Shell.one_mul, Shell.add_neg]
  cases Shell.Prime.mul_eq_zero hp hz with
  | inl h => exact absurd (Shell.Prime.eq_of_sub_eq_zero h) ham
  | inr h => exact h

/-- The vector `f(a) = Σ_{k<p} k! a^k` of 24:E3. -/
def fS (a : Shell p) : Shell p := Shell.sumRange (fun k => factS k * a ^ k) p

/-- 24:E3, the sum: `f` sums to zero over the nonzero residues of an odd prime shell. -/
theorem f_sum {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) :
    Shell.sumRange (fun j => fS (Shell.Prime.nonzero j : Shell p)) (p - 1) = 0 := by
  have hp1 : p - 1 = q + 1 := by rw [← hq]; rfl
  have key : ∀ G : Nat → Shell p, G 0 + Shell.sumRange (fun l => G (l + 1)) q + G (q + 1) = 0 →
      Shell.sumRange G p = 0 := fun G h => by
    have e : Shell.sumRange G p = Shell.sumRange G (q + 1 + 1) := congrArg (Shell.sumRange G) hq.symm
    rw [e, Shell.sumRange_succ, Shell.sumRange_succ']
    exact h
  show Shell.sumRange (fun j => Shell.sumRange (fun k => factS k * (Shell.Prime.nonzero j : Shell p) ^ k) p)
    (p - 1) = 0
  rw [sum_swap, Shell.sum_congr p
    (fun k _ => Shell.sum_mul_left (fun j => (Shell.Prime.nonzero j : Shell p) ^ k) (factS k) (p - 1))]
  refine key _ ?_
  have h0 : Shell.sumRange (fun j => (Shell.Prime.nonzero j : Shell p) ^ 0) (p - 1) = -1 :=
    pow_sum_of_one (fun _ _ => rfl)
  have hmid : ∀ l, l < q → (factS (l + 1) : Shell p) *
      Shell.sumRange (fun j => (Shell.Prime.nonzero j : Shell p) ^ (l + 1)) (p - 1) = 0 := fun l hl => by
    have hl' : l + 1 < p - 1 := by rw [hp1]; exact Nat.succ_lt_succ hl
    rw [pow_sum_zero hp (Nat.zero_lt_succ l) hl', Shell.mul_zero]
  have htop : Shell.sumRange (fun j => (Shell.Prime.nonzero j : Shell p) ^ (q + 1)) (p - 1) = -1 :=
    pow_sum_of_one (fun j hj => by
      have h := Shell.Prime.fermat hp (Shell.Prime.nonzero_ne_zero hj)
      rw [hp1] at h
      exact h)
  show (factS 0 : Shell p) * Shell.sumRange (fun j => (Shell.Prime.nonzero j : Shell p) ^ 0) (p - 1) +
    Shell.sumRange (fun l => (factS (l + 1) : Shell p) *
      Shell.sumRange (fun j => (Shell.Prime.nonzero j : Shell p) ^ (l + 1)) (p - 1)) q +
    factS (q + 1) * Shell.sumRange (fun j => (Shell.Prime.nonzero j : Shell p) ^ (q + 1)) (p - 1) = 0
  rw [h0, Shell.sum_zero q hmid, htop, wilson hq hp hodd]
  show (1 : Shell p) * -1 + 0 + -1 * -1 = 0
  rw [Shell.one_mul, Shell.add_zero, Shell.neg_mul_neg, Shell.one_mul, Shell.neg_add]

theorem neg_one_pow_double (n : Nat) : (-1 : Shell p) ^ n * (-1) ^ n = 1 := by
  rw [← Shell.mul_pow, Shell.neg_mul_neg, Shell.one_mul, Shell.one_pow]

theorem ring_five (s n F A : Shell p) : s * n * F * (s * A) = s * s * (n * (F * A)) := by
  rw [Shell.mul_mul_mul_comm (s * n) F s A, Shell.mul_assoc s n s, Shell.mul_comm n s, ← Shell.mul_assoc s s n,
    Shell.mul_assoc (s * s) n (F * A)]

/-- The inverse of `j!` on an odd prime shell is `(-1)^(j+1) (p - 1 - j)!`, by Wilson's reflection. -/
theorem inv_fact {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) (c : Nat → Shell p)
    (hc : ∀ j, j < p → factS j * c j = 1) {j m : Nat} (h : j + m = q + 1) :
    c j = (-1 : Shell p) ^ j * -1 * factS m := by
  have hle : j ≤ q + 1 := by rw [← h]; exact Nat.le_add_right j m
  have hj : j < p := by rw [← hq]; exact Nat.lt_succ_of_le hle
  have hne : (factS j : Shell p) ≠ 0 := fun e => by
    have h1 := hc j hj
    rw [e, Shell.zero_mul] at h1
    exact Shell.Prime.one_ne_zero hp h1.symm
  apply Shell.Prime.mul_left_cancel hp hne
  rw [hc j hj, ← Shell.pow_succ, Shell.mul_left_comm, wilson_reflection hq hp hodd j m h, neg_one_pow_double]

/-- 24:E3: `f(a) = -Σ_j c j (-b)^j` with `a b = 1` and `c j` the inverse of `j!`, on an odd prime shell. -/
theorem f_eq_neg_exp {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) (c : Nat → Shell p)
    (hc : ∀ j, j < p → factS j * c j = 1) {a b : Shell p} (hab : a * b = 1) :
    fS a = -(Shell.sumRange (fun j => c j * (-b) ^ j) p) := by
  have ha : a ≠ 0 := fun e => by
    rw [e, Shell.zero_mul] at hab
    exact Shell.Prime.one_ne_zero hp hab.symm
  have hp1 : p - 1 = q + 1 := by rw [← hq]; rfl
  have hfer : a ^ (q + 1) = 1 := by
    have h := Shell.Prime.fermat hp ha
    rw [hp1] at h
    exact h
  have hterm : ∀ j, j < p → c j * (-b) ^ j = -(factS (q + 1 - j) * a ^ (q + 1 - j)) := fun j hj => by
    have hj' : j < q + 2 := by rw [hq]; exact hj
    have hle : j ≤ q + 1 := Nat.le_of_lt_succ hj'
    have hjm : j + (q + 1 - j) = q + 1 := FRC.Nat.add_sub_of_le hle
    have hb : b ^ j = a ^ (q + 1 - j) := by
      have h1 : a ^ j * b ^ j = 1 := by rw [← Shell.mul_pow, hab, Shell.one_pow]
      have h2 : a ^ j * a ^ (q + 1 - j) = 1 := by rw [← Shell.pow_add, hjm, hfer]
      calc b ^ j = a ^ j * a ^ (q + 1 - j) * b ^ j := by rw [h2, Shell.one_mul]
        _ = a ^ (q + 1 - j) * (a ^ j * b ^ j) := by
          rw [Shell.mul_comm (a ^ j) (a ^ (q + 1 - j)), Shell.mul_assoc]
        _ = a ^ (q + 1 - j) := by rw [h1, Shell.mul_one]
    have hneg : (-b) ^ j = (-1 : Shell p) ^ j * b ^ j := by rw [← Shell.mul_pow, Shell.neg_one_mul]
    rw [inv_fact hq hp hodd c hc hjm, hneg, hb, ring_five, neg_one_pow_double, Shell.one_mul, Shell.neg_one_mul]
  have hlt : ∀ j, j < p → q + 1 - j < p := fun j _ => by
    rw [← hq]; exact Nat.lt_succ_of_le (Nat.sub_le (q + 1) j)
  have hinj : ∀ i j, i < p → j < p → q + 1 - i = q + 1 - j → i = j := fun i j hi hj e => by
    have hi' : i < q + 2 := by rw [hq]; exact hi
    have hj' : j < q + 2 := by rw [hq]; exact hj
    have ei := FRC.Nat.add_sub_of_le (Nat.le_of_lt_succ hi')
    have ej := FRC.Nat.add_sub_of_le (Nat.le_of_lt_succ hj')
    rw [e] at ei
    exact FRC.Nat.add_right_cancel (ei.trans ej.symm)
  rw [Shell.sum_congr p hterm, Shell.sum_neg, Shell.neg_neg]
  exact (Shell.sum_perm (fun k => factS k * a ^ k) (fun j => q + 1 - j) p hlt hinj).symm

theorem KS_sum : ∀ n, Shell.sumRange (fun k => (factS k : Shell p)) n = KS n
  | 0 => rfl
  | n + 1 => congrArg (fun x => x + factS n) (KS_sum n)

/-- `f(1)` is the left factorial `K p` read on the shell. -/
theorem fS_one : fS (1 : Shell p) = Shell.ofNat (K p) := by
  have h1 : ∀ k, k < p → (factS k : Shell p) * (1 : Shell p) ^ k = factS k := fun k _ => by
    rw [Shell.one_pow, Shell.mul_one]
  show Shell.sumRange (fun k => factS k * (1 : Shell p) ^ k) p = Shell.ofNat (K p)
  rw [Shell.sum_congr p h1, KS_sum, KS_eq]

/-- 24:E7: on an odd prime shell the left factorial is minus the alternating sum of the inverse factorials. -/
theorem left_factorial_coefficients {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1)
    (c : Nat → Shell p) (hc : ∀ j, j < p → factS j * c j = 1) :
    (Shell.ofNat (K p) : Shell p) = -(Shell.sumRange (fun j => c j * (-1 : Shell p) ^ j) p) := by
  rw [← fS_one]
  exact f_eq_neg_exp hq hp hodd c hc (Shell.one_mul 1)

theorem eq_zero_iff_of_eq_neg {x y : Shell p} (h : x = -y) : x = 0 ↔ y = 0 :=
  ⟨fun hx => by rw [← Shell.neg_neg y, ← h, hx, Shell.neg_zero], fun hy => by rw [h, hy, Shell.neg_zero]⟩

/-- 24:E7: `K p` vanishes on the shell exactly when the alternating sum of the inverse factorials vanishes. -/
theorem kurepa_iff_coefficients {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1)
    (c : Nat → Shell p) (hc : ∀ j, j < p → factS j * c j = 1) :
    (Shell.ofNat (K p) : Shell p) = 0 ↔ Shell.sumRange (fun j => c j * (-1 : Shell p) ^ j) p = 0 :=
  eq_zero_iff_of_eq_neg (left_factorial_coefficients hq hp hodd c hc)

/-! ### The product of the changes of frame (24:E9)

The maps `x ↦ r x + 1` take the origin to the unit. With the ratios `a, 2a, …, n a`, the map of ratio `n a` first,
their product is `x ↦ n! aⁿ x + Σ_{k<n} k! aᵏ` on every shell. On an odd prime shell the product of the `p - 1`
maps is the reflection `x ↦ f(a) + 1 - x`. At `a = 1`, after the exchange `x ↦ 1 - x` of origin and unit, the
product is the walk with step `K p`, and it is the exchange itself exactly when `p` divides `K p`. -/

/-- The product of the maps `x ↦ k a x + 1` for `k = 1, …, n`: the map of `k = n` acts first. -/
def frameProduct (a : Shell p) : Nat → Shell p → Shell p
  | 0, x => x
  | n + 1, x => frameProduct a n (Shell.ofNat (n + 1) * a * x + 1)

/-- 24:E9: the product of the first `n` maps is `x ↦ n! aⁿ x + Σ_{k<n} k! aᵏ`, on every shell. -/
theorem frameProduct_eq (a : Shell p) : ∀ n (x : Shell p),
    frameProduct a n x = factS n * a ^ n * x + Shell.sumRange (fun k => factS k * a ^ k) n
  | 0, x => by
    show x = 1 * a ^ 0 * x + 0
    rw [Shell.pow_zero, Shell.one_mul, Shell.one_mul, Shell.add_zero]
  | n + 1, x => by
    have e : factS n * a ^ n * (Shell.ofNat (n + 1) * a * x) = Shell.ofNat (n + 1) * factS n * a ^ (n + 1) * x := by
      rw [Shell.pow_succ, ← Shell.mul_assoc (factS n * a ^ n) (Shell.ofNat (n + 1) * a) x,
        Shell.mul_mul_mul_comm (factS n) (a ^ n) (Shell.ofNat (n + 1)) a, Shell.mul_comm (factS n) (Shell.ofNat (n + 1))]
    show frameProduct a n (Shell.ofNat (n + 1) * a * x + 1) = Shell.ofNat (n + 1) * factS n * a ^ (n + 1) * x
      + (Shell.sumRange (fun k => factS k * a ^ k) n + factS n * a ^ n)
    rw [frameProduct_eq a n, Shell.left_distrib, Shell.mul_one, Shell.add_assoc, Shell.add_comm (factS n * a ^ n), e]

/-- **24:E9, the integers.** With the ratios `1, 2, …, n` the product is `x ↦ n! x + K n`, on every shell. -/
theorem frameProduct_one (n : Nat) (x : Shell p) : frameProduct (1 : Shell p) n x = factS n * x + KS n := by
  rw [frameProduct_eq, Shell.one_pow, Shell.mul_one, ← KS_sum n]
  exact congrArg (fun s => factS n * x + s) (Shell.sum_congr n (fun l _ => by rw [Shell.one_pow, Shell.mul_one]))

/-- **24:E9, the reflection.** On an odd prime shell of `q + 2` states, with the ratios `a, 2a, …, (p - 1) a` for a
nonzero `a`, the product is the reflection `x ↦ f(a) + 1 - x`. -/
theorem frameProduct_reflection {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1)
    {a : Shell p} (ha : a ≠ 0) (x : Shell p) : frameProduct a (q + 1) x = fS a + 1 + -x := by
  have hpq : p - 1 = q + 1 := congrArg (fun n => n - 1) hq.symm
  have hf : a ^ (q + 1) = 1 := by rw [← hpq]; exact Shell.Prime.fermat hp ha
  have ef : fS a = Shell.sumRange (fun k => factS k * a ^ k) (q + 1) + -1 := by
    have e1 : fS a = Shell.sumRange (fun k => factS k * a ^ k) (q + 2) :=
      congrArg (fun n => Shell.sumRange (fun k => factS k * a ^ k) n) hq.symm
    rw [e1, Shell.sumRange_succ, wilson hq hp hodd, hf, Shell.mul_one]
  rw [frameProduct_eq, wilson hq hp hodd, hf, Shell.mul_one, Shell.neg_one_mul, ef,
    Shell.add_assoc (Shell.sumRange (fun k => factS k * a ^ k) (q + 1)) (-1) 1, Shell.neg_add, Shell.add_zero,
    Shell.add_comm]

/-- 24:E9: the product is the exchange `x ↦ 1 - x` of origin and unit exactly when `f(a) = 0`. -/
theorem frameProduct_exchange_iff {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1)
    {a : Shell p} (ha : a ≠ 0) : (∀ x : Shell p, frameProduct a (q + 1) x = 1 + -x) ↔ fS a = 0 := by
  constructor
  · intro h
    have h' := h 0
    rw [frameProduct_reflection hq hp hodd ha, Shell.neg_zero, Shell.add_zero] at h'
    exact Shell.add_right_cancel ((h'.trans (Shell.add_zero 1)).trans (Shell.zero_add 1).symm)
  · intro h x
    rw [frameProduct_reflection hq hp hodd ha, h, Shell.zero_add]

/-- **24:E9, the walk of all the parts.** With the ratios in the order of the counts, the product after the exchange
`x ↦ 1 - x` is the walk with step `K p`. -/
theorem frameProduct_walk {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) (x : Shell p) :
    frameProduct (1 : Shell p) (q + 1) (1 + -x) = x + Shell.ofNat (K p) := by
  rw [frameProduct_reflection hq hp hodd (Shell.Prime.one_ne_zero hp), fS_one, Shell.neg_add_rev, Shell.neg_neg,
    Shell.add_assoc, ← Shell.add_assoc 1 (-1) x, Shell.add_neg, Shell.zero_add, Shell.add_comm]

/-- **24:E9, Kurepa's condition.** With the ratios in the order of the counts, the product is the exchange of origin
and unit exactly when `p` divides `K p`. -/
theorem kurepa_iff_not_exchange {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) :
    (∀ x : Shell p, frameProduct (1 : Shell p) (q + 1) x = 1 + -x) ↔ (Shell.ofNat (K p) : Shell p) = 0 := by
  rw [← fS_one]
  exact frameProduct_exchange_iff hq hp hodd (Shell.Prime.one_ne_zero hp)

end Kurepa

end FRC
