import FrcCore.Theme.KurepaCounts

/-!
# FrcCore.Theme.KurepaWilson — Wilson's theorem on a prime shell, with no generator (24-kurepa)

The polynomial `(X - 1)(X - 2)⋯(X - (p - 1)) - (X^(p-1) - 1)` has degree at most `p - 2` and vanishes at the
`p - 1` nonzero residues, by Fermat's theorem. The root bound makes every coefficient zero, and the constant
coefficient is `(p - 1)! + 1`. Wilson's reflection `k! m! = (-1)^(k+1)` at `k + m = p - 1` follows, and with it
24:D3, 24:D5 and 24:E6 (i), (ii). No axioms.
-/

namespace FRC

namespace Kurepa

variable {p : Nat} [Pos p]

/-- The polynomial `(X - 1)(X - 2)⋯(X - k)`. -/
def W : Nat → Shell.Poly p
  | 0 => fun i => if i = 0 then 1 else 0
  | k + 1 => Shell.Poly.mul (Shell.Poly.linear (Shell.ofNat (k + 1))) (W k)

theorem W_bound : ∀ k, Shell.Poly.Bound (W k : Shell.Poly p) k
  | 0 => fun i hi => by
    show (if i = 0 then 1 else 0 : Shell p) = 0
    rw [ite_eq_right (Nat.ne_of_gt hi)]
  | k + 1 => by
    have h := Shell.Poly.mul_bound (Shell.Poly.linear_bound (Shell.ofNat (k + 1) : Shell p)) (W_bound k)
    rw [Nat.add_comm 1 k] at h
    exact h

theorem W_top : ∀ k, (W k : Shell.Poly p) k = 1
  | 0 => by
    show (if 0 = 0 then 1 else 0 : Shell p) = 1
    rw [ite_eq_left rfl]
  | k + 1 => by
    show Shell.Poly.mul (Shell.Poly.linear (Shell.ofNat (k + 1))) (W k) (k + 1) = 1
    rw [Shell.Poly.mul_linear_succ, W_top k, W_bound k (k + 1) (Nat.lt_succ_self k), Shell.mul_zero,
      Shell.neg_zero, Shell.add_zero]

theorem W_const : ∀ k, (W k : Shell.Poly p) 0 = (-1 : Shell p) ^ k * factS k
  | 0 => by
    show (if 0 = 0 then 1 else 0 : Shell p) = (-1 : Shell p) ^ 0 * 1
    rw [ite_eq_left rfl, Shell.pow_zero, Shell.mul_one]
  | k + 1 => by
    show Shell.Poly.mul (Shell.Poly.linear (Shell.ofNat (k + 1))) (W k) 0
      = (-1 : Shell p) ^ (k + 1) * (Shell.ofNat (k + 1) * factS k)
    rw [Shell.Poly.mul_linear_zero, W_const k, Shell.pow_succ, ← Shell.mul_neg ((-1 : Shell p) ^ k) 1,
      Shell.mul_one, ← Shell.neg_mul ((-1 : Shell p) ^ k) (Shell.ofNat (k + 1) * factS k),
      Shell.mul_left_comm ((-1 : Shell p) ^ k) (Shell.ofNat (k + 1)) (factS k)]

theorem W_roots : ∀ k j, j < k → Shell.Poly.eval (W k : Shell.Poly p) k (Shell.ofNat (j + 1)) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, j, h => by
    show Shell.Poly.eval (Shell.Poly.mul (Shell.Poly.linear (Shell.ofNat (k + 1))) (W k)) (k + 1)
      (Shell.ofNat (j + 1)) = 0
    rw [Shell.Poly.eval_mul_linear (W_bound k)]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl hlt => rw [W_roots k j hlt, Shell.mul_zero]
    | inr heq => rw [heq, Shell.add_neg, Shell.zero_mul]

theorem eval_sub (f g : Shell.Poly p) (n : Nat) (a : Shell p) :
    Shell.Poly.eval (fun i => f i + -(g i)) n a = Shell.Poly.eval f n a + -(Shell.Poly.eval g n a) := by
  unfold Shell.Poly.eval
  rw [← Shell.sum_neg, ← Shell.sum_add]
  exact Shell.sum_congr _ (fun l _ => by rw [Shell.right_distrib, ← Shell.neg_mul])

/-- The constant coefficient: `(X - 1)⋯(X - (p - 1))` and `X^(p-1) - 1` agree at degree zero. -/
theorem wilson_poly {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) :
    (W (q + 1) : Shell.Poly p) 0 + 1 = 0 := by
  let f : Shell.Poly p := fun i => W (q + 1) i + -(Shell.Poly.xn1 (q + 1) i)
  have hf : Shell.Poly.Bound f q := by
    intro i hi
    show W (q + 1) i + -(Shell.Poly.xn1 (q + 1) i) = 0
    cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with
    | inl hlt =>
      rw [W_bound (q + 1) i hlt, Shell.Poly.xn1_bound (q + 1) i hlt, Shell.neg_zero, Shell.add_zero]
    | inr heq =>
      rw [← heq, W_top, Shell.Poly.xn1_top, Shell.add_neg]
  have hlt : ∀ i, i ≤ q → i + 1 < p := fun i hi => by
    rw [← hq]; exact Nat.succ_lt_succ (Nat.lt_succ_of_le hi)
  have hinj : ∀ i j, i ≤ q → j ≤ q → (Shell.ofNat (i + 1) : Shell p) = Shell.ofNat (j + 1) → i = j :=
    fun i j hi hj h => Nat.succ.inj (Shell.Poly.Frame.ofNat_inj_lt (hlt i hi) (hlt j hj) h)
  have hroot : ∀ i, i ≤ q → Shell.Poly.eval f q (Shell.ofNat (i + 1)) = 0 := by
    intro i hi
    have ha : (Shell.ofNat (i + 1) : Shell p) ≠ 0 := Shell.Prime.ofNat_ne_zero (Nat.zero_lt_succ i) (hlt i hi)
    have hfer : (Shell.ofNat (i + 1) : Shell p) ^ (q + 1) = 1 := by
      have h := Shell.Prime.fermat hp ha
      have e : p - 1 = q + 1 := by rw [← hq]; rfl
      rw [e] at h; exact h
    rw [← Shell.Poly.eval_bound hf (Nat.le_succ q)]
    show Shell.Poly.eval (fun i => W (q + 1) i + -(Shell.Poly.xn1 (q + 1) i)) (q + 1) (Shell.ofNat (i + 1)) = 0
    rw [eval_sub, W_roots (q + 1) i (Nat.lt_succ_of_le hi), Shell.Poly.eval_xn1 (Nat.zero_lt_succ q), hfer,
      Shell.add_neg, Shell.neg_zero, Shell.add_zero]
  have h0 : f 0 = 0 :=
    Shell.Poly.root_bound_of (fun h => Shell.Prime.mul_eq_zero hp h) q f hf
      (fun i => Shell.ofNat (i + 1)) hinj hroot 0
  have hx : (Shell.Poly.xn1 (q + 1) : Shell.Poly p) 0 = -1 := by
    show (if 0 = q + 1 then 1 else if 0 = 0 then -1 else 0 : Shell p) = -1
    rw [ite_eq_right (Nat.ne_of_lt (Nat.zero_lt_succ q)), ite_eq_left rfl]
  have h1 : W (q + 1) 0 + -(Shell.Poly.xn1 (q + 1) 0) = (0 : Shell p) := h0
  rw [hx, Shell.neg_neg] at h1
  exact h1

/-- 24:D8: Wilson's theorem on an odd prime shell: `(p - 1)! = -1`. -/
theorem wilson {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) :
    (factS (q + 1) : Shell p) = -1 := by
  have h := wilson_poly hq hp
  have hs : (-1 : Shell p) ^ (q + 1) = 1 := by
    apply eq_one_of_mul_neg_one
    rw [← Shell.pow_succ, hq]
    exact neg_one_pow_odd hodd
  rw [W_const, hs, Shell.one_mul] at h
  exact Shell.eq_neg_of_add_eq_zero h

/-- 24:D8: Wilson's reflection: `k! m! = (-1)^(k+1)` when `k + m = p - 1`. -/
theorem wilson_reflection {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) :
    ∀ k m : Nat, k + m = q + 1 → (factS k : Shell p) * factS m = (-1) ^ (k + 1)
  | 0, m, h => by
    have e : m = q + 1 := by rw [← h, Nat.zero_add]
    rw [e, wilson hq hp hodd]
    show (1 : Shell p) * -1 = (-1) ^ (0 + 1)
    rw [Shell.one_mul, Nat.zero_add, Shell.pow_one]
  | k + 1, m, h => by
    have h' : k + (m + 1) = q + 1 := by
      rw [← h, Nat.add_assoc k 1 m, Nat.add_comm 1 m]
    have ih := wilson_reflection hq hp hodd k (m + 1) h'
    have hc : (Shell.ofNat (m + 1) : Shell p) = -Shell.ofNat (k + 1) := by
      apply Shell.eq_neg_of_add_eq_zero
      rw [ofNat_add']
      have e : m + 1 + (k + 1) = p := by
        rw [← hq, Nat.add_comm (m + 1) (k + 1), Nat.add_assoc k 1 (m + 1), Nat.add_comm 1 (m + 1)]
        exact congrArg Nat.succ h'
      rw [e]
      exact ofNat_self
    have ih2 : -(Shell.ofNat (k + 1) * (factS k * factS m)) = (-1 : Shell p) ^ (k + 1) := by
      rw [← ih]
      show -(Shell.ofNat (k + 1) * (factS k * factS m)) = factS k * (Shell.ofNat (m + 1) * factS m)
      rw [hc, ← Shell.neg_mul (Shell.ofNat (k + 1)) (factS m), ← Shell.mul_neg (factS k),
        Shell.mul_left_comm (factS k) (Shell.ofNat (k + 1)) (factS m)]
    show Shell.ofNat (k + 1) * factS k * factS m = (-1 : Shell p) ^ (k + 1 + 1)
    rw [Shell.pow_succ, ← ih2, Shell.neg_mul_neg, Shell.mul_one, Shell.mul_assoc]

/-- 24:D3: `(p - 2)! = 1` on an odd prime shell. -/
theorem factorial_sub_two {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) :
    (factS q : Shell p) = 1 := by
  have hw : Shell.ofNat (q + 1) * factS q = (-1 : Shell p) := wilson hq hp hodd
  have hc : (Shell.ofNat (q + 1) : Shell p) = -1 := by
    apply Shell.eq_neg_of_add_eq_zero
    show (Shell.ofNat (q + 1) : Shell p) + Shell.ofNat 1 = 0
    rw [ofNat_add', hq]
    exact ofNat_self
  rw [hc] at hw
  have e : (-1 : Shell p) * (-1 * factS q) = -1 * -1 := congrArg (fun x => (-1 : Shell p) * x) hw
  rw [← Shell.mul_assoc, neg_one_sq, Shell.one_mul] at e
  exact e

/-- 24:D5, the two divisibilities: `(p - 1)! + 1 = 0` and `D p - (p - 1)! = 0` on an odd prime shell. With
`derangement_second_order` they give `p K p = p W + p M` on the shell of `p²` states, where `p W = (p - 1)! + 1`
and `p M = D p - (p - 1)!`. -/
theorem wilson_quotients {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) :
    (factS (q + 1) : Shell p) + 1 = 0 ∧ (DS (q + 1 + 1) : Shell p) + -factS (q + 1) = 0 := by
  have hw := wilson hq hp hodd
  have hd : (DS (q + 1 + 1) : Shell p) = -1 := derangement_self (q := q + 1) hq hodd
  refine ⟨?_, ?_⟩
  · rw [hw, Shell.neg_add]
  · rw [hw, hd, Shell.neg_neg, Shell.neg_add]

/-- 24:E6 (i): on a prime shell `p = 4κ + 1` the half-period factorial is a quarter-turn, `ι² = -1`. -/
theorem half_factorial_sq {κ q : Nat} (hq : q + 2 = p) (hκ : κ + κ + (κ + κ) = q + 1)
    (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) :
    (factS (κ + κ) : Shell p) * factS (κ + κ) = -1 := by
  have h := wilson_reflection hq hp hodd (κ + κ) (κ + κ) hκ
  have hs : (-1 : Shell p) ^ (κ + κ) = 1 := by
    rw [Shell.pow_add, ← Shell.mul_pow, neg_one_sq, Shell.one_pow]
  rw [Shell.pow_succ, hs, Shell.one_mul] at h
  exact h

/-- 24:E6 (ii), first half: `K p = K h + ι D h` at the half-period `h = 2κ`. -/
theorem half_period_cut {κ q : Nat} (hq : q + 2 = p) (hκ : κ + κ + (κ + κ) = q + 1) (hodd : p % 2 = 1) :
    (Shell.ofNat (K p) : Shell p) = KS (κ + κ) + factS (κ + κ) * DS (κ + κ) := by
  have h := cut_law (q := q + 1) hq hodd (n := κ + κ) (m := κ + κ) (by rw [hκ]; exact hq)
  have hs : (-1 : Shell p) ^ (κ + κ) = 1 := by
    rw [Shell.pow_add, ← Shell.mul_pow, neg_one_sq, Shell.one_pow]
  rw [hs, Shell.one_mul] at h
  exact h

/-- 24:E6 (ii), second half: with `ι² = -1`, `(A + ι D)(A - ι D) = A² + D²`. -/
theorem norm_form (A D i : Shell p) (hi : i * i = -1) :
    (A + i * D) * (A + -(i * D)) = A * A + D * D := by
  have hx : i * D * (i * D) = -(D * D) := by
    rw [Shell.mul_assoc i D (i * D), Shell.mul_left_comm D i D, ← Shell.mul_assoc i i (D * D), hi,
      ← Shell.neg_mul 1 (D * D), Shell.one_mul]
  rw [Shell.right_distrib, Shell.left_distrib A, Shell.left_distrib (i * D), ← Shell.mul_neg A (i * D),
    ← Shell.mul_neg (i * D) (i * D), hx, Shell.neg_neg, Shell.mul_comm (i * D) A, Shell.add_assoc,
    ← Shell.add_assoc (-(A * (i * D))), Shell.neg_add, Shell.zero_add]

/-- 24:C7: with a first failure `ℓ`, the coherent cardinalities are exactly the odd primes below `ℓ`. -/
theorem coherent_iff_below {ℓ : Nat} (hℓ : FRC.Nat.isPrime ℓ) (h3 : 3 ≤ ℓ) (hK : K ℓ % ℓ = 0)
    (hmin : ∀ q, FRC.Nat.isPrime q → 3 ≤ q → K q % q = 0 → ℓ ≤ q) (N : Nat) :
    Coherent N ↔ (3 ≤ N ∧ FRC.Nat.isPrime N ∧ N < ℓ) := by
  constructor
  · intro h
    refine ⟨h.1, h.2.1, ?_⟩
    cases Nat.lt_or_ge N ℓ with
    | inl hlt => exact hlt
    | inr hge => exact absurd hK (h.2.2 ℓ hℓ h3 hge)
  · intro h
    refine ⟨h.1, h.2.1, fun q hq hq3 hle hz => ?_⟩
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans (hmin q hq hq3 hz) hle) h.2.2) (Nat.lt_irrefl _)

end Kurepa

end FRC
