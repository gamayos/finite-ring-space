import FrcCore.Theme.Pairing

/-!
# FrcCore.Theme.ZeroValues — the zero of a mode from its values (20-rh, row G21, Corollary 7.10; patch r7)

The reflected pairing `R(k, m) = Σ_{x ≠ 0, 1} x^k (1 − x)^m` at `m = p − 2` is the count: `R(k, p − 2) = k` for every
nonconstant count `k`. The binomial coefficients of `p − 1` and `p − 2` on the shell are `C(p − 1, j) = (−1)^j` and
`C(p − 2, j) = (−1)^j (j + 1)`, from Pascal's rule and the absorption rule. No axioms.
-/

namespace FRC.Horizon

open FRC.Shell FRC.Shell.Frame

variable {p : Nat} [Pos p] {κ : Nat} {g : Shell p}

section zerovalues20261218

theorem p_sub_one_succ (F : Frame p κ g) : p - 1 + 1 = p := by
  rw [F.cap]; exact congrArg (· + 1) (FRC.Nat.add_sub_cancel (4 * κ) 1)

/-- `C(p, j + 1) = 0` on the shell for `j + 1 < p`, by the absorption rule. -/
theorem choose_p_succ_zero (F : Frame p κ g) {j : Nat} (hj : j + 1 < p) :
    (ofNat (Nat.choose p (j + 1)) : Shell p) = 0 := by
  have habs := Nat.succ_mul_choose (p - 1) j
  rw [p_sub_one_succ F] at habs
  have h : (ofNat (j + 1) : Shell p) * ofNat (Nat.choose p (j + 1)) = ofNat (j + 1) * 0 := by
    rw [ofNat_mul, habs, ← ofNat_mul, ofNat_self, zero_mul, mul_zero]
  exact F.mul_left_cancel (label_ne_zero (Nat.zero_lt_succ j) hj) h

/-- `C(p − 1, j) = (−1)^j` on the shell for `j < p`. -/
theorem choose_p_sub_one (F : Frame p κ g) : ∀ j : Nat, j < p →
    (ofNat (Nat.choose (p - 1) j) : Shell p) = (-1) ^ j
  | 0, _ => by rw [Nat.choose_zero_right]; rfl
  | j + 1, hj => by
    have ih := choose_p_sub_one F j (Nat.lt_of_succ_lt hj)
    have hpas : Nat.choose p (j + 1) = Nat.choose (p - 1) j + Nat.choose (p - 1) (j + 1) := by
      have := Nat.choose_succ_succ (p - 1) j
      rw [p_sub_one_succ F] at this; exact this
    have h0 := choose_p_succ_zero F hj
    rw [hpas, ← ofNat_add, ih] at h0
    -- (−1)^j + C = 0 gives C = −(−1)^j = (−1)^j · (−1)
    rw [pow_succ, ← mul_neg, mul_one]
    exact (neg_eq_of_add_eq_zero h0).symm


theorem p_sub_two_succ (F : Frame p κ g) : p - 2 + 1 = p - 1 := by
  rw [F.cap]
  have h : 4 * κ + 1 - 2 + 1 = 4 * κ := by
    have h1 : 1 ≤ 4 * κ := Nat.le_trans F.cap_pos (Nat.le_mul_of_pos_left κ (by decide))
    have e : 4 * κ + 1 - 2 = 4 * κ - 1 := rfl
    rw [e, Nat.sub_add_cancel h1]
  rw [h]; exact (FRC.Nat.add_sub_cancel (4 * κ) 1).symm

/-- `C(p − 2, j) = (−1)^j (j + 1)` on the shell for `j + 1 < p`. -/
theorem choose_p_sub_two (F : Frame p κ g) : ∀ j : Nat, j + 1 < p →
    (ofNat (Nat.choose (p - 2) j) : Shell p) = (-1) ^ j * ofNat (j + 1)
  | 0, _ => by rw [Nat.choose_zero_right, pow_zero, one_mul]
  | j + 1, hj => by
    have ih := choose_p_sub_two F j (Nat.lt_of_succ_lt hj)
    have hpas : Nat.choose (p - 1) (j + 1) = Nat.choose (p - 2) j + Nat.choose (p - 2) (j + 1) := by
      have := Nat.choose_succ_succ (p - 2) j
      rw [p_sub_two_succ F] at this; exact this
    have h1 := choose_p_sub_one F (j + 1) (Nat.lt_of_succ_lt hj)
    rw [hpas, ← ofNat_add, ih] at h1
    -- (−1)^j (j+1) + C = (−1)^(j+1), so C = (−1)^(j+1) − (−1)^j (j+1) = (−1)^(j+1) (j + 2)
    have hc : (ofNat (Nat.choose (p - 2) (j + 1)) : Shell p) = (-1) ^ (j + 1) + -((-1) ^ j * ofNat (j + 1)) := by
      rw [← h1, add_comm ((-1) ^ j * ofNat (j + 1)), add_assoc, add_neg, add_zero]
    have h1' : (ofNat 1 : Shell p) = 1 := rfl
    rw [hc, pow_succ, ← mul_neg, mul_one, neg_mul, ← ofNat_add (j + 1) 1, left_distrib, h1', mul_one, add_comm]

theorem neg_one_pow_mul_self : ∀ k : Nat, (-1 : Shell p) ^ k * (-1) ^ k = 1
  | 0 => by rw [pow_zero, one_mul]
  | k + 1 => by
    rw [pow_succ, ← mul_neg, mul_one, neg_mul_neg]
    exact neg_one_pow_mul_self k

/-- 20:G21 — the reflected pairing at `m = p − 2` is the count: `R(k, p − 2) = k` for a nonconstant mode of count `k`,
so the zero `k + 1` is `1 + Σ_{x ≠ 0, 1} x^k / (1 − x)`. -/
theorem zero_from_values (F : Frame p κ g) {k : Nat} (hk : 0 < k) (hk1 : k < p - 1) :
    reflected p k (p - 2) = ofNat k := by
  have hp2 : p - 2 + 1 = p - 1 := p_sub_two_succ F
  have hm : 0 < p - 2 := by
    have h3 := F.two_lt_p
    exact Nat.sub_pos_lt h3
  have hm1 : p - 2 < p - 1 := by rw [← hp2]; exact Nat.lt_succ_self _
  have hkd : k + (p - 1 - k) = p - 1 := Nat.add_sub_of_le (Nat.le_of_lt hk1)
  have hj : p - 1 - k + 1 < p := by
    have h1 : p - 1 - k < p - 1 := Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hk1) hk
    rw [← p_sub_one_succ F]; exact Nat.succ_lt_succ h1
  rw [reflected_value F hk hk1 hm hm1, choose_p_sub_two F (p - 1 - k) hj, neg_one_pow_conj F hkd,
    ← mul_assoc, neg_one_pow_mul_self, one_mul]
  have hsum : (ofNat k : Shell p) + ofNat (p - 1 - k + 1) = 0 := by
    rw [ofNat_add, ← Nat.add_assoc, hkd, p_sub_one_succ F, ofNat_self]
  exact (neg_eq_of_add_eq_zero (by rw [add_comm]; exact hsum))

/-- 20:G21 — the values of a mode and of its conjugate add to `−1`: `R(k, p − 2) + R(p − 1 − k, p − 2) = −1`. -/
theorem zero_from_values_conjugate (F : Frame p κ g) {k : Nat} (hk : 0 < k) (hk1 : k < p - 1) :
    reflected p k (p - 2) + reflected p (p - 1 - k) (p - 2) + 1 = 0 := by
  have hkd : k + (p - 1 - k) = p - 1 := Nat.add_sub_of_le (Nat.le_of_lt hk1)
  have hc0 : 0 < p - 1 - k := Nat.sub_pos_lt hk1
  have hc1 : p - 1 - k < p - 1 := Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hk1) hk
  rw [zero_from_values F hk hk1, zero_from_values F hc0 hc1, ofNat_add, hkd]
  have h1 : (ofNat 1 : Shell p) = 1 := rfl
  rw [← h1, ofNat_add, p_sub_one_succ F, ofNat_self]

theorem sum_mul_right (f : Nat → Shell p) (c : Shell p) : ∀ n : Nat,
    sumRange (fun l => f l * c) n = sumRange f n * c
  | 0 => by rw [sumRange_zero, sumRange_zero, zero_mul]
  | n + 1 => by rw [sumRange_succ, sumRange_succ, sum_mul_right f c n, right_distrib]

/-- 20:G21 — the sum `Σ_{a ≠ 0} (1 − a)^(p − 2) D_a` of the dilations multiplies every nonconstant mode by its count: at every
residue `x` it takes the mode of count `k` to `k·x^k`. The term at `a = 1` is `0`, so the sum runs over `a ≠ 0, 1`. -/
theorem dilation_sum_mode (F : Frame p κ g) {k : Nat} (hk : 0 < k) (hk1 : k < p - 1) (x : Shell p) :
    sumRange (fun l => (1 + -(ofNat (l + 1) : Shell p)) ^ (p - 2) * (ofNat (l + 1) * x) ^ k) (p - 1) =
      ofNat k * x ^ k := by
  have hm : 0 < p - 2 := Nat.sub_pos_lt F.two_lt_p
  have hp : 0 < p - 1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hk1
  have e : ∀ l, (1 + -(ofNat (l + 1) : Shell p)) ^ (p - 2) * (ofNat (l + 1) * x) ^ k =
      (ofNat (l + 1) : Shell p) ^ k * (1 + -(ofNat (l + 1))) ^ (p - 2) * x ^ k := fun l => by
    rw [mul_pow, ← mul_assoc, mul_comm ((1 + -(ofNat (l + 1) : Shell p)) ^ (p - 2))]
  rw [sum_congr (p - 1) (fun l _ => e l), sum_mul_right, ← zero_from_values F hk hk1,
    reflected_eq_sum_pairing hm hp]
  rfl

end zerovalues20261218

end FRC.Horizon
