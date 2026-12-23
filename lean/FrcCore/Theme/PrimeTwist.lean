import FrcCore.Theme.Gauss
import FrcCore.Theme.Euler

/-!
# The quadratic Gauss sum on every odd prime modulus

`ζ` is an element of a commutative ring `R` with `ζ^p = 1` and the orthogonality relations modulo the odd prime
`p = 2h + 1` (`Root ζ p`). The Legendre symbol `leg h y` is `0` at `0`, `1` on the nonzero squares and `−1` on the
nonsquares, decided by Euler's criterion `y^h = 1` (`Theme/Euler.lean`). Then:

* `sq_count`: the number of square roots of `y` is `1 + (y/p)`;
* `sum_sq`: `Σ_x f(x²) = Σ_y (1 + (y/p)) f(y)` for every `f`;
* `leg_mul`: `(cy/p) = (c/p)(y/p)`;
* `gauss_twist`: `S(c) = (c/p) S(1)` for `c ≠ 0`, where `S(c) = Σ_y ζ^{c y²}`;
* `gauss_conj_prime`: `S(α) S(−α) = p` for `α ≠ 0`, with no frame;
* `gauss_square`: `S(1)² = (−1/p) p`.

A part of the proof of the frame law of the sign (row 42:C16). No axioms.
-/

set_option linter.unusedSectionVars false

namespace FRC
namespace Cyclo
namespace PrimeTwist

variable {R : Type} [CRing R] {p : Nat} [Pos p]

/-- The Legendre symbol on the prime shell `p = 2h + 1`, with values in `R`. -/
def leg (h : Nat) (y : Shell p) : R := if y = 0 then 0 else if y ^ h = 1 then 1 else -1

theorem leg_zero (h : Nat) : (leg h (0 : Shell p) : R) = 0 := ite_eq_left rfl

theorem leg_one_of {h : Nat} {y : Shell p} (hy : y ≠ 0) (e : y ^ h = 1) : (leg h y : R) = 1 := by
  unfold leg; rw [ite_eq_right hy, ite_eq_left e]

theorem leg_neg_of {h : Nat} {y : Shell p} (hy : y ≠ 0) (e : ¬ y ^ h = 1) : (leg h y : R) = -1 := by
  unfold leg; rw [ite_eq_right hy, ite_eq_right e]

section prime
variable (hp : FRC.Nat.isPrime p) {h : Nat} (hh : p = h + h + 1)
include hp hh

theorem two_lt : 2 < p :=
  match h, hh with
  | 0, hh => by have h2 := hp.1; rw [hh] at h2; exact absurd h2 (by decide)
  | k + 1, hh => by
    rw [hh]
    exact Nat.lt_of_lt_of_le (by decide : 2 < 3)
      (Nat.add_le_add_right (Nat.add_le_add (Nat.succ_le_succ (Nat.zero_le k)) (Nat.succ_le_succ (Nat.zero_le k))) 1)

theorem two_ne : (1 + 1 : Shell p) ≠ 0 := fun e =>
  Shell.Prime.neg_one_ne_one (two_lt hp hh) (Shell.neg_unique (a := (1 : Shell p)) e (Shell.add_neg 1)).symm

theorem ne_neg_self {a : Shell p} (ha : a ≠ 0) : a ≠ -a := fun e => by
  have h1 : a + a = 0 := by
    calc a + a = -a + a := by rw [← e]
      _ = 0 := Shell.neg_add a
  have h2 : (1 + 1) * a = 0 := by rw [Shell.right_distrib, Shell.one_mul]; exact h1
  exact match Shell.Prime.mul_eq_zero hp h2 with
    | Or.inl e2 => two_ne hp hh e2
    | Or.inr e2 => ha e2

theorem pm {x : Shell p} (hx : x ≠ 0) : x ^ h = 1 ∨ x ^ h = -1 :=
  match decEq (x ^ h) 1 with
  | isTrue e => Or.inl e
  | isFalse e => Or.inr (Shell.Prime.nonsquare_pow_half hp hh (fun hs => e ((Shell.Prime.euler_criterion hp hh hx).2 hs)))

theorem leg_sq {y : Shell p} (hy : y ≠ 0) : (leg h y : R) * leg h y = 1 :=
  match decEq (y ^ h) 1 with
  | isTrue e => by rw [leg_one_of hy e, CR.mul_one]
  | isFalse e => by rw [leg_neg_of hy e, CR.neg_mul_neg, CR.mul_one]

/-- The Legendre symbol is multiplicative. -/
theorem leg_mul {c : Shell p} (hc : c ≠ 0) (t : Shell p) : (leg h (c * t) : R) = leg h c * leg h t :=
  match decEq t 0 with
  | isTrue ht => by rw [ht, Shell.mul_zero, leg_zero, CR.mul_zero]
  | isFalse ht =>
    have hct : c * t ≠ 0 := Shell.Prime.mul_ne_zero hp hc ht
    have ne1 : (-1 : Shell p) ≠ 1 := Shell.Prime.neg_one_ne_one (two_lt hp hh)
    match pm hp hh hc, pm hp hh ht with
    | Or.inl e1, Or.inl e2 => by
        rw [leg_one_of hct (by rw [Shell.mul_pow, e1, e2, Shell.mul_one]), leg_one_of hc e1, leg_one_of ht e2, CR.mul_one]
    | Or.inl e1, Or.inr e2 => by
        have hm : (c * t) ^ h = -1 := by rw [Shell.mul_pow, e1, e2, Shell.one_mul]
        rw [leg_neg_of hct (fun e => ne1 (hm.symm.trans e)), leg_one_of hc e1,
          leg_neg_of ht (fun e => ne1 (e2.symm.trans e)), CR.one_mul]
    | Or.inr e1, Or.inl e2 => by
        have hm : (c * t) ^ h = -1 := by rw [Shell.mul_pow, e1, e2, Shell.mul_one]
        rw [leg_neg_of hct (fun e => ne1 (hm.symm.trans e)), leg_neg_of hc (fun e => ne1 (e1.symm.trans e)),
          leg_one_of ht e2, CR.mul_one]
    | Or.inr e1, Or.inr e2 => by
        have hm : (c * t) ^ h = 1 := by rw [Shell.mul_pow, e1, e2, Shell.neg_mul_neg, Shell.one_mul]
        rw [leg_one_of hct hm, leg_neg_of hc (fun e => ne1 (e1.symm.trans e)),
          leg_neg_of ht (fun e => ne1 (e2.symm.trans e)), CR.neg_mul_neg, CR.mul_one]

/-- The number of square roots of `y` is `1 + (y/p)`. -/
theorem sq_count (y : Shell p) : ssum (fun x : Shell p => (ind y (x * x) : R)) = 1 + leg h y :=
  match decEq y 0 with
  | isTrue hy => by
      have e : ∀ x : Shell p, (ind y (x * x) : R) = ind x 0 := fun x => by
        unfold ind
        exact match decEq x 0 with
          | isTrue hx => by rw [ite_eq_left (show y = x * x by rw [hy, hx, Shell.mul_zero]), ite_eq_left hx]
          | isFalse hx => by
              rw [ite_eq_right (show ¬ y = x * x from fun e => Shell.Prime.mul_ne_zero hp hx hx (e.symm.trans hy)),
                ite_eq_right hx]
      rw [ssum_congr e, ssum_ind, hy, leg_zero, CR.add_zero]
  | isFalse hy => match decEq (y ^ h) 1 with
    | isTrue e1 => match (Shell.Prime.euler_criterion hp hh hy).1 e1 with
      | ⟨a, ha⟩ => by
          have ha0 : a ≠ 0 := fun e => hy (by rw [← ha, e, Shell.mul_zero])
          have e : ∀ x : Shell p, (ind y (x * x) : R) = ind x a + ind x (-a) := fun x => by
            unfold ind
            exact match decEq x a with
              | isTrue hx => by
                  rw [ite_eq_left (show y = x * x by rw [← ha, hx]), ite_eq_left hx,
                    ite_eq_right (show ¬ x = -a from fun e => ne_neg_self hp hh ha0 (hx.symm.trans e)), CR.add_zero]
              | isFalse hx => match decEq x (-a) with
                | isTrue hx' => by
                    rw [ite_eq_left (show y = x * x by rw [← ha, hx', Shell.neg_mul_neg]), ite_eq_right hx,
                      ite_eq_left hx', CR.zero_add]
                | isFalse hx' => by
                    rw [ite_eq_right (show ¬ y = x * x from fun e =>
                        match Shell.Prime.sq_eq_sq hp (e.symm.trans ha.symm) with
                        | Or.inl e2 => hx e2
                        | Or.inr e2 => hx' e2),
                      ite_eq_right hx, ite_eq_right hx', CR.zero_add]
          rw [ssum_congr e, ssum_add, ssum_ind, ssum_ind, leg_one_of hy e1]
    | isFalse e1 => by
        have e : ∀ x : Shell p, (ind y (x * x) : R) = 0 := fun x => by
          unfold ind
          exact ite_eq_right (fun e => e1 (by
            rw [e]; exact Shell.Prime.square_pow_half hp hh (fun hx => hy (by rw [e, hx, Shell.mul_zero]))))
        rw [ssum_eq_zero e, leg_neg_of hy e1, CR.add_neg]

/-- `Σ_x f(x²) = Σ_y (1 + (y/p)) f(y)`. -/
theorem sum_sq (f : Shell p → R) : ssum (fun x => f (x * x)) = ssum (fun y => (1 + leg h y) * f y) := by
  rw [ssum_congr (fun x => (ssum_single (x * x) f).symm), ssum_swap]
  exact ssum_congr (fun y => (ssum_mul_right (fun x => (ind y (x * x) : R)) (f y)).trans (by rw [sq_count hp hh y]))

theorem exists_inv {c : Shell p} (hc : c ≠ 0) : ∃ c', c * c' = 1 := by
  have h1 : 1 ≤ p - 1 := FRC.Nat.le_sub_of_add_le hp.1
  have e : p - 1 - 1 + 1 = p - 1 := FRC.Nat.sub_add_cancel h1
  refine ⟨c ^ (p - 1 - 1), ?_⟩
  rw [Shell.mul_comm, ← Shell.pow_succ, e]; exact Shell.Prime.fermat hp hc

/-- The character sum `T(c) = Σ_y (y/p) ζ^{c y}`. -/
def tsum (h : Nat) (z : R) (c : Shell p) : R := ssum (fun y : Shell p => leg h y * psi z (c * y))

theorem gauss_eq_tsum {z : R} (H : Root z p) {c : Shell p} (hc : c ≠ 0) : gsum z c = tsum h z c := by
  unfold gsum tsum
  refine (sum_sq hp hh (fun t => psi z (c * t))).trans ?_
  rw [ssum_congr (fun y => CR.right_distrib 1 (leg h y) (psi z (c * y))), ssum_add,
    ssum_congr (fun y => CR.one_mul (psi z (c * y))), H.orth c hc, CR.zero_add]

theorem tsum_one {z : R} {c : Shell p} (hc : c ≠ 0) : tsum h z (1 : Shell p) = leg h c * tsum h z c := by
  match exists_inv hp hh hc with
  | ⟨c', hc'⟩ =>
    unfold tsum
    rw [← ssum_bij (fun t => c * t) (fun y => c' * y)
      (fun t => by rw [← Shell.mul_assoc, Shell.mul_comm c' c, hc', Shell.one_mul])
      (fun y => by rw [← Shell.mul_assoc, hc', Shell.one_mul])
      (fun y => leg h y * psi z (1 * y)), ← ssum_mul_left]
    refine ssum_congr (fun t => ?_)
    show leg h (c * t) * psi z (1 * (c * t)) = leg h c * (leg h t * psi z (c * t))
    rw [leg_mul hp hh hc, Shell.one_mul, CR.mul_assoc]

/-- The Legendre twist: `S(c) = (c/p) S(1)` for `c ≠ 0`. -/
theorem gauss_twist {z : R} (H : Root z p) {c : Shell p} (hc : c ≠ 0) : gsum z c = leg h c * gsum z (1 : Shell p) := by
  rw [gauss_eq_tsum hp hh H hc, gauss_eq_tsum hp hh H (Shell.Prime.one_ne_zero hp), tsum_one hp hh hc,
    ← CR.mul_assoc, leg_sq hp hh hc, CR.one_mul]

/-- `S(α) S(−α) = p` for `α ≠ 0`, on every odd prime modulus. -/
theorem gauss_conj_prime {z : R} (H : Root z p) {α : Shell p} (hα : α ≠ 0) :
    gsum z α * gsum z (-α) = rnat p := by
  unfold gsum
  rw [ssum_mul_ssum]
  have e1 : ∀ x : Shell p, ssum (fun y : Shell p => psi z (α * (x * x)) * psi z (-α * (y * y)))
      = ssum (fun t : Shell p => psi z (-α * (t * t)) * psi z (-((1 + 1) * α * t) * x)) := by
    intro x
    rw [← ssum_bij (fun t => x + t) (fun y => -x + y)
      (fun t => by rw [← Shell.add_assoc, Shell.neg_add, Shell.zero_add])
      (fun y => by rw [← Shell.add_assoc, Shell.add_neg, Shell.zero_add])
      (fun y => psi z (α * (x * x)) * psi z (-α * (y * y)))]
    refine ssum_congr (fun t => ?_)
    show psi z (α * (x * x)) * psi z (-α * ((x + t) * (x + t))) = psi z (-α * (t * t)) * psi z (-((1 + 1) * α * t) * x)
    rw [← psi_add H.pow_p, ← psi_add H.pow_p, conj_id]
  rw [ssum_congr e1, ssum_swap]
  have e2 : ∀ t : Shell p, ssum (fun x : Shell p => psi z (-α * (t * t)) * psi z (-((1 + 1) * α * t) * x))
      = ind t 0 * rnat p := by
    intro t
    rw [ssum_mul_left, orth_sum H]
    unfold ind
    exact match decEq t 0 with
      | isTrue ht => by
          have e3 : -((1 + 1) * α * (0 : Shell p)) = 0 := by rw [Shell.mul_zero, Shell.neg_zero]
          have e4 : -α * ((0 : Shell p) * 0) = 0 := by rw [Shell.mul_zero, Shell.mul_zero]
          rw [ite_eq_left ht, ht, e3, e4, ite_eq_left rfl, psi_zero, CR.one_mul]
      | isFalse ht => by
          rw [ite_eq_right ht, CR.zero_mul, ite_eq_right, CR.mul_zero]
          intro h0
          have h1 : (1 + 1) * α * t = 0 := by
            have := congrArg (fun s => -s) h0
            rw [Shell.neg_neg, Shell.neg_zero] at this; exact this
          rw [Shell.mul_assoc] at h1
          exact match Shell.Prime.mul_eq_zero hp h1 with
            | Or.inl h2 => two_ne hp hh h2
            | Or.inr h2 => match Shell.Prime.mul_eq_zero hp h2 with
              | Or.inl h3 => hα h3
              | Or.inr h3 => ht h3
  rw [ssum_congr e2, ssum_single (0 : Shell p) (fun _ => rnat p)]

/-- The square of the Gauss sum: `S(1)² = (−1/p) p` on every odd prime modulus. -/
theorem gauss_square {z : R} (H : Root z p) : gsum z (1 : Shell p) * gsum z (1 : Shell p) = leg h (-1 : Shell p) * rnat p := by
  have hm1 : (-1 : Shell p) ≠ 0 := Shell.Prime.neg_one_ne_zero hp
  have hc := gauss_conj_prime hp hh H (Shell.Prime.one_ne_zero hp)
  rw [gauss_twist hp hh H hm1] at hc
  calc gsum z (1 : Shell p) * gsum z (1 : Shell p)
      = (leg h (-1 : Shell p) * leg h (-1 : Shell p)) * (gsum z (1 : Shell p) * gsum z (1 : Shell p)) := by
        rw [leg_sq hp hh hm1, CR.one_mul]
    _ = leg h (-1 : Shell p) * (gsum z (1 : Shell p) * (leg h (-1 : Shell p) * gsum z (1 : Shell p))) := by
        rw [CR.mul_assoc, CR.mul_left_comm (leg h (-1 : Shell p)) (gsum z (1 : Shell p)) (gsum z (1 : Shell p))]
    _ = leg h (-1 : Shell p) * rnat p := by rw [hc]

end prime

end PrimeTwist
end Cyclo
end FRC
