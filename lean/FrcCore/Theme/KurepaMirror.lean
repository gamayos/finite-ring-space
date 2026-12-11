import FrcCore.Theme.KurepaWalk

/-!
# FrcCore.Theme.KurepaMirror — the mirror algebra (24-kurepa)

On an odd prime shell the half factorial `u = h!` has the square `s = (-1)^(h+1)` (24:F2). A residue `U + u V` and
its mirror `U - u V` have the product `U² - s V²` (24:F2). The left factorial vanishes on the shell exactly when
the cardinality divides it. No axioms.
-/

namespace FRC

namespace Kurepa

variable {p : Nat} [Pos p]

/-- 24:F2: `u² = s`, the square of the half factorial on an odd prime shell `p = 2h + 1`. -/
theorem half_factorial_square {h q : Nat} (hq : q + 2 = p) (hh : h + h = q + 1) (hp : FRC.Nat.isPrime p)
    (hodd : p % 2 = 1) : (factS h : Shell p) * factS h = (-1) ^ (h + 1) :=
  wilson_reflection hq hp hodd h h hh

theorem diff_squares (U X : Shell p) : (U + X) * (U + -X) = U * U + -(X * X) := by
  rw [Shell.left_distrib, Shell.right_distrib, Shell.right_distrib, ← Shell.mul_neg U X, ← Shell.mul_neg X X,
    Shell.mul_comm X U, Shell.add_assoc, ← Shell.add_assoc (U * X), Shell.add_neg, Shell.zero_add]

/-- 24:F2: a residue `U + u V` and its mirror `U - u V` have the product `U² - s V²` when `u² = s`. -/
theorem mirror_product (U u V s : Shell p) (hu : u * u = s) :
    (U + u * V) * (U + -(u * V)) = U * U + -(s * (V * V)) := by
  have hX : (u * V) * (u * V) = s * (V * V) := by rw [Shell.mul_mul_mul_comm, hu]
  rw [diff_squares, hX]

/-- A count vanishes on the shell exactly when the cardinality divides it. -/
theorem ofNat_eq_zero_iff (n : Nat) : (Shell.ofNat n : Shell p) = 0 ↔ n % p = 0 :=
  ⟨fun h => Shell.val_injective h, fun h => Shell.ext h⟩

/-- 24:D7, the arithmetic: `(n + 1)! = (n + 1) n!`, so `n!/D n` is `n` times `(n - 1)!/D n`. -/
theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

/-- 24:D5, the sum: on the shell of `N²` states, `N K N = ((N - 1)! + 1) + (D N - (N - 1)!)`. With
`wilson_quotients` each bracket is `N` times a residue, the Wilson quotient `W` and the count `M`. -/
theorem wilson_quotient_sum {N q : Nat} [Pos (N * N)] (hq : q + 1 = N) (hodd : N % 2 = 1) :
    (Shell.ofNat N * Shell.ofNat (K N) : Shell (N * N)) = (factS q + 1) + (DS N + -factS q) := by
  rw [derangement_second_order hq hodd, Shell.add_comm _ (-factS q), Shell.add_add_add_comm, Shell.add_neg,
    Shell.zero_add, ← Shell.add_assoc, Shell.add_neg, Shell.zero_add]

/-- The inverse factorials exist on an odd prime shell: `c j = (-1)^(j+1) (p - 1 - j)!` satisfies `j! c j = 1`.
The hypothesis on `c` in 24:E3 and 24:E7 is therefore met. -/
theorem exists_inv_fact {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) :
    ∃ c : Nat → Shell p, ∀ j, j < p → factS j * c j = 1 :=
  ⟨fun j => (-1 : Shell p) ^ (j + 1) * factS (q + 1 - j), fun j hj => by
    have hj' : j < q + 2 := by rw [hq]; exact hj
    have h := wilson_reflection hq hp hodd j (q + 1 - j) (FRC.Nat.add_sub_of_le (Nat.le_of_lt_succ hj'))
    show factS j * ((-1 : Shell p) ^ (j + 1) * factS (q + 1 - j)) = 1
    rw [Shell.mul_left_comm, h, neg_one_pow_double]⟩

end Kurepa

end FRC
