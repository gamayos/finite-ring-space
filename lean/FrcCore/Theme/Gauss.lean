import FrcCore.Theme.CycloSum
import FrcCore.FrameCore
import FrcCore.Ring

/-!
# FrcCore.Theme.Gauss — the character `ψ(t) = ζ^t`, orthogonality and the quadratic Gauss sums (the fractal theme)

The second file of the fractal theme (42-fractal, 22 December 2026). `ζ` is an element of a commutative ring with
`ζ^p = 1` and the orthogonality relations `Σ_x ζ^{a x} = 0` for `a ≠ 0` (`Root`): a primitive `p`-th root of unity of
`ℚ(ζ_p)`, or of a prime field `𝔽_q` with `q ≡ 1 (mod p)`. On it the character `ψ(t) = ζ^t` of the shell is additive,
`Σ_x ψ(a x)` is `p` at `a = 0` and `0` otherwise, and the quadratic sums `S(α) = Σ_y ψ(α y²)` obey three laws:
completing the square, `Σ_y ψ(α y² + 2αh y) = ψ(−αh²) S(α)` (`gauss_shift`); the substitution by a unit,
`S(α u²) = S(α)` (`gauss_unit`); and `S(α) S(−α) = p` for `α ≠ 0` (`gauss_conj`). With the quarter-turn `i` of a frame
the Gauss sum `G = S(1)` has `G² = p` (`gauss_sq`, row 42:C1). No axioms.
-/

namespace FRC
namespace Cyclo

variable {R : Type} [CRing R] {p : Nat} [Pos p]

/-- The character of the shell: `ψ(t) = ζ^t`. -/
def psi (z : R) (t : Shell p) : R := rpow z t.val

/-- `ζ` is a root of unity of order `p` with the orthogonality relations. -/
structure Root (z : R) (p : Nat) [Pos p] : Prop where
  pow_p : rpow z p = 1
  orth : ∀ a : Shell p, a ≠ 0 → ssum (fun x : Shell p => psi z (a * x)) = 0

/-! ## Ring identities on the shell (generated; `RE.sound`, decided by the kernel) -/

theorem shift_id (a h y : Shell p) :
    ((a * (y * y)) + ((((1 + 1) * a) * h) * y)) = ((a * ((y + h) * (y + h))) + -(a * (h * h))) :=
  Shell.Frame.RE.sound (Shell.Frame.look [a, h, y])
    (.add (.mul (.var 0) (.mul (.var 2) (.var 2))) (.mul (.mul (.mul (.add .one .one) (.var 0)) (.var 1)) (.var 2)))
    (.add (.mul (.var 0) (.mul (.add (.var 2) (.var 1)) (.add (.var 2) (.var 1)))) (.neg (.mul (.var 0) (.mul (.var 1) (.var 1))))) (by decide +kernel)

theorem unit_id (a u y : Shell p) :
    ((a * (u * u)) * (y * y)) = (a * ((u * y) * (u * y))) :=
  Shell.Frame.RE.sound (Shell.Frame.look [a, u, y])
    (.mul (.mul (.var 0) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2)))
    (.mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 2)))) (by decide +kernel)

theorem conj_id (a x t : Shell p) :
    ((a * (x * x)) + (-a * ((x + t) * (x + t)))) = ((-a * (t * t)) + (-(((1 + 1) * a) * t) * x)) :=
  Shell.Frame.RE.sound (Shell.Frame.look [a, x, t])
    (.add (.mul (.var 0) (.mul (.var 1) (.var 1))) (.mul (.neg (.var 0)) (.mul (.add (.var 1) (.var 2)) (.add (.var 1) (.var 2)))))
    (.add (.mul (.neg (.var 0)) (.mul (.var 2) (.var 2))) (.mul (.neg (.mul (.mul (.add .one .one) (.var 0)) (.var 2))) (.var 1))) (by decide +kernel)


/-! ## The character -/

section
variable {z : R}

theorem rpow_mod (hz : rpow z p = 1) (n : Nat) : rpow z n = rpow z (n % p) := by
  match FRC.Nat.mod_spec p Shell.hp n with
  | ⟨q, hq⟩ =>
    conv => lhs; rw [hq]
    rw [rpow_add, rpow_mul, hz, one_rpow, CR.one_mul]

theorem psi_add (hz : rpow z p = 1) (s t : Shell p) : psi z (s + t) = psi z s * psi z t := by
  unfold psi
  rw [Shell.val_add, ← rpow_mod hz, rpow_add]

theorem psi_zero : psi z (0 : Shell p) = 1 := rfl

theorem psi_neg (hz : rpow z p = 1) (t : Shell p) : psi z (-t) * psi z t = 1 := by
  rw [← psi_add hz, Shell.neg_add]; rfl


/-- Orthogonality: `Σ_x ψ(a x)` is `p` at `a = 0` and `0` otherwise. -/
theorem orth_zero : ssum (fun x : Shell p => psi z ((0 : Shell p) * x)) = rnat p := by
  rw [ssum_congr (fun (x : Shell p) => show psi z ((0 : Shell p) * x) = 1 by rw [Shell.zero_mul]; rfl), ssum_const,
    CR.mul_one]

/-- The product of two sums is the double sum. -/
theorem ssum_mul_ssum (f h : Shell p → R) :
    ssum f * ssum h = ssum (fun x => ssum (fun y => f x * h y)) := by
  rw [← ssum_mul_right]
  exact ssum_congr (fun x => (ssum_mul_left (f x) h).symm)

/-! ## The quadratic sums -/

/-- `S(α) = Σ_y ψ(α y²)`. -/
def gsum (z : R) (α : Shell p) : R := ssum (fun y : Shell p => psi z (α * (y * y)))

/-- Completing the square: `Σ_y ψ(α y² + 2αh y) = ψ(−αh²) S(α)`. -/
theorem gauss_shift (hz : rpow z p = 1) (α h : Shell p) :
    ssum (fun y : Shell p => psi z (α * (y * y) + (1 + 1) * α * h * y)) = psi z (-(α * (h * h))) * gsum z α := by
  rw [ssum_congr (fun y => by rw [shift_id, psi_add hz, CR.mul_comm]), ssum_mul_left]
  congr 1
  exact ssum_bij (fun y => y + h) (fun y => y + -h)
    (fun y => by rw [Shell.add_assoc, Shell.add_neg, Shell.add_zero])
    (fun y => by rw [Shell.add_assoc, Shell.neg_add, Shell.add_zero])
    (fun y => psi z (α * (y * y)))

/-- The substitution by a unit: `S(α u²) = S(α)`. -/
theorem gauss_unit {u u' : Shell p} (huu : u * u' = 1) (α : Shell p) : gsum z (α * (u * u)) = gsum z α := by
  unfold gsum
  rw [ssum_congr (fun y => by rw [unit_id])]
  exact ssum_bij (fun y => u * y) (fun y => u' * y)
    (fun y => by rw [← Shell.mul_assoc, Shell.mul_comm u' u, huu, Shell.one_mul])
    (fun y => by rw [← Shell.mul_assoc, huu, Shell.one_mul])
    (fun y => psi z (α * (y * y)))

end

/-! ## `S(α) S(−α) = p` and `G² = p` -/

section frame
variable {κ : Nat} {g : Shell p} {z : R}

theorem orth_sum (H : Root z p) (a : Shell p) :
    ssum (fun x : Shell p => psi z (a * x)) = if a = 0 then rnat p else 0 :=
  match decEq a 0 with
  | isTrue h => by rw [ite_eq_left h, h]; exact orth_zero
  | isFalse h => by rw [ite_eq_right h]; exact H.orth a h

/-- `S(α) S(−α) = p` for `α ≠ 0`. -/
theorem gauss_conj (F : Shell.Frame p κ g) (H : Root z p) {α : Shell p} (hα : α ≠ 0) :
    gsum z α * gsum z (-α) = rnat p := by
  unfold gsum
  rw [ssum_mul_ssum]
  -- reindex the inner sum by y = x + t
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
          exact match F.mul_eq_zero h1 with
            | Or.inl h2 => F.two_ne_zero (by rw [Shell.Frame.two_eq_one_add_one]; exact h2)
            | Or.inr h2 => match F.mul_eq_zero h2 with
              | Or.inl h3 => hα h3
              | Or.inr h3 => ht h3
  rw [ssum_congr e2, ssum_single (0 : Shell p) (fun _ => rnat p)]

/-- `G² = p`, with `G = S(1)`: the quarter-turn `i` carries `S(−1)` to `S(1)` (row 42:C1). -/
theorem gauss_sq (F : Shell.Frame p κ g) (H : Root z p) : gsum z (1 : Shell p) * gsum z (1 : Shell p) = rnat p := by
  have hi : Shell.Frame.quarterTurn g κ * Shell.Frame.quarterTurn g κ = -1 := F.quarter_turn_sq
  have hu : Shell.Frame.quarterTurn g κ * -(Shell.Frame.quarterTurn g κ) = 1 := by
    rw [← Shell.mul_neg, hi, Shell.neg_neg]
  have e : gsum z (-1 : Shell p) = gsum z (1 : Shell p) := by
    rw [← hi, ← gauss_unit hu (1 : Shell p), Shell.one_mul]
  calc gsum z (1 : Shell p) * gsum z (1 : Shell p) = gsum z (1 : Shell p) * gsum z (-1 : Shell p) := by rw [e]
    _ = rnat p := gauss_conj F H F.one_ne_zero

end frame

end Cyclo
end FRC
