import FrcCore.Theme.KurepaWalk

/-!
# FrcCore.Theme.KurepaStep — the left factorial by a loop of residues (24-kurepa)

On a cardinality `ℓ` the pair `(n! mod ℓ, K n mod ℓ)` is computed by a loop of `n` steps on residues below `ℓ`
(`stepK`, `stepK_eq`). The residue of the left factorial `K ℓ` modulo `ℓ` is the second entry after `ℓ` steps
(`K_mod_of_step`). The bounded sentence of 24:G5 states this loop (`Theme/KurepaFrame.lean`). No axioms.
-/

namespace FRC

namespace Kurepa

/-- The pair `(n! mod ℓ, K n mod ℓ)`, computed in residues. -/
def stepK (ℓ : Nat) : Nat → Nat × Nat
  | 0 => (1 % ℓ, 0)
  | n + 1 => (((n + 1) * (stepK ℓ n).1) % ℓ, ((stepK ℓ n).2 + (stepK ℓ n).1) % ℓ)

theorem stepK_eq (ℓ : Nat) (hℓ : 0 < ℓ) : ∀ n, stepK ℓ n = (fact n % ℓ, K n % ℓ)
  | 0 => rfl
  | n + 1 => by
    show (((n + 1) * (stepK ℓ n).1) % ℓ, ((stepK ℓ n).2 + (stepK ℓ n).1) % ℓ) =
      (((n + 1) * fact n) % ℓ, (K n + fact n) % ℓ)
    rw [stepK_eq ℓ hℓ n]
    show (((n + 1) * (fact n % ℓ)) % ℓ, (K n % ℓ + fact n % ℓ) % ℓ) =
      (((n + 1) * fact n) % ℓ, (K n + fact n) % ℓ)
    rw [FRC.Nat.mul_mod_mod _ _ _ hℓ, ← FRC.Nat.add_mod _ _ _ hℓ]

theorem K_mod_of_step {ℓ v : Nat} (hℓ : 0 < ℓ) (h : (stepK ℓ ℓ).2 = v) : K ℓ % ℓ = v :=
  (congrArg Prod.snd (stepK_eq ℓ hℓ ℓ)).symm.trans h

end Kurepa

end FRC
