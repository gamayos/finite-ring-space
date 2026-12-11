import FrcCore.Theme.KurepaExp

/-!
# FrcCore.Theme.KurepaEvent — Kurepa's event as a root of the cut exponential (the countlaw theme)

On an odd prime shell the left factorial `K(p) = 0! + 1! + … + (p−1)!` is the negative of the cut exponential
`E(x) = Σ_{j<p} x^j / j!` at `−1` (48:D1). The statement follows from the law `E(x) = −f(−1/x)` of the Kurepa theme
(`Kurepa.exp_eq_neg_f`, 24:E3) at `x = −1` and from `f(1) = K(p)` (`Kurepa.fS_one`). Kurepa's statement fails at `p`
exactly when `−1` is a root of `E`. The coefficients `c j` enter by their defining relation `j! · c j = 1`. No axioms.
-/

namespace FRC.CountLaw

open FRC.Shell

variable {p : Nat} [Pos p]

/-- 48:D1: `K(p) = −E(−1)` on an odd prime shell, `E` the cut exponential. -/
theorem left_factorial_eq_neg_exp {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1)
    (c : Nat → Shell p) (hc : ∀ j, j < p → Kurepa.factS j * c j = 1) :
    (ofNat (Kurepa.K p) : Shell p) = -Kurepa.expS c (-1) := by
  have h := Kurepa.exp_eq_neg_f hq hp hodd c hc (x := -1) (x' := -1) Kurepa.neg_one_sq
  rw [h, Shell.neg_neg, Shell.neg_neg, Kurepa.fS_one]

/-- 48:D1: `p` divides the left factorial `K(p)` exactly when `−1` is a root of the cut exponential. -/
theorem kurepa_event {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1)
    (c : Nat → Shell p) (hc : ∀ j, j < p → Kurepa.factS j * c j = 1) :
    Kurepa.K p % p = 0 ↔ Kurepa.expS c (-1) = 0 := by
  have h := left_factorial_eq_neg_exp hq hp hodd c hc
  constructor
  · intro hK
    have h0 : (ofNat (Kurepa.K p) : Shell p) = 0 := Shell.ext hK
    rw [h] at h0
    have : - -Kurepa.expS c (-1) = (-0 : Shell p) := congrArg (fun x => -x) h0
    rw [Shell.neg_neg, Shell.neg_zero] at this
    exact this
  · intro hE
    rw [hE, Shell.neg_zero] at h
    exact val_injective h

/-- 48:D1 on the Subject's shell `p = 4κ + 1`: `K(p) = −E(−1)`, and `p` divides the left factorial `K(p)` exactly when
`−1` is a root of the cut exponential `E`. -/
theorem kurepa_event_shell {κ : Nat} (hp : FRC.Nat.isPrime p) (hκ : p = 4 * κ + 1)
    (c : Nat → Shell p) (hc : ∀ j, j < p → Kurepa.factS j * c j = 1) :
    (ofNat (Kurepa.K p) : Shell p) = -Kurepa.expS c (-1) ∧ (Kurepa.K p % p = 0 ↔ Kurepa.expS c (-1) = 0) := by
  have hκ0 : κ ≠ 0 := fun e => absurd hp.1 (by rw [hκ, e]; decide)
  obtain ⟨k, hk⟩ : ∃ k, κ = k + 1 := ⟨κ - 1, (FRC.Nat.sub_add_cancel (Nat.pos_of_ne_zero hκ0)).symm⟩
  have hq : 4 * k + 3 + 2 = p := by rw [hκ, hk, Nat.mul_succ]
  have hodd : p % 2 = 1 := by
    rw [hκ, show 4 * κ = 2 * (2 * κ) from (FRC.Nat.mul_assoc 2 2 κ)]
    exact FRC.Nat.add_mul_mod_self_left 1 (2 * κ) 2 (by decide)
  exact ⟨left_factorial_eq_neg_exp hq hp hodd c hc, kurepa_event hq hp hodd c hc⟩

end FRC.CountLaw
