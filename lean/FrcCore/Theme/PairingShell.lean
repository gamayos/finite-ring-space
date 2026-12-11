import FrcCore.Theme.ChargeCycle
import FrcCore.Theme.PairingOrders

/-!
  48-monster: the two orders of ledger row 48:F3 on a prime shell.  The value ring is the
  quadratic extension of the shell, and row F1 (`FRC.ChargeCycle.charge_cycle`) turns "the pairing
  commutes with the conjugation" into "the conjugate value is the inverse value".  The curve and its
  pairing enter as hypotheses: the properties that rows A8 and A9 import.
-/
namespace FRC.PairingOrders

open FRC.Shell FRC.Extension FRC.Dirac.Operator

variable {p : Nat} [Pos p] {ν : Shell p} {E : Type}

theorem npow_ext (z : Ext p ν) : ∀ n : Nat, npow (fun a b : Ext p ν => a * b) 1 z n = z ^ n
  | 0 => rfl
  | n + 1 => by
    show npow (fun a b : Ext p ν => a * b) 1 z n * z = z ^ n * z
    rw [npow_ext z n]

/-- Row F1 gives the hypothesis `equiv`: on a prime shell `4κ + 1`, a pairing of exponent `p + 1`
that commutes with the conjugation has `e (σR) (σS) · e R S = 1`. -/
theorem equiv_shell {κ : Nat} (hp : FRC.Nat.isPrime p) (hκ : p = 4 * κ + 1)
    (hν : ¬ ∃ y : Shell p, y * y = ν) (G : Group E) (e : E → E → Ext p ν)
    (heL0 : ∀ S, e G.zero S = 1) (heLA : ∀ R T S, e (G.add R T) S = e R S * e T S)
    (σ : E → E) (hexp : ∀ R, G.nsmul (p + 1) R = G.zero)
    (hconj : ∀ R S, e (σ R) (σ S) = Ext.conj (e R S)) (R S : E) :
    e (σ R) (σ S) * e R S = 1 :=
  equiv_of_conj (fun a b : Ext p ν => a * b) 1 G e heL0 heLA σ (p + 1) Ext.conj
    (fun z => by
      show Ext.conj z * z = npow (fun a b : Ext p ν => a * b) 1 z (p + 1)
      rw [npow_ext, (FRC.ChargeCycle.charge_cycle hp hκ hν z).1, Ext.mul_comm, Ext.mul_conj])
    hexp hconj R S

omit [Pos p] in
theorem succ_shell {κ : Nat} (hκ : p = 4 * κ + 1) : p + 1 = 2 * (2 * κ + 1) := by
  rw [hκ]
  show 4 * κ + 2 = 2 * (2 * κ) + 2
  rw [← mul_assoc']

/-- 48:F3, the first order.  On a prime shell `p = 4κ + 1`, let a pairing with values in the
extension be bilinear, alternating and nondegenerate on an abelian group of exponent `p + 1`, and
let it commute with the conjugation `σ`, an additive involution.  Let `P` generate the points that
`σ` fixes, and let `σ` invert `Q`, a point of order `p + 1`.  Then `e P Q` has the order
`(p + 1)/2 = 2κ + 1`. -/
theorem pairing_order_shell {κ : Nat} (hp : FRC.Nat.isPrime p) (hκ : p = 4 * κ + 1)
    (hν : ¬ ∃ y : Shell p, y * y = ν)
    (G : Group E) (e : E → E → Ext p ν)
    (he0 : ∀ R, e R G.zero = 1) (heA : ∀ R S T, e R (G.add S T) = e R S * e R T)
    (heL0 : ∀ S, e G.zero S = 1) (heLA : ∀ R T S, e (G.add R T) S = e R S * e T S)
    (halt : ∀ R, e R R = 1)
    (nondeg : ∀ R, (∀ S, e R S = 1) → R = G.zero)
    (hexp : ∀ R, G.nsmul (p + 1) R = G.zero)
    (σ : E → E) (hσ : ∀ R S, σ (G.add R S) = G.add (σ R) (σ S)) (hσσ : ∀ R, σ (σ R) = R)
    (hconj : ∀ R S, e (σ R) (σ S) = Ext.conj (e R S))
    (P Q : E)
    (genP : ∀ R, σ R = R → ∃ j, R = G.nsmul j P)
    (hQ : G.add Q (σ Q) = G.zero)
    (ordQ : ∀ j, G.nsmul j Q = G.zero → ∃ c, j = (p + 1) * c)
    (k : Nat) : e P Q ^ k = 1 ↔ ∃ c, k = (2 * κ + 1) * c := by
  have hn := succ_shell hκ
  have nQ : G.nsmul (2 * (2 * κ + 1)) Q = G.zero := by rw [← hn]; exact hexp Q
  have ordQ' : ∀ j, G.nsmul j Q = G.zero → ∃ c, j = 2 * (2 * κ + 1) * c := by
    intro j hj
    obtain ⟨c, hc⟩ := ordQ j hj
    exact ⟨c, by rw [hc, hn]⟩
  rw [← npow_ext]
  exact pairing_order_weak (fun a b : Ext p ν => a * b) 1 Ext.mul_assoc Ext.mul_one Ext.one_mul G e
    he0 heA heL0 heLA halt σ hσ hσσ (equiv_shell hp hκ hν G e heL0 heLA σ hexp hconj) P Q
    (2 * κ + 1) genP hQ nQ ordQ' nondeg k

/-- 48:F3, the second order.  With the pairing and the conjugation of `pairing_order_shell`, let
`(p + 1)/2 = 3u`, and let `φ` be additive and injective with `R + φR + φφR = O` and `σφ = φφσ`.
Let `P` generate the points that `σ` fixes, with the order `p + 1`, and let `φ` fix the point
`2u P`.  Then `e P (φP)` has the order `(p + 1)/3 = 2u`. -/
theorem distortion_order_shell {κ : Nat} (hp : FRC.Nat.isPrime p) (hκ : p = 4 * κ + 1)
    (hν : ¬ ∃ y : Shell p, y * y = ν) (u : Nat) (hu : 2 * κ + 1 = 3 * u)
    (G : Group E) (e : E → E → Ext p ν)
    (he0 : ∀ R, e R G.zero = 1) (heA : ∀ R S T, e R (G.add S T) = e R S * e R T)
    (heL0 : ∀ S, e G.zero S = 1) (heLA : ∀ R T S, e (G.add R T) S = e R S * e T S)
    (halt : ∀ R, e R R = 1)
    (nondeg : ∀ R, (∀ S, e R S = 1) → R = G.zero)
    (hexp : ∀ R, G.nsmul (p + 1) R = G.zero)
    (σ : E → E) (hσ : ∀ R S, σ (G.add R S) = G.add (σ R) (σ S)) (hσσ : ∀ R, σ (σ R) = R)
    (hconj : ∀ R S, e (σ R) (σ S) = Ext.conj (e R S))
    (φ : E → E) (hφ : ∀ R S, φ (G.add R S) = G.add (φ R) (φ S))
    (hφσ : ∀ R, σ (φ R) = φ (φ (σ R)))
    (φ_inj : ∀ R S, φ R = φ S → R = S)
    (φ_cubic : ∀ R, G.add R (G.add (φ R) (φ (φ R))) = G.zero)
    (P : E) (hP : σ P = P)
    (genP : ∀ R, σ R = R → ∃ j, R = G.nsmul j P)
    (ordP : ∀ j, G.nsmul j P = G.zero → ∃ c, j = (p + 1) * c)
    (hhalf : G.nsmul (2 * κ + 1) P ≠ G.zero)
    (hT : φ (G.nsmul (2 * u) P) = G.nsmul (2 * u) P)
    (k : Nat) : e P (φ P) ^ k = 1 ↔ ∃ c, k = 2 * u * c := by
  have hn : p + 1 = 2 * (3 * u) := by rw [succ_shell hκ, hu]
  have h23 : 2 * (3 * u) = 3 * (2 * u) := by rw [← mul_assoc', ← mul_assoc']
  have nP : G.nsmul (2 * (3 * u)) P = G.zero := by rw [← hn]; exact hexp P
  have ordP' : ∀ j, G.nsmul j P = G.zero → ∃ c, j = 3 * (2 * u) * c := by
    intro j hj
    obtain ⟨c, hc⟩ := ordP j hj
    exact ⟨c, by rw [hc, hn, h23]⟩
  have hhalf' : G.nsmul (3 * u) P ≠ G.zero := by rw [← hu]; exact hhalf
  rw [← npow_ext]
  exact distortion_order_weak (fun a b : Ext p ν => a * b) 1 Ext.mul_assoc Ext.mul_one Ext.one_mul G
    e he0 heA heL0 heLA halt σ hσ hσσ (equiv_shell hp hκ hν G e heL0 heLA σ hexp hconj) φ hφ hφσ
    φ_inj φ_cubic P genP nondeg u hP nP ordP' hhalf' hT k

/-- 48:F3, the kernel of the second pairing.  With the hypotheses of `distortion_order_shell`,
the multiple `aP` pairs trivially with every `φ(bP)` exactly when three copies annul `aP`. -/
theorem distortion_kernel_shell {κ : Nat} (hp : FRC.Nat.isPrime p) (hκ : p = 4 * κ + 1)
    (hν : ¬ ∃ y : Shell p, y * y = ν) (u : Nat) (hu : 2 * κ + 1 = 3 * u)
    (G : Group E) (e : E → E → Ext p ν)
    (he0 : ∀ R, e R G.zero = 1) (heA : ∀ R S T, e R (G.add S T) = e R S * e R T)
    (heL0 : ∀ S, e G.zero S = 1) (heLA : ∀ R T S, e (G.add R T) S = e R S * e T S)
    (halt : ∀ R, e R R = 1)
    (nondeg : ∀ R, (∀ S, e R S = 1) → R = G.zero)
    (hexp : ∀ R, G.nsmul (p + 1) R = G.zero)
    (σ : E → E) (hσ : ∀ R S, σ (G.add R S) = G.add (σ R) (σ S)) (hσσ : ∀ R, σ (σ R) = R)
    (hconj : ∀ R S, e (σ R) (σ S) = Ext.conj (e R S))
    (φ : E → E) (hφ : ∀ R S, φ (G.add R S) = G.add (φ R) (φ S))
    (hφσ : ∀ R, σ (φ R) = φ (φ (σ R)))
    (φ_inj : ∀ R S, φ R = φ S → R = S)
    (φ_cubic : ∀ R, G.add R (G.add (φ R) (φ (φ R))) = G.zero)
    (P : E) (hP : σ P = P)
    (genP : ∀ R, σ R = R → ∃ j, R = G.nsmul j P)
    (ordP : ∀ j, G.nsmul j P = G.zero → ∃ c, j = (p + 1) * c)
    (hhalf : G.nsmul (2 * κ + 1) P ≠ G.zero)
    (hT : φ (G.nsmul (2 * u) P) = G.nsmul (2 * u) P)
    (a : Nat) :
    (∀ b, e (G.nsmul a P) (φ (G.nsmul b P)) = 1) ↔ G.nsmul 3 (G.nsmul a P) = G.zero := by
  have ord : ∀ a, npow (fun a b : Ext p ν => a * b) 1 (e P (φ P)) a = 1 ↔ ∃ c, a = 2 * u * c := by
    intro a
    rw [npow_ext]
    exact distortion_order_shell hp hκ hν u hu G e he0 heA heL0 heLA halt nondeg hexp σ hσ hσσ
      hconj φ hφ hφσ φ_inj φ_cubic P hP genP ordP hhalf hT a
  have hn : p + 1 = 2 * (3 * u) := by rw [succ_shell hκ, hu]
  have h23 : 2 * (3 * u) = 3 * (2 * u) := by rw [← mul_assoc', ← mul_assoc']
  have nP : G.nsmul (3 * (2 * u)) P = G.zero := by rw [← h23, ← hn]; exact hexp P
  have ordP' : ∀ j, G.nsmul j P = G.zero → ∃ c, j = 3 * (2 * u) * c := by
    intro j hj
    obtain ⟨c, hc⟩ := ordP j hj
    exact ⟨c, by rw [hc, hn, h23]⟩
  exact (distortion_kernel (fun a b : Ext p ν => a * b) 1 Ext.one_mul G e he0 heA heL0 heLA φ hφ P
    (2 * u) ord a).trans (three_torsion G P (2 * u) nP ordP' a).symm

/-- 48:F3, the symmetry of the second pairing on the multiples of `P`. -/
theorem distortion_symmetric_shell (G : Group E) (e : E → E → Ext p ν)
    (he0 : ∀ R, e R G.zero = 1) (heA : ∀ R S T, e R (G.add S T) = e R S * e R T)
    (heL0 : ∀ S, e G.zero S = 1) (heLA : ∀ R T S, e (G.add R T) S = e R S * e T S)
    (φ : E → E) (hφ : ∀ R S, φ (G.add R S) = G.add (φ R) (φ S)) (P : E) (a b : Nat) :
    e (G.nsmul a P) (φ (G.nsmul b P)) = e (G.nsmul b P) (φ (G.nsmul a P)) :=
  distortion_symmetric (fun a b : Ext p ν => a * b) 1 Ext.mul_assoc Ext.mul_one G e he0 heA heL0
    heLA φ hφ P a b

end FRC.PairingOrders
