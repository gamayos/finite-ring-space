import FrcCore.Theme.Weil

/-!
# FrcCore.Theme.WeilCycle — the Weil root and the full cycle (the fractal theme)

The fourth file of the fractal theme (42-fractal, 22 December 2026). The product of matrices is associative and has the
identity as its unit, entry by entry; powers `mpow A n` are products from the left. A conjugate of a power is the
power of the conjugate (`conj_pow`), and the powers of a dilation are dilations (`mpow_dmat`). With
`U_C = G⁻¹ V`, `U_C⁻¹ = G⁻¹ V̄` and the drive `D_g = dmat g⁻¹`, the Weil root `Φ = U_C D_g⁻¹ U_C⁻¹ = U_C (dmat g) U_C⁻¹`
has `Φ^s = U_C (dmat g^s) U_C⁻¹`, so `Φ^κ = F`, `Φ^{2κ} = P`, `Φ^{3κ} = P F = F⁻¹`, `Φ^{4κ} = I`, and `Φ^s ≠ I` for
`0 < s < 4κ`: the order is `4κ` (row 42:C6). No axioms.
-/

namespace FRC
namespace Cyclo

variable {R : Type} [CRing R] {p : Nat} [Pos p]

/-! ## The algebra of matrices -/

theorem mmul_assoc (A B C : Mat R p) (x w : Shell p) : mmul (mmul A B) C x w = mmul A (mmul B C) x w := by
  unfold mmul
  rw [ssum_congr (fun y => (ssum_mul_right (fun t => A x t * B t y) (C y w)).symm), ssum_swap]
  refine ssum_congr (fun t => ?_)
  rw [← ssum_mul_left]
  exact ssum_congr (fun y => CR.mul_assoc _ _ _)

theorem mmul_congr {A A' B B' : Mat R p} (hA : ∀ x w, A x w = A' x w) (hB : ∀ x w, B x w = B' x w) (x w : Shell p) :
    mmul A B x w = mmul A' B' x w := by
  unfold mmul; exact ssum_congr (fun y => by rw [hA, hB])

theorem mmul_imat_left (B : Mat R p) (x w : Shell p) : mmul imat B x w = B x w := by
  unfold mmul imat; exact ssum_single x (fun y => B y w)

theorem mmul_imat_right (A : Mat R p) (x w : Shell p) : mmul A imat x w = A x w := by
  unfold mmul imat
  rw [ssum_congr (fun y => by rw [ind_comm, CR.mul_comm])]
  exact ssum_single w (fun y => A x y)

/-- The powers `A^0 = I`, `A^{n+1} = A^n A`. -/
def mpow (A : Mat R p) : Nat → Mat R p
  | 0 => imat
  | n + 1 => mmul (mpow A n) A

/-- The conjugate of a power is the power of the conjugate. -/
theorem conj_pow {U A Ui : Mat R p} (hUi : ∀ x w, mmul Ui U x w = imat x w) (hUU : ∀ x w, mmul U Ui x w = imat x w) :
    ∀ (n : Nat) (x w : Shell p), mpow (mmul U (mmul A Ui)) n x w = mmul U (mmul (mpow A n) Ui) x w
  | 0, x, w => by
    show (imat x w : R) = mmul U (mmul imat Ui) x w
    rw [mmul_congr (fun a b => rfl) (fun a b => mmul_imat_left Ui a b) x w, hUU]
  | n + 1, x, w => by
    show mmul (mpow (mmul U (mmul A Ui)) n) (mmul U (mmul A Ui)) x w = mmul U (mmul (mmul (mpow A n) A) Ui) x w
    rw [mmul_congr (conj_pow hUi hUU n) (fun a b => rfl) x w, mmul_assoc]
    refine mmul_congr (fun a b => rfl) (fun a b => ?_) x w
    -- (Aⁿ Ui) (U (A Ui)) = (Aⁿ A) Ui
    rw [mmul_assoc, mmul_congr (fun c d => rfl) (fun c d => (mmul_assoc Ui U (mmul A Ui) c d).symm) a b,
      mmul_congr (fun c d => rfl) (fun c d => mmul_congr hUi (fun e f => rfl) c d) a b,
      mmul_congr (fun c d => rfl) (fun c d => mmul_imat_left (mmul A Ui) c d) a b, ← mmul_assoc]

/-- The powers of a dilation: `(dmat b)^n = dmat (bⁿ)`. -/
theorem mpow_dmat (b : Shell p) : ∀ (n : Nat) (x w : Shell p), mpow (dmat b) n x w = (dmat (b ^ n) x w : R)
  | 0, x, w => by show (ind w x : R) = ind w (b ^ 0 * x); rw [Shell.pow_zero, Shell.one_mul]
  | n + 1, x, w => by
    show mmul (mpow (dmat b) n) (dmat b) x w = _
    rw [mmul_congr (mpow_dmat b n) (fun a c => rfl) x w, dmat_mul, Shell.pow_succ, Shell.mul_comm]

theorem dmat_one (x w : Shell p) : (dmat 1 x w : R) = imat x w := by
  show (ind w (1 * x) : R) = ind w x; rw [Shell.one_mul]

/-! ## 42:C6 — the Weil root and the full cycle -/

section cycle
variable {z : R} {κ : Nat} {g : Shell p}

/-- `U_C = G⁻¹ V`, `U_C⁻¹ = G⁻¹ V̄`, and the Weil root `Φ = U_C (dmat g) U_C⁻¹ = U_C D_g⁻¹ U_C⁻¹`. -/
def ucmat (z : R) (Gi : R) (i h : Shell p) : Mat R p := smul Gi (vmat z i h)
def ucinv (z : R) (Gi : R) (i h : Shell p) : Mat R p := smul Gi (vbar z i h)
def phimat (z : R) (Gi : R) (i h g : Shell p) : Mat R p := mmul (ucmat z Gi i h) (mmul (dmat g) (ucinv z Gi i h))

theorem gi_sq (F : Shell.Frame p κ g) (H : Root z p) {Gi : R} (hG : gsum z (1 : Shell p) * Gi = 1) :
    Gi * Gi * rnat p = 1 := by
  rw [← gauss_sq F H, CR.mul_mul_mul_comm, CR.mul_comm Gi, hG, CR.one_mul]

theorem uc_inv_left (F : Shell.Frame p κ g) (H : Root z p) {Gi : R} (hG : gsum z (1 : Shell p) * Gi = 1)
    {i h : Shell p} (hi : i * i = -1) (x w : Shell p) : mmul (ucinv z Gi i h) (ucmat z Gi i h) x w = imat x w := by
  unfold ucinv ucmat
  rw [mmul_smul_left, mmul_smul_right, vbar_vmat F H hi, ← CR.mul_assoc, ← CR.mul_assoc, gi_sq F H hG, CR.one_mul]

theorem uc_inv_right (F : Shell.Frame p κ g) (H : Root z p) {Gi : R} (hG : gsum z (1 : Shell p) * Gi = 1)
    {i h : Shell p} (hi : i * i = -1) (x w : Shell p) : mmul (ucmat z Gi i h) (ucinv z Gi i h) x w = imat x w := by
  unfold ucinv ucmat
  rw [mmul_smul_left, mmul_smul_right, vmat_vbar F H hi, ← CR.mul_assoc, ← CR.mul_assoc, gi_sq F H hG, CR.one_mul]

/-- `U_C (dmat b) U_C⁻¹ = G⁻² (V (dmat b) V̄)`. -/
theorem uc_conj (Gi : R) (i h b : Shell p) (x w : Shell p) :
    mmul (ucmat z Gi i h) (mmul (dmat b) (ucinv z Gi i h)) x w
      = Gi * Gi * mmul (vmat z i h) (mmul (dmat b) (vbar z i h)) x w := by
  unfold ucmat ucinv
  have e : ∀ a c, mmul (dmat b) (smul Gi (vbar z i h)) a c = smul Gi (mmul (dmat b) (vbar z i h)) a c :=
    fun a c => mmul_smul_right Gi _ _ a c
  rw [mmul_smul_left, mmul_congr (fun a c => rfl) e x w, mmul_smul_right, ← CR.mul_assoc]

/-- 42:C6 — `Φ^s = U_C (dmat g^s) U_C⁻¹`. -/
theorem phi_pow (F : Shell.Frame p κ g) (H : Root z p) {Gi : R} (hG : gsum z (1 : Shell p) * Gi = 1)
    {i h : Shell p} (hi : i * i = -1) (s : Nat) (x w : Shell p) :
    mpow (phimat z Gi i h g) s x w = mmul (ucmat z Gi i h) (mmul (dmat (g ^ s)) (ucinv z Gi i h)) x w := by
  unfold phimat
  rw [conj_pow (uc_inv_left F H hG hi) (uc_inv_right F H hG hi) s x w]
  exact mmul_congr (fun a c => rfl) (fun a c => mmul_congr (mpow_dmat g s) (fun d e => rfl) a c) x w

/-- 42:C6 — the cardinal powers: `Φ^κ = F`, `Φ^{2κ} = P`, `Φ^{3κ} = G⁻¹ P W = P F`, `Φ^{4κ} = I`, with
`i = −g^κ` the frame's quarter-turn. -/
theorem phi_cardinal (F : Shell.Frame p κ g) (H : Root z p) {Gi : R} (hG : gsum z (1 : Shell p) * Gi = 1)
    {h : Shell p} (hh : (1 + 1) * h = 1) (x w : Shell p) :
    let i := Shell.Frame.quarterTurn g κ
    mpow (phimat z Gi i h g) κ x w = smul Gi (wmat z) x w ∧
    mpow (phimat z Gi i h g) (2 * κ) x w = (dmat (-1) x w : R) ∧
    mpow (phimat z Gi i h g) (3 * κ) x w = smul Gi (mmul (dmat (-1)) (wmat z)) x w ∧
    mpow (phimat z Gi i h g) (4 * κ) x w = (imat x w : R) := by
  intro i
  have hi : i * i = -1 := F.quarter_turn_sq
  have gk : g ^ κ = -i := (Shell.neg_neg _).symm
  have g2k : g ^ (2 * κ) = -1 := F.half_period
  have g3k : g ^ (3 * κ) = i := by
    rw [show 3 * κ = 2 * κ + κ from by rw [Nat.succ_mul], Shell.pow_add, g2k, gk, Shell.neg_mul_neg, Shell.one_mul]
  have g4k : g ^ (4 * κ) = 1 := by rw [← F.n_eq]; exact F.pow_n
  have hGGG : Gi * Gi * gsum z (1 : Shell p) = Gi := by
    rw [CR.mul_assoc, CR.mul_comm Gi (gsum z (1 : Shell p)), hG, CR.mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [phi_pow F H hG hi, gk, uc_conj, cayley_quarter H hi hh, ← CR.mul_assoc, hGGG]; rfl
  · rw [phi_pow F H hG hi, g2k, uc_conj, cayley_half F H hi, ← CR.mul_assoc, gi_sq F H hG, CR.one_mul]
  · rw [phi_pow F H hG hi, g3k, uc_conj, cayley_three_quarter H hi hh, ← CR.mul_assoc, hGGG]; rfl
  · rw [phi_pow F H hG hi, g4k,
      mmul_congr (fun a c => rfl) (fun a c => mmul_congr dmat_one (fun d e => rfl) a c) x w,
      mmul_congr (fun a c => rfl) (fun a c => mmul_imat_left _ a c) x w, uc_inv_right F H hG hi]

/-- 42:C6 — `Φ^s ≠ I` for `0 < s < 4κ`, when `1 ≠ 0` in the ring: the order of `Φ` is `4κ`. -/
theorem phi_order (F : Shell.Frame p κ g) (H : Root z p) {Gi : R} (hG : gsum z (1 : Shell p) * Gi = 1)
    (h10 : (1 : R) ≠ 0) {i h : Shell p} (hi : i * i = -1) {s : Nat} (hs0 : 0 < s) (hs : s < p - 1) :
    ¬ ∀ x w, mpow (phimat z Gi i h g) s x w = (imat x w : R) := by
  intro hI
  let U := ucmat z Gi i h
  let Ui := ucinv z Gi i h
  let D : Mat R p := dmat (g ^ s)
  have hconj : ∀ x w, mmul U (mmul D Ui) x w = imat x w := fun x w => by
    rw [← phi_pow F H hG hi s x w]; exact hI x w
  -- D = (Ui U) D (Ui U) = Ui (U D Ui) U = Ui U = I
  have hL := uc_inv_left F H hG hi (h := h)
  have hD : ∀ x w, D x w = imat x w := by
    intro x w
    calc D x w = mmul imat (mmul D imat) x w := by rw [mmul_imat_left, mmul_imat_right]
      _ = mmul (mmul Ui U) (mmul D (mmul Ui U)) x w :=
          mmul_congr (fun a c => (hL a c).symm) (fun a c => mmul_congr (fun d e => rfl) (fun d e => (hL d e).symm) a c) x w
      _ = mmul Ui (mmul U (mmul D (mmul Ui U))) x w := mmul_assoc _ _ _ x w
      _ = mmul Ui (mmul U (mmul (mmul D Ui) U)) x w :=
          mmul_congr (fun a c => rfl) (fun a c => mmul_congr (fun d e => rfl) (fun d e => (mmul_assoc D Ui U d e).symm) a c) x w
      _ = mmul Ui (mmul (mmul U (mmul D Ui)) U) x w :=
          mmul_congr (fun a c => rfl) (fun a c => (mmul_assoc U (mmul D Ui) U a c).symm) x w
      _ = mmul Ui (mmul imat U) x w :=
          mmul_congr (fun a c => rfl) (fun a c => mmul_congr hconj (fun d e => rfl) a c) x w
      _ = mmul Ui U x w := mmul_congr (fun a c => rfl) (fun a c => mmul_imat_left U a c) x w
      _ = imat x w := hL x w
  have hne : g ^ s ≠ 1 := F.prim.2 s hs hs0
  have e := hD 1 (g ^ s)
  show False
  have e1 : (D 1 (g ^ s) : R) = 1 := by
    show (ind (g ^ s) (g ^ s * 1) : R) = 1; rw [Shell.mul_one]; unfold ind; rw [ite_eq_left rfl]
  have e2 : (imat 1 (g ^ s) : R) = 0 := by
    show (ind (g ^ s) 1 : R) = 0; unfold ind; rw [ite_eq_right hne]
  rw [e1, e2] at e
  exact h10 e

/-- 42:C6 — `Φ^{3κ}` is the inverse of `F`: `F (P F) = I`. -/
theorem fourier_inverse (F : Shell.Frame p κ g) (H : Root z p) {Gi : R} (hG : gsum z (1 : Shell p) * Gi = 1)
    (x w : Shell p) :
    mmul (smul Gi (wmat z)) (smul Gi (mmul (dmat (-1)) (wmat z))) x w = (imat x w : R) := by
  have hm : (-1 : Shell p) * -1 = 1 := by rw [Shell.neg_mul_neg, Shell.one_mul]
  rw [mmul_smul_left, mmul_smul_right, ← mmul_assoc, mmul_congr (wmat_dmat hm) (fun a c => rfl) x w, mmul_assoc,
    mmul_congr (fun a c => rfl) (wmat_sq H) x w, ← CR.mul_assoc]
  unfold mmul
  rw [ssum_congr (fun y => show (dmat (-1) x y : R) * (rnat p * dmat (-1) y w) = rnat p * (dmat (-1) x y * dmat (-1) y w)
    by rw [CR.mul_left_comm]), ssum_mul_left]
  rw [show ssum (fun y => (dmat (-1) x y : R) * dmat (-1) y w) = mmul (dmat (-1)) (dmat (-1)) x w from rfl,
    dmat_mul, hm, dmat_one, ← CR.mul_assoc, gi_sq F H hG, CR.one_mul]

end cycle

end Cyclo
end FRC
