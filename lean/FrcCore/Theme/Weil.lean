import FrcCore.Theme.Gauss

/-!
# FrcCore.Theme.Weil — the drive, the Fourier kernel and the Cayley kernel (the fractal theme)

The third file of the fractal theme (42-fractal, 22 December 2026). Matrices are functions of two residues of the shell
with values in the ring, and their equalities are stated entry by entry (no function extensionality). The drive's
matrix `dmat b` has `(dmat b · v)(x) = v(b x)`, so the drive `D_a` of the paper is `dmat a⁻¹`. The kernels are
unnormalised: `W(x, y) = ψ(xy) = G F(x, y)`, `V(x, y) = ψ(i(h x² − 2xy + y²)) = G U_C(x, y)` with `h = 2⁻¹`, and
`V̄(x, y) = ψ(−i(h y² − 2xy + x²))`, the conjugate transpose of `V`. With `G⁻¹ = G p⁻¹` the normalised operators are
`F = G⁻¹ W`, `U_C = G⁻¹ V` and `U_C⁻¹ = G⁻¹ V̄`.

* 42:C1 — `W D_a = D_{a⁻¹} W` (`wmat_dmat`), `W W = p P` (`wmat_sq`), and `G² = p` (`Gauss.gauss_sq`);
* 42:C2 — `D_i D_i = P` (`dmat_mul`), and `W D_i ≠ D_i W` when `p` is a unit and `1 ≠ 0` (`wmat_dmat_ne`);
* 42:C3 — the traces `tr W = G`, `tr W² = p`, `tr W³ = p G`, and `tr D_b = 1` for `b ≠ 1`, `tr I = p`;
* 42:C5 — `V V̄ = p I = V̄ V` (`vmat_unitary`), `V D_i V̄ = G W` (`cayley_quarter`), for every square root `i` of
  `−1` and `h` with `2h = 1`, and `V D_{−i} V̄ = G (P W)` (`cayley_three_quarter`), `V P V̄ = p P` (`cayley_half`);
  normalised, `U_C D_i U_C⁻¹ = F` (`cayley_quarter_normalised`).

No axioms.
-/

namespace FRC
namespace Cyclo

variable {R : Type} [CRing R] {p : Nat} [Pos p]

/-- A matrix over the shell. -/
abbrev Mat (R : Type) (p : Nat) := Shell p → Shell p → R

/-- The product `(A B)(x, w) = Σ_y A(x, y) B(y, w)`. -/
def mmul (A B : Mat R p) : Mat R p := fun x w => ssum (fun y => A x y * B y w)

/-- The scalar multiple. -/
def smul (c : R) (A : Mat R p) : Mat R p := fun x w => c * A x w

/-- The identity. -/
def imat : Mat R p := fun x w => ind w x

/-- The dilation matrix: `(dmat b · v)(x) = v(b x)`; the drive `D_a` is `dmat a⁻¹`, the parity `P = dmat (−1)`. -/
def dmat (b : Shell p) : Mat R p := fun x w => ind w (b * x)

/-- The trace. -/
def mtr (A : Mat R p) : R := ssum (fun x => A x x)

section kernels
variable (z : R) (i h : Shell p)

/-- `W(x, y) = ψ(xy)`, the unnormalised Fourier kernel: `F = G⁻¹ W`. -/
def wmat : Mat R p := fun x y => psi z (x * y)

/-- `V(x, y) = ψ(i(h x² − 2xy + y²))`, the unnormalised Cayley kernel: `U_C = G⁻¹ V`. -/
def vmat : Mat R p := fun x y => psi z (i * (h * x * x + -((1 + 1) * x * y) + y * y))

/-- `V̄(x, y) = ψ(−i(h y² − 2xy + x²))`, the conjugate transpose of `V`: `U_C⁻¹ = G⁻¹ V̄`. -/
def vbar : Mat R p := fun x y => psi z (-i * (h * y * y + -((1 + 1) * x * y) + x * x))
end kernels

/-! ## Ring identities on the shell (generated; `RE.sound`, decided by the kernel) -/

theorem vv_id (i h x y w : Shell p) :
    ((i * ((((h * x) * x) + -(((1 + 1) * x) * y)) + (y * y))) + (-i * ((((h * w) * w) + -(((1 + 1) * y) * w)) + (y * y)))) = (((i * h) * ((x * x) + -(w * w))) + (-(((1 + 1) * i) * (x + -w)) * y)) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i, h, x, y, w])
    (.add (.mul (.var 0) (.add (.add (.mul (.mul (.var 1) (.var 2)) (.var 2)) (.neg (.mul (.mul (.add .one .one) (.var 2)) (.var 3)))) (.mul (.var 3) (.var 3)))) (.mul (.neg (.var 0)) (.add (.add (.mul (.mul (.var 1) (.var 4)) (.var 4)) (.neg (.mul (.mul (.add .one .one) (.var 3)) (.var 4)))) (.mul (.var 3) (.var 3)))))
    (.add (.mul (.mul (.var 0) (.var 1)) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 4) (.var 4))))) (.mul (.neg (.mul (.mul (.add .one .one) (.var 0)) (.add (.var 2) (.neg (.var 4))))) (.var 3))) (by decide +kernel)

theorem vbv_id (i h x y w : Shell p) :
    ((-i * ((((h * y) * y) + -(((1 + 1) * x) * y)) + (x * x))) + (i * ((((h * y) * y) + -(((1 + 1) * y) * w)) + (w * w)))) = ((i * ((w * w) + -(x * x))) + ((((1 + 1) * i) * (x + -w)) * y)) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i, h, x, y, w])
    (.add (.mul (.neg (.var 0)) (.add (.add (.mul (.mul (.var 1) (.var 3)) (.var 3)) (.neg (.mul (.mul (.add .one .one) (.var 2)) (.var 3)))) (.mul (.var 2) (.var 2)))) (.mul (.var 0) (.add (.add (.mul (.mul (.var 1) (.var 3)) (.var 3)) (.neg (.mul (.mul (.add .one .one) (.var 3)) (.var 4)))) (.mul (.var 4) (.var 4)))))
    (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 2) (.var 2))))) (.mul (.mul (.mul (.add .one .one) (.var 0)) (.add (.var 2) (.neg (.var 4)))) (.var 3))) (by decide +kernel)

theorem c5_id (i h x y w : Shell p) :
    ((i * ((((h * x) * x) + -(((1 + 1) * x) * y)) + (y * y))) + (-i * ((((h * w) * w) + -(((1 + 1) * (-i * y)) * w)) + ((-i * y) * (-i * y))))) = (((((((1 + 1) * i) * (y * y)) + ((((1 + 1) * ((1 + 1) * i)) * (-((i * h) * w) + -(h * x))) * y)) + ((i * h) * ((x * x) + -(w * w)))) + (((i * i) + 1) * ((-((i * y) * y) + ((((1 + 1 + 1 + 1) * h) * y) * w)) + -(((1 + 1) * y) * w)))) + ((((1 + 1) * h) + -(1)) * (((((1 + 1) * i) * x) * y) + -(((1 + 1) * y) * w)))) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i, h, x, y, w])
    (.add (.mul (.var 0) (.add (.add (.mul (.mul (.var 1) (.var 2)) (.var 2)) (.neg (.mul (.mul (.add .one .one) (.var 2)) (.var 3)))) (.mul (.var 3) (.var 3)))) (.mul (.neg (.var 0)) (.add (.add (.mul (.mul (.var 1) (.var 4)) (.var 4)) (.neg (.mul (.mul (.add .one .one) (.mul (.neg (.var 0)) (.var 3))) (.var 4)))) (.mul (.mul (.neg (.var 0)) (.var 3)) (.mul (.neg (.var 0)) (.var 3))))))
    (.add (.add (.add (.add (.mul (.mul (.add .one .one) (.var 0)) (.mul (.var 3) (.var 3))) (.mul (.mul (.mul (.add .one .one) (.mul (.add .one .one) (.var 0))) (.add (.neg (.mul (.mul (.var 0) (.var 1)) (.var 4))) (.neg (.mul (.var 1) (.var 2))))) (.var 3))) (.mul (.mul (.var 0) (.var 1)) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 4) (.var 4)))))) (.mul (.add (.mul (.var 0) (.var 0)) .one) (.add (.add (.neg (.mul (.mul (.var 0) (.var 3)) (.var 3))) (.mul (.mul (.mul (.add (.add (.add .one .one) .one) .one) (.var 1)) (.var 3)) (.var 4))) (.neg (.mul (.mul (.add .one .one) (.var 3)) (.var 4)))))) (.mul (.add (.mul (.add .one .one) (.var 1)) (.neg .one)) (.add (.mul (.mul (.mul (.add .one .one) (.var 0)) (.var 2)) (.var 3)) (.neg (.mul (.mul (.add .one .one) (.var 3)) (.var 4)))))) (by decide +kernel)

theorem c5_fin (i h x w : Shell p) :
    (((i * h) * ((x * x) + -(w * w))) + -(((1 + 1) * i) * ((-((i * h) * w) + -(h * x)) * (-((i * h) * w) + -(h * x))))) = (((x * w) + (((i * i) + 1) * (-((((((1 + 1) * i) * h) * h) * w) * w) + -(((((1 + 1 + 1 + 1) * h) * h) * x) * w)))) + ((((1 + 1) * h) + -(1)) * (((-(((i * h) * x) * x) + (((i * h) * w) * w)) + ((((1 + 1) * h) * x) * w)) + (x * w)))) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i, h, x, w])
    (.add (.mul (.mul (.var 0) (.var 1)) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3))))) (.neg (.mul (.mul (.add .one .one) (.var 0)) (.mul (.add (.neg (.mul (.mul (.var 0) (.var 1)) (.var 3))) (.neg (.mul (.var 1) (.var 2)))) (.add (.neg (.mul (.mul (.var 0) (.var 1)) (.var 3))) (.neg (.mul (.var 1) (.var 2))))))))
    (.add (.add (.mul (.var 2) (.var 3)) (.mul (.add (.mul (.var 0) (.var 0)) .one) (.add (.neg (.mul (.mul (.mul (.mul (.mul (.add .one .one) (.var 0)) (.var 1)) (.var 1)) (.var 3)) (.var 3))) (.neg (.mul (.mul (.mul (.mul (.add (.add (.add .one .one) .one) .one) (.var 1)) (.var 1)) (.var 2)) (.var 3)))))) (.mul (.add (.mul (.add .one .one) (.var 1)) (.neg .one)) (.add (.add (.add (.neg (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 2))) (.mul (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.var 3))) (.mul (.mul (.mul (.add .one .one) (.var 1)) (.var 2)) (.var 3))) (.mul (.var 2) (.var 3))))) (by decide +kernel)

theorem c5m_id (i h x y w : Shell p) :
    ((i * ((((h * x) * x) + -(((1 + 1) * x) * y)) + (y * y))) + (-i * ((((h * w) * w) + -(((1 + 1) * (i * y)) * w)) + ((i * y) * (i * y))))) = (((((((1 + 1) * i) * (y * y)) + ((((1 + 1) * ((1 + 1) * i)) * (-(h * x) + ((i * h) * w))) * y)) + ((i * h) * ((x * x) + -(w * w)))) + (((i * i) + 1) * ((-((i * y) * y) + -((((1 + 1 + 1 + 1) * h) * y) * w)) + (((1 + 1) * y) * w)))) + ((((1 + 1) * h) + -(1)) * (((((1 + 1) * i) * x) * y) + (((1 + 1) * y) * w)))) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i, h, x, y, w])
    (.add (.mul (.var 0) (.add (.add (.mul (.mul (.var 1) (.var 2)) (.var 2)) (.neg (.mul (.mul (.add .one .one) (.var 2)) (.var 3)))) (.mul (.var 3) (.var 3)))) (.mul (.neg (.var 0)) (.add (.add (.mul (.mul (.var 1) (.var 4)) (.var 4)) (.neg (.mul (.mul (.add .one .one) (.mul (.var 0) (.var 3))) (.var 4)))) (.mul (.mul (.var 0) (.var 3)) (.mul (.var 0) (.var 3))))))
    (.add (.add (.add (.add (.mul (.mul (.add .one .one) (.var 0)) (.mul (.var 3) (.var 3))) (.mul (.mul (.mul (.add .one .one) (.mul (.add .one .one) (.var 0))) (.add (.neg (.mul (.var 1) (.var 2))) (.mul (.mul (.var 0) (.var 1)) (.var 4)))) (.var 3))) (.mul (.mul (.var 0) (.var 1)) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 4) (.var 4)))))) (.mul (.add (.mul (.var 0) (.var 0)) .one) (.add (.add (.neg (.mul (.mul (.var 0) (.var 3)) (.var 3))) (.neg (.mul (.mul (.mul (.add (.add (.add .one .one) .one) .one) (.var 1)) (.var 3)) (.var 4)))) (.mul (.mul (.add .one .one) (.var 3)) (.var 4))))) (.mul (.add (.mul (.add .one .one) (.var 1)) (.neg .one)) (.add (.mul (.mul (.mul (.add .one .one) (.var 0)) (.var 2)) (.var 3)) (.mul (.mul (.add .one .one) (.var 3)) (.var 4))))) (by decide +kernel)

theorem c5m_fin (i h x w : Shell p) :
    (((i * h) * ((x * x) + -(w * w))) + -(((1 + 1) * i) * ((-(h * x) + ((i * h) * w)) * (-(h * x) + ((i * h) * w))))) = (((-x * w) + (((i * i) + 1) * (-((((((1 + 1) * i) * h) * h) * w) * w) + (((((1 + 1 + 1 + 1) * h) * h) * x) * w)))) + ((((1 + 1) * h) + -(1)) * (((-(((i * h) * x) * x) + (((i * h) * w) * w)) + -((((1 + 1) * h) * x) * w)) + -(x * w)))) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i, h, x, w])
    (.add (.mul (.mul (.var 0) (.var 1)) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3))))) (.neg (.mul (.mul (.add .one .one) (.var 0)) (.mul (.add (.neg (.mul (.var 1) (.var 2))) (.mul (.mul (.var 0) (.var 1)) (.var 3))) (.add (.neg (.mul (.var 1) (.var 2))) (.mul (.mul (.var 0) (.var 1)) (.var 3)))))))
    (.add (.add (.mul (.neg (.var 2)) (.var 3)) (.mul (.add (.mul (.var 0) (.var 0)) .one) (.add (.neg (.mul (.mul (.mul (.mul (.mul (.add .one .one) (.var 0)) (.var 1)) (.var 1)) (.var 3)) (.var 3))) (.mul (.mul (.mul (.mul (.add (.add (.add .one .one) .one) .one) (.var 1)) (.var 1)) (.var 2)) (.var 3))))) (.mul (.add (.mul (.add .one .one) (.var 1)) (.neg .one)) (.add (.add (.add (.neg (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 2))) (.mul (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.var 3))) (.neg (.mul (.mul (.mul (.add .one .one) (.var 1)) (.var 2)) (.var 3)))) (.neg (.mul (.var 2) (.var 3)))))) (by decide +kernel)

theorem par_id (i h x y w : Shell p) :
    ((i * ((((h * x) * x) + -(((1 + 1) * x) * y)) + (y * y))) + (-i * ((((h * w) * w) + -(((1 + 1) * -y) * w)) + (-y * -y)))) = (((i * h) * ((x * x) + -(w * w))) + (-(((1 + 1) * i) * (x + w)) * y)) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i, h, x, y, w])
    (.add (.mul (.var 0) (.add (.add (.mul (.mul (.var 1) (.var 2)) (.var 2)) (.neg (.mul (.mul (.add .one .one) (.var 2)) (.var 3)))) (.mul (.var 3) (.var 3)))) (.mul (.neg (.var 0)) (.add (.add (.mul (.mul (.var 1) (.var 4)) (.var 4)) (.neg (.mul (.mul (.add .one .one) (.neg (.var 3))) (.var 4)))) (.mul (.neg (.var 3)) (.neg (.var 3))))))
    (.add (.mul (.mul (.var 0) (.var 1)) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 4) (.var 4))))) (.mul (.neg (.mul (.mul (.add .one .one) (.var 0)) (.add (.var 2) (.var 4)))) (.var 3))) (by decide +kernel)

theorem sq_id (i : Shell p) :
    ((1 + 1) * i) = ((1 * ((1 + i) * (1 + i))) + (((i * i) + 1) * -(1))) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i])
    (.mul (.add .one .one) (.var 0))
    (.add (.mul .one (.mul (.add .one (.var 0)) (.add .one (.var 0)))) (.mul (.add (.mul (.var 0) (.var 0)) .one) (.neg .one))) (by decide +kernel)

theorem inv_id (i h : Shell p) :
    ((1 + i) * (h * (1 + -i))) = ((1 + (((i * i) + 1) * -h)) + ((((1 + 1) * h) + -(1)) * 1)) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i, h])
    (.mul (.add .one (.var 0)) (.mul (.var 1) (.add .one (.neg (.var 0)))))
    (.add (.add .one (.mul (.add (.mul (.var 0) (.var 0)) .one) (.neg (.var 1)))) (.mul (.add (.mul (.add .one .one) (.var 1)) (.neg .one)) .one)) (by decide +kernel)


theorem red2 {L T a b X Y : Shell p} (h : L = T + a * X + b * Y) (ha : a = 0) (hb : b = 0) : L = T := by
  rw [h, ha, hb, Shell.zero_mul, Shell.zero_mul, Shell.add_zero, Shell.add_zero]

theorem red1 {L T a X : Shell p} (h : L = T + a * X) (ha : a = 0) : L = T := by
  rw [h, ha, Shell.zero_mul, Shell.add_zero]

/-! ## Products with dilations -/

theorem ind_comm (x a : Shell p) : (ind x a : R) = ind a x := by
  unfold ind
  exact match decEq x a with
    | isTrue h => by rw [ite_eq_left h, ite_eq_left h.symm]
    | isFalse h => by rw [ite_eq_right h, ite_eq_right (fun e => h e.symm)]

/-- `(dmat b · B)(x, w) = B(b x, w)`. -/
theorem mmul_dmat_left (b : Shell p) (B : Mat R p) (x w : Shell p) : mmul (dmat b) B x w = B (b * x) w := by
  unfold mmul dmat; exact ssum_single (b * x) (fun y => B y w)

theorem ind_mul {b b' : Shell p} (hb : b * b' = 1) (w y : Shell p) : (ind w (b * y) : R) = ind y (b' * w) := by
  unfold ind
  exact match decEq w (b * y) with
    | isTrue e => by
        rw [ite_eq_left e, ite_eq_left (by rw [e, ← Shell.mul_assoc, Shell.mul_comm b' b, hb, Shell.one_mul])]
    | isFalse e => by
        rw [ite_eq_right e, ite_eq_right (fun e' => e (by rw [e', ← Shell.mul_assoc, hb, Shell.one_mul]))]

/-- `(A · dmat b)(x, w) = A(x, b⁻¹ w)`. -/
theorem mmul_dmat_right {b b' : Shell p} (hb : b * b' = 1) (A : Mat R p) (x w : Shell p) :
    mmul A (dmat b) x w = A x (b' * w) := by
  unfold mmul dmat
  rw [ssum_congr (fun y => by rw [ind_mul hb w y, CR.mul_comm])]
  exact ssum_single (b' * w) (fun y => A x y)

/-- `dmat a · dmat b = dmat (b a)`. -/
theorem dmat_mul (a b x w : Shell p) : mmul (dmat a) (dmat b) x w = (dmat (b * a) x w : R) := by
  rw [mmul_dmat_left]; unfold dmat; rw [Shell.mul_assoc]

/-! ## 42:C1 and 42:C2 -/

section
variable {z : R}

/-- 42:C1 — `W · dmat b = dmat b⁻¹ · W`: the Fourier transform reverses the drive, `F D_a F⁻¹ = D_{a⁻¹}`. -/
theorem wmat_dmat {b b' : Shell p} (hb : b * b' = 1) (x w : Shell p) :
    mmul (wmat z) (dmat b) x w = mmul (dmat b') (wmat z) x w := by
  rw [mmul_dmat_right hb, mmul_dmat_left]; unfold wmat
  rw [← Shell.mul_assoc, Shell.mul_comm x b']

theorem sum_lin (hz : rpow z p = 1) (c β : Shell p) :
    ssum (fun y : Shell p => psi z (c + β * y)) = psi z c * ssum (fun y : Shell p => psi z (β * y)) := by
  rw [← ssum_mul_left]; exact ssum_congr (fun y => psi_add hz c (β * y))

/-- 42:C1 — `W W = p P`: the half turn `F² = P`. -/
theorem wmat_sq (H : Root z p) (x w : Shell p) :
    mmul (wmat z) (wmat z) x w = rnat p * (dmat (-1) x w : R) := by
  unfold mmul wmat dmat
  rw [ssum_congr (fun y => by rw [← psi_add H.pow_p, Shell.mul_comm x y, ← Shell.left_distrib, Shell.mul_comm]),
    orth_sum H]
  unfold ind
  exact match decEq (x + w) 0 with
    | isTrue e => by
        rw [ite_eq_left e, ite_eq_left (by rw [Shell.neg_one_mul]; exact (Shell.neg_eq_of_add_eq_zero e).symm),
          CR.mul_one]
    | isFalse e => by
        rw [ite_eq_right e, ite_eq_right (fun e' => e (by rw [e', Shell.neg_one_mul, Shell.add_neg])), CR.mul_zero]

/-- 42:C2 — the Fourier transform and the quarter-turn zoom do not commute: some entry of `W D_i` differs from the
same entry of `D_i W`, when `p` is a unit of the ring and `1 ≠ 0`. Here `D_i = dmat (−i)`. -/
theorem wmat_dmat_ne {κ : Nat} {g : Shell p} (F : Shell.Frame p κ g) (H : Root z p) {pinv : R}
    (hp : rnat p * pinv = 1) (h10 : (1 : R) ≠ 0) {i h : Shell p} (hi : i * i = -1) (hh : (1 + 1) * h = 1) :
    mmul (wmat z) (dmat (-i)) h (-i) ≠ mmul (dmat (-i)) (wmat z) h (-i) := by
  have hb : -i * i = 1 := by rw [← Shell.neg_mul, hi, Shell.neg_neg]
  rw [mmul_dmat_right hb, mmul_dmat_left]
  unfold wmat
  intro e
  have e1 : h * (i * -i) = h := by rw [← Shell.mul_neg, hi, Shell.neg_neg, Shell.mul_one]
  have e2 : -i * h * -i = -h := by
    rw [Shell.mul_comm (-i) h, Shell.mul_assoc, Shell.neg_mul_neg, hi, ← Shell.mul_neg, Shell.mul_one]
  rw [e1, e2] at e
  -- ψ(h) = ψ(−h) forces ψ(1) = 1, so ψ(x) = 1 for every x, and the orthogonality sum at a = 1 is p = 0
  have e3 : psi z (1 : Shell p) = 1 := by
    have : psi z ((1 + 1) * h) = psi z h * psi z h := by
      rw [Shell.right_distrib, Shell.one_mul, psi_add H.pow_p]
    rw [hh] at this
    rw [this]; conv => lhs; arg 2; rw [e]
    rw [CR.mul_comm]; exact psi_neg H.pow_p h
  have e4 : ∀ x : Shell p, psi z ((1 : Shell p) * x) = 1 := by
    intro x; rw [Shell.one_mul]; unfold psi
    have h1 : (1 : Shell p).val = 1 := by
      show 1 % p = 1; exact FRC.Nat.mod_eq_of_lt F.one_lt_p
    have hz1 : z = 1 := by
      have := e3; unfold psi at this; rw [h1, rpow_one] at this; exact this
    rw [hz1, one_rpow]
  have e5 := H.orth 1 F.one_ne_zero
  rw [ssum_congr e4, ssum_const, CR.mul_one] at e5
  apply h10
  rw [← hp, e5, CR.zero_mul]

end

/-! ## 42:C3 — the traces -/

section
variable {z : R}

theorem mtr_wmat : mtr (wmat z : Mat R p) = gsum z (1 : Shell p) := by
  unfold mtr wmat gsum; exact ssum_congr (fun x => by rw [Shell.one_mul])

/-- `x = b x` only at `x = 0` when `b ≠ 1`. -/
theorem fixed_zero {κ : Nat} {g : Shell p} (F : Shell.Frame p κ g) {b x : Shell p} (hb : b ≠ 1) (h : x = b * x) :
    x = 0 := by
  have e : (1 + -b) * x = 0 := by
    rw [Shell.right_distrib, Shell.one_mul, ← Shell.neg_mul, ← h, Shell.add_neg]
  exact match F.mul_eq_zero e with
    | Or.inl e' => absurd (by
        have h2 : 1 + -b + b = 0 + b := congrArg (fun t => t + b) e'
        rw [Shell.add_assoc, Shell.neg_add, Shell.add_zero, Shell.zero_add] at h2
        exact h2.symm) hb
    | Or.inr e' => e'

/-- 42:C3 — a dilation other than the identity has trace `1`. -/
theorem mtr_dmat {κ : Nat} {g : Shell p} (F : Shell.Frame p κ g) {b : Shell p} (hb : b ≠ 1) :
    mtr (dmat b : Mat R p) = 1 := by
  unfold mtr dmat
  rw [ssum_congr (fun x => show (ind x (b * x) : R) = ind x 0 * 1 by
    rw [CR.mul_one]; unfold ind
    exact match decEq x (b * x) with
      | isTrue e => by rw [ite_eq_left e, ite_eq_left (fixed_zero F hb e)]
      | isFalse e => by
          rw [ite_eq_right e, ite_eq_right (fun e' => e (by rw [e', Shell.mul_zero]))])]
  exact ssum_single (0 : Shell p) (fun _ => (1 : R))

/-- 42:C3 — the identity has trace `p`. -/
theorem mtr_imat : mtr (imat : Mat R p) = rnat p := by
  unfold mtr imat; rw [ssum_congr (fun x => show (ind x x : R) = 1 by unfold ind; rw [ite_eq_left rfl]), ssum_const,
    CR.mul_one]

/-- 42:C3 — `tr W² = p`: the parity fixes only the origin. -/
theorem mtr_wmat_sq {κ : Nat} {g : Shell p} (F : Shell.Frame p κ g) (H : Root z p) :
    mtr (mmul (wmat z) (wmat z) : Mat R p) = rnat p := by
  have hb : (-1 : Shell p) ≠ 1 := fun e => F.two_ne_zero (by
    rw [Shell.Frame.two_eq_one_add_one]
    have h2 : (1 : Shell p) + -1 = 1 + 1 := congrArg (fun t => (1 : Shell p) + t) e
    rw [Shell.add_neg] at h2; exact h2.symm)
  unfold mtr
  rw [ssum_congr (fun x => wmat_sq H x x), ssum_mul_left]
  have := mtr_dmat (R := R) F hb
  unfold mtr at this; rw [this, CR.mul_one]

/-- 42:C3 — `tr W³ = p G`. -/
theorem mtr_wmat_cube {κ : Nat} {g : Shell p} (F : Shell.Frame p κ g) (H : Root z p) :
    mtr (mmul (mmul (wmat z) (wmat z)) (wmat z) : Mat R p) = rnat p * gsum z (1 : Shell p) := by
  unfold mtr
  have e : ∀ x : Shell p, mmul (mmul (wmat z) (wmat z)) (wmat z) x x = rnat p * psi z (-1 * (x * x)) := by
    intro x
    unfold mmul
    rw [ssum_congr (fun y => by rw [show ssum (fun y' => wmat z x y' * wmat z y' y) = mmul (wmat z) (wmat z) x y from rfl,
      wmat_sq H x y, CR.mul_assoc]), ssum_mul_left]
    unfold dmat
    rw [ssum_congr (fun y => show (ind y (-1 * x) : R) * wmat z y x = ind y (-1 * x) * wmat z y x from rfl),
      ssum_single (-1 * x) (fun y => wmat z y x)]
    unfold wmat; rw [Shell.mul_assoc]
  rw [ssum_congr e, ssum_mul_left]
  congr 1
  -- Σ_x ψ(−x²) = S(−1) = S(1)
  have hi := F.quarter_turn_sq
  have hu : Shell.Frame.quarterTurn g κ * -(Shell.Frame.quarterTurn g κ) = 1 := by
    rw [← Shell.mul_neg, hi, Shell.neg_neg]
  show gsum z (-1 : Shell p) = gsum z (1 : Shell p)
  rw [← hi, ← gauss_unit hu (1 : Shell p), Shell.one_mul]

end

/-! ## 42:C5 — the Cayley kernel -/

section cayley
variable {z : R} {κ : Nat} {g : Shell p}

theorem two_i_cancel (F : Shell.Frame p κ g) {i t : Shell p} (hi : i * i = -1) (h : (1 + 1) * i * t = 0) : t = 0 := by
  rw [Shell.mul_assoc] at h
  exact match F.mul_eq_zero h with
    | Or.inl h2 => absurd (by rw [Shell.Frame.two_eq_one_add_one]; exact h2) F.two_ne_zero
    | Or.inr h2 => match F.mul_eq_zero h2 with
      | Or.inl h3 => absurd (by rw [← hi, h3, Shell.mul_zero]) (fun (e : (0 : Shell p) = -1) =>
          F.one_ne_zero (by
            have e2 : -(0 : Shell p) = - -1 := congrArg (fun t => -t) e
            rw [Shell.neg_neg, Shell.neg_zero] at e2; exact e2.symm))
      | Or.inr h3 => h3

theorem sub_eq_zero_iff {x w : Shell p} (h : x + -w = 0) : x = w := by
  have e : x + -w + w = 0 + w := by rw [h]
  rw [Shell.add_assoc, Shell.neg_add, Shell.add_zero, Shell.zero_add] at e; exact e

/-- 42:C5 — `V V̄ = p I`: the Cayley kernel is unitary up to `p`. -/
theorem vmat_vbar (F : Shell.Frame p κ g) (H : Root z p) {i h : Shell p} (hi : i * i = -1) (x w : Shell p) :
    mmul (vmat z i h) (vbar z i h) x w = rnat p * (imat x w : R) := by
  unfold mmul vmat vbar imat
  rw [ssum_congr (fun y => by rw [← psi_add H.pow_p, vv_id]), sum_lin H.pow_p, orth_sum H]
  unfold ind
  exact match decEq w x with
    | isTrue e => by
        have e2 : -((1 + 1) * i * (x + -x)) = 0 := by rw [Shell.add_neg, Shell.mul_zero, Shell.neg_zero]
        have e3 : i * h * (x * x + -(x * x)) = 0 := by rw [Shell.add_neg, Shell.mul_zero]
        rw [e, ite_eq_left rfl, e2, e3, ite_eq_left rfl, psi_zero, CR.one_mul, CR.mul_one]
    | isFalse e => by
        rw [ite_eq_right e, ite_eq_right, CR.mul_zero, CR.mul_zero]
        intro h0
        have h1 : (1 + 1) * i * (x + -w) = 0 := by
          have h2 : - -((1 + 1) * i * (x + -w)) = -0 := congrArg (fun t => -t) h0
          rw [Shell.neg_neg, Shell.neg_zero] at h2; exact h2
        exact e (sub_eq_zero_iff (two_i_cancel F hi h1)).symm

/-- 42:C5 — `V̄ V = p I`. -/
theorem vbar_vmat (F : Shell.Frame p κ g) (H : Root z p) {i h : Shell p} (hi : i * i = -1) (x w : Shell p) :
    mmul (vbar z i h) (vmat z i h) x w = rnat p * (imat x w : R) := by
  unfold mmul vmat vbar imat
  rw [ssum_congr (fun y => by rw [← psi_add H.pow_p, vbv_id]), sum_lin H.pow_p, orth_sum H]
  unfold ind
  exact match decEq w x with
    | isTrue e => by
        have e2 : (1 + 1) * i * (x + -x) = 0 := by rw [Shell.add_neg, Shell.mul_zero]
        have e3 : i * (x * x + -(x * x)) = 0 := by rw [Shell.add_neg, Shell.mul_zero]
        rw [e, ite_eq_left rfl, e2, e3, ite_eq_left rfl, psi_zero, CR.one_mul, CR.mul_one]
    | isFalse e => by
        rw [ite_eq_right e, ite_eq_right, CR.mul_zero, CR.mul_zero]
        intro h0
        exact e (sub_eq_zero_iff (two_i_cancel F hi h0)).symm

/-- `S(2i) = S(1) = G`: `2i = (1 + i)²` and `1 + i` is a unit. -/
theorem gsum_two_i {i h : Shell p} (hi : i * i = -1) (hh : (1 + 1) * h = 1) :
    gsum z ((1 + 1) * i) = gsum z (1 : Shell p) := by
  have hi' : i * i + 1 = 0 := by rw [hi, Shell.neg_add]
  have hh' : (1 + 1) * h + -(1 : Shell p) = 0 := by rw [hh, Shell.add_neg]
  rw [red1 (sq_id i) hi']
  exact gauss_unit (red2 (inv_id i h) hi' hh') 1

/-- 42:C5 — `V D_i V̄ = G W` with `D_i = dmat (−i)`, for every square root `i` of `−1` and `h = 2⁻¹`. -/
theorem cayley_quarter (H : Root z p) {i h : Shell p} (hi : i * i = -1) (hh : (1 + 1) * h = 1) (x w : Shell p) :
    mmul (vmat z i h) (mmul (dmat (-i)) (vbar z i h)) x w = gsum z (1 : Shell p) * wmat z x w := by
  have hi' : i * i + 1 = 0 := by rw [hi, Shell.neg_add]
  have hh' : (1 + 1) * h + -(1 : Shell p) = 0 := by rw [hh, Shell.add_neg]
  have hy : ∀ y, vmat z i h x y * mmul (dmat (-i)) (vbar z i h) y w
      = psi z ((1 + 1) * i * (y * y) + (1 + 1) * ((1 + 1) * i) * (-(i * h * w) + -(h * x)) * y)
        * psi z (i * h * (x * x + -(w * w))) := by
    intro y
    rw [mmul_dmat_left]; unfold vmat vbar
    rw [← psi_add H.pow_p, ← psi_add H.pow_p, red2 (c5_id i h x y w) hi' hh']
  show ssum (fun y => vmat z i h x y * mmul (dmat (-i)) (vbar z i h) y w) = _
  rw [ssum_congr hy, ssum_mul_right, gauss_shift H.pow_p, CR.mul_comm, ← CR.mul_assoc, ← psi_add H.pow_p,
    red2 (c5_fin i h x w) hi' hh', gsum_two_i hi hh, CR.mul_comm]
  rfl

/-- 42:C5 — `V D_{−i} V̄ = G (P W)`, with `D_{−i} = dmat i`: the three-quarter turn. -/
theorem cayley_three_quarter (H : Root z p) {i h : Shell p} (hi : i * i = -1) (hh : (1 + 1) * h = 1) (x w : Shell p) :
    mmul (vmat z i h) (mmul (dmat i) (vbar z i h)) x w = gsum z (1 : Shell p) * mmul (dmat (-1)) (wmat z) x w := by
  have hi' : i * i + 1 = 0 := by rw [hi, Shell.neg_add]
  have hh' : (1 + 1) * h + -(1 : Shell p) = 0 := by rw [hh, Shell.add_neg]
  have hy : ∀ y, vmat z i h x y * mmul (dmat i) (vbar z i h) y w
      = psi z ((1 + 1) * i * (y * y) + (1 + 1) * ((1 + 1) * i) * (-(h * x) + i * h * w) * y)
        * psi z (i * h * (x * x + -(w * w))) := by
    intro y
    rw [mmul_dmat_left]; unfold vmat vbar
    rw [← psi_add H.pow_p, ← psi_add H.pow_p, red2 (c5m_id i h x y w) hi' hh']
  rw [mmul_dmat_left]
  show ssum (fun y => vmat z i h x y * mmul (dmat i) (vbar z i h) y w) = _
  rw [ssum_congr hy, ssum_mul_right, gauss_shift H.pow_p, CR.mul_comm, ← CR.mul_assoc, ← psi_add H.pow_p,
    red2 (c5m_fin i h x w) hi' hh', gsum_two_i hi hh, CR.mul_comm, Shell.neg_one_mul]
  rfl

/-- 42:C5 — `V P V̄ = p P`: the half turn. -/
theorem cayley_half (F : Shell.Frame p κ g) (H : Root z p) {i h : Shell p} (hi : i * i = -1) (x w : Shell p) :
    mmul (vmat z i h) (mmul (dmat (-1)) (vbar z i h)) x w = rnat p * (dmat (-1) x w : R) := by
  have hy : ∀ y, vmat z i h x y * mmul (dmat (-1)) (vbar z i h) y w
      = psi z (i * h * (x * x + -(w * w)) + -((1 + 1) * i * (x + w)) * y) := by
    intro y
    rw [mmul_dmat_left, Shell.neg_one_mul]; unfold vmat vbar
    rw [← psi_add H.pow_p, par_id]
  show ssum (fun y => vmat z i h x y * mmul (dmat (-1)) (vbar z i h) y w) = _
  rw [ssum_congr hy, sum_lin H.pow_p, orth_sum H]
  unfold dmat ind
  exact match decEq w (-1 * x) with
    | isTrue e => by
        have e' : x + w = 0 := by rw [e, Shell.neg_one_mul, Shell.add_neg]
        have e2 : -((1 + 1) * i * (x + w)) = 0 := by rw [e', Shell.mul_zero, Shell.neg_zero]
        have e3 : x * x + -(w * w) = 0 := by rw [e, Shell.neg_one_mul, Shell.neg_mul_neg, Shell.add_neg]
        rw [ite_eq_left e, e2, ite_eq_left rfl, e3, Shell.mul_zero, psi_zero, CR.one_mul, CR.mul_one]
    | isFalse e => by
        rw [ite_eq_right e, ite_eq_right, CR.mul_zero, CR.mul_zero]
        intro h0
        have h1 : (1 + 1) * i * (x + w) = 0 := by
          have h2 : - -((1 + 1) * i * (x + w)) = -0 := congrArg (fun t => -t) h0
          rw [Shell.neg_neg, Shell.neg_zero] at h2; exact h2
        have h3 := two_i_cancel F hi h1
        exact e (by rw [Shell.neg_one_mul]; exact (Shell.neg_eq_of_add_eq_zero h3).symm)

/-! ### The normalised statement -/

theorem mmul_smul_left (c : R) (A B : Mat R p) (x w : Shell p) : mmul (smul c A) B x w = c * mmul A B x w := by
  unfold mmul smul; rw [← ssum_mul_left]; exact ssum_congr (fun y => CR.mul_assoc _ _ _)

theorem mmul_smul_right (c : R) (A B : Mat R p) (x w : Shell p) : mmul A (smul c B) x w = c * mmul A B x w := by
  unfold mmul smul; rw [← ssum_mul_left]; exact ssum_congr (fun y => by rw [CR.mul_left_comm])

/-- The inverse of `G`: `G · (G p⁻¹) = 1`. -/
theorem gauss_inv (F : Shell.Frame p κ g) (H : Root z p) {pinv : R} (hp : rnat p * pinv = 1) :
    gsum z (1 : Shell p) * (gsum z (1 : Shell p) * pinv) = 1 := by
  rw [← CR.mul_assoc, gauss_sq F H, hp]

/-- 42:C5 — normalised: with `F = G⁻¹ W`, `U_C = G⁻¹ V` and `U_C⁻¹ = G⁻¹ V̄`, `U_C U_C⁻¹ = I` and
`U_C D_i U_C⁻¹ = F`. -/
theorem cayley_quarter_normalised (F : Shell.Frame p κ g) (H : Root z p) {Gi : R} (hG : gsum z (1 : Shell p) * Gi = 1)
    {i h : Shell p} (hi : i * i = -1) (hh : (1 + 1) * h = 1) (x w : Shell p) :
    mmul (smul Gi (vmat z i h)) (smul Gi (vbar z i h)) x w = (imat x w : R) ∧
    mmul (smul Gi (vmat z i h)) (mmul (dmat (-i)) (smul Gi (vbar z i h))) x w = smul Gi (wmat z) x w := by
  have hGG : Gi * Gi * rnat p = 1 := by
    rw [← gauss_sq F H, CR.mul_mul_mul_comm, CR.mul_comm Gi, hG, CR.one_mul]
  refine ⟨?_, ?_⟩
  · rw [mmul_smul_left, mmul_smul_right, vmat_vbar F H hi, ← CR.mul_assoc, ← CR.mul_assoc, CR.mul_comm Gi Gi, hGG,
      CR.one_mul]
  · rw [mmul_smul_left]
    have e : ∀ y, mmul (dmat (-i)) (smul Gi (vbar z i h)) y w = Gi * mmul (dmat (-i)) (vbar z i h) y w :=
      fun y => mmul_smul_right Gi _ _ y w
    have e2 : mmul (vmat z i h) (mmul (dmat (-i)) (smul Gi (vbar z i h))) x w
        = Gi * mmul (vmat z i h) (mmul (dmat (-i)) (vbar z i h)) x w := by
      unfold mmul; rw [← ssum_mul_left]
      exact ssum_congr (fun y => by rw [show ssum (fun t => (dmat (-i) y t : R) * smul Gi (vbar z i h) t w)
        = mmul (dmat (-i)) (smul Gi (vbar z i h)) y w from rfl, e y, CR.mul_left_comm]; rfl)
    rw [e2, cayley_quarter H hi hh, ← CR.mul_assoc, ← CR.mul_assoc, CR.mul_assoc Gi Gi, CR.mul_comm Gi (gsum z 1),
      hG, CR.mul_one]
    rfl

end cayley

end Cyclo
end FRC
