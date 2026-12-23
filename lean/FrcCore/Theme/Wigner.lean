import FrcCore.Theme.CayleyPlane

/-!
# FrcCore.Theme.Wigner — the Wigner function and the covariance on the phase plane (the fractal theme)

The sixth file of the fractal theme (42-fractal, 22 December 2026). The cross Wigner function of two vectors is
`W_{f,k}(x, ξ) = Σ_y ψ(−ξ y) f(x + h y) k(x − h y)` with `h = 2⁻¹`; with `k = f̄` it is the Wigner function of `f`.
The conjugate of `A f` is `Ā f̄`, with `Ā` the kernel of conjugate entries: `W̄(x, y) = ψ(−xy)` for `W`, and
`V̄ₑ(x, y) = ψ(−i(h x² − 2xy + y²))` for `V`.

* 42:C10 — the drive squeezes the phase plane, `W_{D f, D k}(x, ξ) = W_{f,k}(b x, b⁻¹ ξ)` for `D = dmat b`
  (`wig_dmat`), and the Fourier kernel turns it by the inverse quarter turn, `W_{W f, W̄ k}(x, ξ) = p W_{f,k}(ξ, −x)`
  (`wig_fourier`);
* 42:C14 — the Cayley kernel acts by `C⁻¹ = N`: `W_{V f, V̄ₑ k}(x, ξ) = p W_{f,k}(h(x + i ξ), i x + ξ)`
  (`wig_cayley`); the Wigner function of `V δ₀` is `p` on the isotropic line `ξ = i x` and `0` off it (`wig_cayley_delta`);
* 42:C15 — after the Cayley kernel the drive turns the phase plane: `W_{V D f, V̄ₑ D k}(z) = W_{V f, V̄ₑ k}(C(b N₁ z, b⁻¹ N₂ z))`
  (`wig_rotation`), and at `b = i`, the drive's power `D_g^κ`, the map is the quarter turn `(x, ξ) ↦ (−ξ, x)`
  (`wig_quarter_turn`).

The normalised operators `U_C = G⁻¹ V`, `Ū_C = G⁻¹ V̄ₑ` and `F = G⁻¹ W` multiply each side by `G⁻² = p⁻¹`. No axioms.
-/

namespace FRC
namespace Cyclo

variable {R : Type} [CRing R] {p : Nat} [Pos p]

/-- The cross Wigner function `W_{f,k}(x, ξ) = Σ_y ψ(−ξ y) f(x + h y) k(x − h y)`. -/
def wig (z : R) (h : Shell p) (f k : Shell p → R) (x xi : Shell p) : R :=
  ssum (fun y => psi z (-(xi * y)) * (f (x + h * y) * k (x + -(h * y))))

/-- The kernel of conjugate entries of `W`: `W̄(x, y) = ψ(−xy)`. -/
def wbar (z : R) : Mat R p := fun x y => psi z (-(x * y))

/-- The kernel of conjugate entries of `V`: `V̄ₑ(x, y) = ψ(−i(h x² − 2xy + y²))`. -/
def vconj (z : R) (i h : Shell p) : Mat R p := fun x y => psi z (-i * (h * x * x + -((1 + 1) * x * y) + y * y))

/-! ## Ring identities on the shell (generated; `RE.sound`, decided by the kernel) -/

theorem four_id (h x xi y u v : Shell p) :
    (-(xi * y) + (((x + (h * y)) * u) + -((x + -(h * y)) * v))) = ((x * (u + -v)) + (((h * (u + v)) + -xi) * y)) :=
  Shell.Frame.RE.sound (Shell.Frame.look [h, x, xi, y, u, v])
    (.add (.neg (.mul (.var 2) (.var 3))) (.add (.mul (.add (.var 1) (.mul (.var 0) (.var 3))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg (.mul (.var 0) (.var 3)))) (.var 5)))))
    (.add (.mul (.var 1) (.add (.var 4) (.neg (.var 5)))) (.mul (.add (.mul (.var 0) (.add (.var 4) (.var 5))) (.neg (.var 2))) (.var 3))) (by decide +kernel)

theorem four_beta (h xi u v : Shell p) :
    ((1 + 1) * ((h * (u + v)) + -xi)) = (((u + v) + -((1 + 1) * xi)) + ((((1 + 1) * h) + -(1)) * (u + v))) :=
  Shell.Frame.RE.sound (Shell.Frame.look [h, xi, u, v])
    (.mul (.add .one .one) (.add (.mul (.var 0) (.add (.var 2) (.var 3))) (.neg (.var 1))))
    (.add (.add (.add (.var 2) (.var 3)) (.neg (.mul (.add .one .one) (.var 1)))) (.mul (.add (.mul (.add .one .one) (.var 0)) (.neg .one)) (.add (.var 2) (.var 3)))) (by decide +kernel)

theorem four_v (h xi t : Shell p) :
    (((1 + 1) * xi) + -(xi + (h * t))) = (xi + -(h * t)) :=
  Shell.Frame.RE.sound (Shell.Frame.look [h, xi, t])
    (.add (.mul (.add .one .one) (.var 1)) (.neg (.add (.var 1) (.mul (.var 0) (.var 2)))))
    (.add (.var 1) (.neg (.mul (.var 0) (.var 2)))) (by decide +kernel)

theorem four_exp (h x xi t : Shell p) :
    (x * ((xi + (h * t)) + -(((1 + 1) * xi) + -(xi + (h * t))))) = (-(-x * t) + ((((1 + 1) * h) + -(1)) * (x * t))) :=
  Shell.Frame.RE.sound (Shell.Frame.look [h, x, xi, t])
    (.mul (.var 1) (.add (.add (.var 2) (.mul (.var 0) (.var 3))) (.neg (.add (.mul (.add .one .one) (.var 2)) (.neg (.add (.var 2) (.mul (.var 0) (.var 3))))))))
    (.add (.neg (.mul (.neg (.var 1)) (.var 3))) (.mul (.add (.mul (.add .one .one) (.var 0)) (.neg .one)) (.mul (.var 1) (.var 3)))) (by decide +kernel)

theorem cw_id (i h x xi y u v : Shell p) :
    (-(xi * y) + ((i * ((((h * (x + (h * y))) * (x + (h * y))) + -(((1 + 1) * (x + (h * y))) * u)) + (u * u))) + (-i * ((((h * (x + -(h * y))) * (x + -(h * y))) + -(((1 + 1) * (x + -(h * y))) * v)) + (v * v))))) = (((((((1 + 1) * i) * x) * (v + -u)) + (i * ((u * u) + -(v * v)))) + ((((i * x) + -(i * (u + v))) + -xi) * y)) + ((((1 + 1) * h) + -(1)) * ((((((((1 + 1) * i) * h) * x) * y) + ((i * x) * y)) + -((i * y) * u)) + -((i * y) * v)))) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i, h, x, xi, y, u, v])
    (.add (.neg (.mul (.var 3) (.var 4))) (.add (.mul (.var 0) (.add (.add (.mul (.mul (.var 1) (.add (.var 2) (.mul (.var 1) (.var 4)))) (.add (.var 2) (.mul (.var 1) (.var 4)))) (.neg (.mul (.mul (.add .one .one) (.add (.var 2) (.mul (.var 1) (.var 4)))) (.var 5)))) (.mul (.var 5) (.var 5)))) (.mul (.neg (.var 0)) (.add (.add (.mul (.mul (.var 1) (.add (.var 2) (.neg (.mul (.var 1) (.var 4))))) (.add (.var 2) (.neg (.mul (.var 1) (.var 4))))) (.neg (.mul (.mul (.add .one .one) (.add (.var 2) (.neg (.mul (.var 1) (.var 4))))) (.var 6)))) (.mul (.var 6) (.var 6))))))
    (.add (.add (.add (.mul (.mul (.mul (.add .one .one) (.var 0)) (.var 2)) (.add (.var 6) (.neg (.var 5)))) (.mul (.var 0) (.add (.mul (.var 5) (.var 5)) (.neg (.mul (.var 6) (.var 6)))))) (.mul (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 0) (.add (.var 5) (.var 6))))) (.neg (.var 3))) (.var 4))) (.mul (.add (.mul (.add .one .one) (.var 1)) (.neg .one)) (.add (.add (.add (.mul (.mul (.mul (.mul (.add .one .one) (.var 0)) (.var 1)) (.var 2)) (.var 4)) (.mul (.mul (.var 0) (.var 2)) (.var 4))) (.neg (.mul (.mul (.var 0) (.var 4)) (.var 5)))) (.neg (.mul (.mul (.var 0) (.var 4)) (.var 6)))))) (by decide +kernel)

theorem cw_beta (i x xi u v : Shell p) :
    (-i * (((i * x) + -(i * (u + v))) + -xi)) = ((((x + (i * xi)) + -u) + -v) + (((i * i) + 1) * ((-x + u) + v))) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i, x, xi, u, v])
    (.mul (.neg (.var 0)) (.add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.add (.var 3) (.var 4))))) (.neg (.var 2))))
    (.add (.add (.add (.add (.var 1) (.mul (.var 0) (.var 2))) (.neg (.var 3))) (.neg (.var 4))) (.mul (.add (.mul (.var 0) (.var 0)) .one) (.add (.add (.neg (.var 1)) (.var 3)) (.var 4)))) (by decide +kernel)

theorem cw_gamma (i x xi u v : Shell p) :
    (i * (((x + (i * xi)) + -u) + -v)) = ((((i * x) + -(i * (u + v))) + -xi) + (((i * i) + 1) * xi)) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i, x, xi, u, v])
    (.mul (.var 0) (.add (.add (.add (.var 1) (.mul (.var 0) (.var 2))) (.neg (.var 3))) (.neg (.var 4))))
    (.add (.add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.add (.var 3) (.var 4))))) (.neg (.var 2))) (.mul (.add (.mul (.var 0) (.var 0)) .one) (.var 2))) (by decide +kernel)

theorem cw_v (i h x xi t : Shell p) :
    ((x + (i * xi)) + -((h * (x + (i * xi))) + (h * t))) = (((h * (x + (i * xi))) + -(h * t)) + ((((1 + 1) * h) + -(1)) * (-(i * xi) + -x))) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i, h, x, xi, t])
    (.add (.add (.var 2) (.mul (.var 0) (.var 3))) (.neg (.add (.mul (.var 1) (.add (.var 2) (.mul (.var 0) (.var 3)))) (.mul (.var 1) (.var 4)))))
    (.add (.add (.mul (.var 1) (.add (.var 2) (.mul (.var 0) (.var 3)))) (.neg (.mul (.var 1) (.var 4)))) (.mul (.add (.mul (.add .one .one) (.var 1)) (.neg .one)) (.add (.neg (.mul (.var 0) (.var 3))) (.neg (.var 2))))) (by decide +kernel)

theorem cw_exp (i h x xi t : Shell p) :
    (((((1 + 1) * i) * x) * (((h * (x + (i * xi))) + -(h * t)) + -((h * (x + (i * xi))) + (h * t)))) + (i * ((((h * (x + (i * xi))) + (h * t)) * ((h * (x + (i * xi))) + (h * t))) + -(((h * (x + (i * xi))) + -(h * t)) * ((h * (x + (i * xi))) + -(h * t)))))) = ((-(((i * x) + xi) * t) + (((i * i) + 1) * (((((1 + 1 + 1 + 1) * h) * h) * xi) * t))) + ((((1 + 1) * h) + -(1)) * ((((((((1 + 1) * i) * h) * x) * t) + -((i * x) * t)) + -((((1 + 1) * h) * xi) * t)) + -(xi * t)))) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i, h, x, xi, t])
    (.add (.mul (.mul (.mul (.add .one .one) (.var 0)) (.var 2)) (.add (.add (.mul (.var 1) (.add (.var 2) (.mul (.var 0) (.var 3)))) (.neg (.mul (.var 1) (.var 4)))) (.neg (.add (.mul (.var 1) (.add (.var 2) (.mul (.var 0) (.var 3)))) (.mul (.var 1) (.var 4)))))) (.mul (.var 0) (.add (.mul (.add (.mul (.var 1) (.add (.var 2) (.mul (.var 0) (.var 3)))) (.mul (.var 1) (.var 4))) (.add (.mul (.var 1) (.add (.var 2) (.mul (.var 0) (.var 3)))) (.mul (.var 1) (.var 4)))) (.neg (.mul (.add (.mul (.var 1) (.add (.var 2) (.mul (.var 0) (.var 3)))) (.neg (.mul (.var 1) (.var 4)))) (.add (.mul (.var 1) (.add (.var 2) (.mul (.var 0) (.var 3)))) (.neg (.mul (.var 1) (.var 4)))))))))
    (.add (.add (.neg (.mul (.add (.mul (.var 0) (.var 2)) (.var 3)) (.var 4))) (.mul (.add (.mul (.var 0) (.var 0)) .one) (.mul (.mul (.mul (.mul (.add (.add (.add .one .one) .one) .one) (.var 1)) (.var 1)) (.var 3)) (.var 4)))) (.mul (.add (.mul (.add .one .one) (.var 1)) (.neg .one)) (.add (.add (.add (.mul (.mul (.mul (.mul (.add .one .one) (.var 0)) (.var 1)) (.var 2)) (.var 4)) (.neg (.mul (.mul (.var 0) (.var 2)) (.var 4)))) (.neg (.mul (.mul (.mul (.add .one .one) (.var 1)) (.var 3)) (.var 4)))) (.neg (.mul (.var 3) (.var 4)))))) (by decide +kernel)

theorem cw_delta (i x xi : Shell p) :
    (i * (x + (i * xi))) = (((i * x) + -xi) + (((i * i) + 1) * xi)) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i, x, xi])
    (.mul (.var 0) (.add (.var 1) (.mul (.var 0) (.var 2))))
    (.add (.add (.mul (.var 0) (.var 1)) (.neg (.var 2))) (.mul (.add (.mul (.var 0) (.var 0)) .one) (.var 2))) (by decide +kernel)

theorem quarter_x (i h x xi : Shell p) :
    ((i * ((h * x) + ((i * h) * xi))) + -((i * h) * (-i * ((i * x) + xi)))) = ((-xi + (((i * i) + 1) * (((i * h) * x) + (((1 + 1) * h) * xi)))) + ((((1 + 1) * h) + -(1)) * -xi)) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i, h, x, xi])
    (.add (.mul (.var 0) (.add (.mul (.var 1) (.var 2)) (.mul (.mul (.var 0) (.var 1)) (.var 3)))) (.neg (.mul (.mul (.var 0) (.var 1)) (.mul (.neg (.var 0)) (.add (.mul (.var 0) (.var 2)) (.var 3))))))
    (.add (.add (.neg (.var 3)) (.mul (.add (.mul (.var 0) (.var 0)) .one) (.add (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.mul (.add .one .one) (.var 1)) (.var 3))))) (.mul (.add (.mul (.add .one .one) (.var 1)) (.neg .one)) (.neg (.var 3)))) (by decide +kernel)

theorem quarter_xi (i h x xi : Shell p) :
    ((-i * (i * ((h * x) + ((i * h) * xi)))) + (h * (-i * ((i * x) + xi)))) = ((x + (((i * i) + 1) * (-((i * h) * xi) + -(((1 + 1) * h) * x)))) + ((((1 + 1) * h) + -(1)) * x)) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i, h, x, xi])
    (.add (.mul (.neg (.var 0)) (.mul (.var 0) (.add (.mul (.var 1) (.var 2)) (.mul (.mul (.var 0) (.var 1)) (.var 3))))) (.mul (.var 1) (.mul (.neg (.var 0)) (.add (.mul (.var 0) (.var 2)) (.var 3)))))
    (.add (.add (.var 2) (.mul (.add (.mul (.var 0) (.var 0)) .one) (.add (.neg (.mul (.mul (.var 0) (.var 1)) (.var 3))) (.neg (.mul (.mul (.add .one .one) (.var 1)) (.var 2)))))) (.mul (.add (.mul (.add .one .one) (.var 1)) (.neg .one)) (.var 2))) (by decide +kernel)


theorem four_solve (h xi u v : Shell p) :
    v = (((((1 + 1) * xi) + -u) + ((1 + 1) * ((h * (u + v)) + -xi))) + -((((1 + 1) * h) + -(1)) * (u + v))) :=
  Shell.Frame.RE.sound (Shell.Frame.look [h, xi, u, v])
    (.var 3)
    (.add (.add (.add (.mul (.add .one .one) (.var 1)) (.neg (.var 2))) (.mul (.add .one .one) (.add (.mul (.var 0) (.add (.var 2) (.var 3))) (.neg (.var 1))))) (.neg (.mul (.add (.mul (.add .one .one) (.var 0)) (.neg .one)) (.add (.var 2) (.var 3))))) (by decide +kernel)

theorem four_back (h xi u : Shell p) :
    ((h * (u + (((1 + 1) * xi) + -u))) + -xi) = (0 + ((((1 + 1) * h) + -(1)) * xi)) :=
  Shell.Frame.RE.sound (Shell.Frame.look [h, xi, u])
    (.add (.mul (.var 0) (.add (.var 2) (.add (.mul (.add .one .one) (.var 1)) (.neg (.var 2))))) (.neg (.var 1)))
    (.add .zero (.mul (.add (.mul (.add .one .one) (.var 0)) (.neg .one)) (.var 1))) (by decide +kernel)

theorem dd_id (a h y : Shell p) :
    ((a + (h * y)) + -(a + -(h * y))) = ((1 + 1) * (h * y)) :=
  Shell.Frame.RE.sound (Shell.Frame.look [a, h, y])
    (.add (.add (.var 0) (.mul (.var 1) (.var 2))) (.neg (.add (.var 0) (.neg (.mul (.var 1) (.var 2))))))
    (.mul (.add .one .one) (.mul (.var 1) (.var 2))) (by decide +kernel)


/-! ## The expansion -/

/-- `W_{A f, B k}(x, ξ) = Σ_u Σ_v f(u) k(v) Σ_y ψ(−ξ y) A(x + h y, u) B(x − h y, v)`. -/
theorem wig_expand (z : R) (h : Shell p) (A B : Mat R p) (f k : Shell p → R) (x xi : Shell p) :
    wig z h (mact A f) (mact B k) x xi
      = ssum (fun u => ssum (fun v => f u * k v *
          ssum (fun y => psi z (-(xi * y)) * (A (x + h * y) u * B (x + -(h * y)) v)))) := by
  unfold wig mact
  have e1 : ∀ y : Shell p, psi z (-(xi * y)) * (ssum (fun u => A (x + h * y) u * f u) * ssum (fun v => B (x + -(h * y)) v * k v))
      = ssum (fun u => ssum (fun v => psi z (-(xi * y)) * ((A (x + h * y) u * f u) * (B (x + -(h * y)) v * k v)))) := by
    intro y
    rw [ssum_mul_ssum, ← ssum_mul_left]
    exact ssum_congr (fun u => by rw [← ssum_mul_left])
  rw [ssum_congr e1, ssum_swap]
  refine ssum_congr (fun u => ?_)
  rw [ssum_swap]
  refine ssum_congr (fun v => ?_)
  rw [← ssum_mul_left]
  refine ssum_congr (fun y => ?_)
  calc psi z (-(xi * y)) * ((A (x + h * y) u * f u) * (B (x + -(h * y)) v * k v))
      = psi z (-(xi * y)) * ((A (x + h * y) u * B (x + -(h * y)) v) * (f u * k v)) := by rw [CR.mul_mul_mul_comm]
    _ = f u * k v * (psi z (-(xi * y)) * (A (x + h * y) u * B (x + -(h * y)) v)) := by
        rw [← CR.mul_assoc, CR.mul_comm]

/-- Orthogonality in the last sum, with a linear exponent. -/
theorem sum_beta {z : R} (H : Root z p) (E β : Shell p) :
    ssum (fun y : Shell p => psi z (E + β * y)) = psi z E * (if β = 0 then rnat p else 0) := by
  rw [sum_lin H.pow_p, orth_sum H]

/-! ## 42:C10 -/

section c10
variable {z : R}

/-- 42:C10 — the drive squeezes the phase plane: `W_{D f, D k}(x, ξ) = W_{f,k}(b x, b' ξ)` for `D = dmat b`, `b b' = 1`. -/
theorem wig_dmat (h : Shell p) {b b' : Shell p} (hb : b * b' = 1) (f k : Shell p → R) (x xi : Shell p) :
    wig z h (mact (dmat b) f) (mact (dmat b) k) x xi = wig z h f k (b * x) (b' * xi) := by
  unfold wig
  rw [← ssum_bij (fun y => b' * y) (fun y => b * y)
    (fun y => by rw [← Shell.mul_assoc, hb, Shell.one_mul])
    (fun y => by rw [← Shell.mul_assoc, Shell.mul_comm b' b, hb, Shell.one_mul])
    (fun y => psi z (-(xi * y)) * (mact (dmat b) f (x + h * y) * mact (dmat b) k (x + -(h * y))))]
  refine ssum_congr (fun y => ?_)
  rw [mact_dmat, mact_dmat]
  have e1 : xi * (b' * y) = b' * xi * y := by rw [← Shell.mul_assoc, Shell.mul_comm xi b']
  have e2 : b * (h * (b' * y)) = h * y := by
    rw [Shell.mul_left_comm, ← Shell.mul_assoc b, hb, Shell.one_mul]
  have e3 : b * (x + h * (b' * y)) = b * x + h * y := by rw [Shell.left_distrib, e2]
  have e4 : b * (x + -(h * (b' * y))) = b * x + -(h * y) := by rw [Shell.left_distrib, ← Shell.mul_neg, e2]
  rw [e1, e3, e4]

/-- 42:C10 — the Fourier kernel turns the phase plane by the inverse quarter turn: `W_{W f, W̄ k}(x, ξ) = p W_{f,k}(ξ, −x)`. -/
theorem wig_fourier {κ : Nat} {g : Shell p} (F : Shell.Frame p κ g) (H : Root z p) {h : Shell p} (hh : (1 + 1) * h = 1)
    (f k : Shell p → R) (x xi : Shell p) :
    wig z h (mact (wmat z) f) (mact (wbar z) k) x xi = rnat p * wig z h f k xi (-x) := by
  have hh' : (1 + 1) * h + -(1 : Shell p) = 0 := by rw [hh, Shell.add_neg]
  rw [wig_expand]
  -- the inner sum: orthogonality in y
  have e1 : ∀ u v : Shell p, f u * k v * ssum (fun y => psi z (-(xi * y)) * (wmat z (x + h * y) u * wbar z (x + -(h * y)) v))
      = ind v ((1 + 1) * xi + -u) * (rnat p * (f u * k v * psi z (x * (u + -v)))) := by
    intro u v
    have hy : ∀ y : Shell p, psi z (-(xi * y)) * (wmat z (x + h * y) u * wbar z (x + -(h * y)) v)
        = psi z (x * (u + -v) + (h * (u + v) + -xi) * y) := by
      intro y; unfold wmat wbar; rw [← psi_add H.pow_p, ← psi_add H.pow_p, four_id]
    rw [ssum_congr hy, sum_beta H]
    unfold ind
    exact match decEq (h * (u + v) + -xi) 0 with
      | isTrue e => by
          have ev : v = (1 + 1) * xi + -u := by
            rw [four_solve h xi u v, e, hh', Shell.mul_zero, Shell.zero_mul, Shell.neg_zero, Shell.add_zero,
              Shell.add_zero]
          rw [ite_eq_left e, ite_eq_left ev, CR.one_mul, CR.mul_comm (psi z (x * (u + -v))), CR.mul_left_comm]
      | isFalse e => by
          rw [ite_eq_right e, CR.mul_zero, CR.mul_zero, ite_eq_right, CR.zero_mul]
          intro ev
          apply e
          rw [ev, red1 (four_back h xi u) hh']
  rw [ssum_congr (fun u => ssum_congr (fun v => e1 u v))]
  rw [ssum_congr (fun u => ssum_single ((1 + 1) * xi + -u)
    (fun v => rnat p * (f u * k v * psi z (x * (u + -v)))))]
  rw [ssum_mul_left]
  congr 1
  unfold wig
  rw [← ssum_bij (fun t => xi + h * t) (fun u => (1 + 1) * (u + -xi))
    (fun t => by
      rw [Shell.add_comm xi, Shell.add_assoc, Shell.add_neg, Shell.add_zero, ← Shell.mul_assoc, hh, Shell.one_mul])
    (fun u => by
      rw [← Shell.mul_assoc, Shell.mul_comm h, hh, Shell.one_mul, Shell.add_comm, Shell.add_assoc, Shell.neg_add,
        Shell.add_zero])
    (fun u => f u * k ((1 + 1) * xi + -u) * psi z (x * (u + -((1 + 1) * xi + -u))))]
  refine ssum_congr (fun t => ?_)
  rw [red1 (four_exp h x xi t) hh', four_v, CR.mul_comm]

end c10

/-! ## 42:C14 and 42:C15 -/

section c14
variable {z : R}

/-- 42:C14 — the Cayley kernel acts on the phase plane by `C⁻¹`: `W_{V f, V̄ₑ k}(x, ξ) = p W_{f,k}(h(x + i ξ), i x + ξ)`. -/
theorem wig_cayley {κ : Nat} {g : Shell p} (F : Shell.Frame p κ g) (H : Root z p) {i h : Shell p} (hi : i * i = -1)
    (hh : (1 + 1) * h = 1) (f k : Shell p → R) (x xi : Shell p) :
    wig z h (mact (vmat z i h) f) (mact (vconj z i h) k) x xi = rnat p * wig z h f k (h * (x + i * xi)) (i * x + xi) := by
  have hi' : i * i + 1 = 0 := by rw [hi, Shell.neg_add]
  have hh' : (1 + 1) * h + -(1 : Shell p) = 0 := by rw [hh, Shell.add_neg]
  rw [wig_expand]
  have e1 : ∀ u v : Shell p, f u * k v * ssum (fun y => psi z (-(xi * y)) * (vmat z i h (x + h * y) u * vconj z i h (x + -(h * y)) v))
      = ind v (x + i * xi + -u) * (rnat p * (f u * k v * psi z ((1 + 1) * i * x * (v + -u) + i * (u * u + -(v * v))))) := by
    intro u v
    have hy : ∀ y : Shell p, psi z (-(xi * y)) * (vmat z i h (x + h * y) u * vconj z i h (x + -(h * y)) v)
        = psi z (((1 + 1) * i * x * (v + -u) + i * (u * u + -(v * v))) + (i * x + -(i * (u + v)) + -xi) * y) := by
      intro y; unfold vmat vconj; rw [← psi_add H.pow_p, ← psi_add H.pow_p, red1 (cw_id i h x xi y u v) hh']
    rw [ssum_congr hy, sum_beta H]
    unfold ind
    exact match decEq (i * x + -(i * (u + v)) + -xi) 0 with
      | isTrue e => by
          have ev : v = x + i * xi + -u := by
            have e2 := red1 (cw_beta i x xi u v) hi'
            rw [e, Shell.mul_zero] at e2
            exact (sub_eq_zero_iff e2.symm).symm
          rw [ite_eq_left e, ite_eq_left ev, CR.one_mul, CR.mul_comm (psi z _), CR.mul_left_comm]
      | isFalse e => by
          rw [ite_eq_right e, CR.mul_zero, CR.mul_zero, ite_eq_right, CR.zero_mul]
          intro ev
          apply e
          rw [← red1 (cw_gamma i x xi u v) hi', ev, Shell.add_neg, Shell.mul_zero]
  rw [ssum_congr (fun u => ssum_congr (fun v => e1 u v))]
  rw [ssum_congr (fun u => ssum_single (x + i * xi + -u)
    (fun v => rnat p * (f u * k v * psi z ((1 + 1) * i * x * (v + -u) + i * (u * u + -(v * v))))))]
  rw [ssum_mul_left]
  congr 1
  unfold wig
  -- u = m + h t with m = h(x + i ξ)
  rw [← ssum_bij (fun t => h * (x + i * xi) + h * t) (fun u => (1 + 1) * (u + -(h * (x + i * xi))))
    (fun t => by
      rw [Shell.add_comm (h * (x + i * xi)), Shell.add_assoc, Shell.add_neg, Shell.add_zero, ← Shell.mul_assoc, hh,
        Shell.one_mul])
    (fun u => by
      rw [← Shell.mul_assoc, Shell.mul_comm h (1 + 1), hh, Shell.one_mul, Shell.add_comm, Shell.add_assoc, Shell.neg_add,
        Shell.add_zero])
    (fun u => f u * k (x + i * xi + -u) *
      psi z ((1 + 1) * i * x * ((x + i * xi + -u) + -u) + i * (u * u + -((x + i * xi + -u) * (x + i * xi + -u)))))]
  refine ssum_congr (fun t => ?_)
  rw [red1 (cw_v i h x xi t) hh', red2 (cw_exp i h x xi t) hi' hh', CR.mul_comm]

/-- 42:C14 — the Wigner function of `V δ₀` is `p` on the isotropic line `ξ = i x` and `0` off it. -/
theorem wig_cayley_delta {κ : Nat} {g : Shell p} (F : Shell.Frame p κ g) (H : Root z p) {i h : Shell p}
    (hi : i * i = -1) (hh : (1 + 1) * h = 1) (x xi : Shell p) :
    wig z h (mact (vmat z i h) (fun y => ind y 0)) (mact (vconj z i h) (fun y => ind y 0)) x xi
      = rnat p * ind xi (i * x) := by
  have hi' : i * i + 1 = 0 := by rw [hi, Shell.neg_add]
  rw [wig_cayley F H hi hh]
  congr 1
  unfold wig
  -- W_{δ₀,δ₀}(a, c) = [a = 0]
  have hd : ∀ a c : Shell p, ssum (fun y : Shell p => psi z (-(c * y)) * ((ind (a + h * y) 0 : R) * ind (a + -(h * y)) 0))
      = ind a 0 := by
    intro a c
    have hy : ∀ y : Shell p, psi z (-(c * y)) * ((ind (a + h * y) 0 : R) * ind (a + -(h * y)) 0) = ind y 0 * ind a 0 := by
      intro y
      unfold ind
      exact match decEq y 0 with
        | isTrue ey => by
            have e0 : -(c * y) = 0 := by rw [ey, Shell.mul_zero, Shell.neg_zero]
            have e1 : a + h * y = a := by rw [ey, Shell.mul_zero, Shell.add_zero]
            have e2 : a + -(h * y) = a := by rw [ey, Shell.mul_zero, Shell.neg_zero, Shell.add_zero]
            rw [e0, e1, e2, ite_eq_left ey, psi_zero, CR.one_mul, CR.one_mul]
            exact match decEq a 0 with
              | isTrue ea => by rw [ite_eq_left ea, CR.one_mul]
              | isFalse ea => by rw [ite_eq_right ea, CR.zero_mul]
        | isFalse ey => by
            rw [ite_eq_right ey, CR.zero_mul]
            exact match decEq (a + h * y) 0 with
              | isFalse e1 => by rw [ite_eq_right e1, CR.zero_mul, CR.mul_zero]
              | isTrue e1 => match decEq (a + -(h * y)) 0 with
                | isFalse e2 => by rw [ite_eq_right e2, CR.mul_zero, CR.mul_zero]
                | isTrue e2 => absurd (by
                    have e3 := dd_id a h y
                    rw [e1, e2, Shell.neg_zero, Shell.add_zero, ← Shell.mul_assoc, hh, Shell.one_mul] at e3
                    exact e3.symm) ey
    rw [ssum_congr hy]
    exact ssum_single (0 : Shell p) (fun _ => (ind a 0 : R))
  rw [hd]
  unfold ind
  -- h(x + i ξ) = 0 ⟺ ξ = i x
  exact match decEq xi (i * x) with
    | isTrue e => by
        have e2 : h * (x + i * xi) = 0 := by
          rw [e, ← Shell.mul_assoc, hi, Shell.neg_one_mul, Shell.add_neg, Shell.mul_zero]
        rw [ite_eq_left e2, ite_eq_left e]
    | isFalse e => by
        rw [ite_eq_right e, ite_eq_right]
        intro e2
        apply e
        have e3 : x + i * xi = 0 := by
          have e4 : (1 + 1) * (h * (x + i * xi)) = 0 := by rw [e2, Shell.mul_zero]
          rw [← Shell.mul_assoc, hh, Shell.one_mul] at e4; exact e4
        have e5 := red1 (cw_delta i x xi) hi'
        rw [e3, Shell.mul_zero] at e5
        exact (sub_eq_zero_iff e5.symm).symm

/-- 42:C15 — after the Cayley kernel the drive turns the phase plane: for `D = dmat b`, `b b' = 1`,
`W_{V D f, V̄ₑ D k}(x, ξ) = W_{V f, V̄ₑ k}(C(b N₁, b' N₂))` with `N = C⁻¹`. -/
theorem wig_rotation {κ : Nat} {g : Shell p} (F : Shell.Frame p κ g) (H : Root z p) {i h : Shell p} (hi : i * i = -1)
    (hh : (1 + 1) * h = 1) {b b' : Shell p} (hb : b * b' = 1) (f k : Shell p → R) (x xi : Shell p) :
    let a := b * (h * x + i * h * xi)
    let c := b' * (i * x + xi)
    wig z h (mact (vmat z i h) (mact (dmat b) f)) (mact (vconj z i h) (mact (dmat b) k)) x xi
      = wig z h (mact (vmat z i h) f) (mact (vconj z i h) k) (a + -(i * h * c)) (-i * a + h * c) := by
  intro a c
  have hN := cayley_inverse hi hh a c
  rw [wig_cayley F H hi hh (mact (dmat b) f) (mact (dmat b) k), wig_dmat h hb, wig_cayley F H hi hh f k]
  have e1 : b * (h * (x + i * xi)) = a := by
    show _ = b * (h * x + i * h * xi)
    rw [Shell.left_distrib h, ← Shell.mul_assoc h i, Shell.mul_comm h i]
  have e2 : h * ((a + -(i * h * c)) + i * (-i * a + h * c)) = a := by
    rw [Shell.left_distrib h, ← Shell.mul_assoc h i, Shell.mul_comm h i]; exact hN.1
  rw [e1, e2, hN.2.1]

/-- 42:C15 — at `b = i`, the drive's power `D_g^κ = dmat i`, the map `C(b N₁, b' N₂)` is the quarter turn `(−ξ, x)`. -/
theorem wig_quarter_turn {i h : Shell p} (hi : i * i = -1) (hh : (1 + 1) * h = 1) (x xi : Shell p) :
    i * (h * x + i * h * xi) + -(i * h * (-i * (i * x + xi))) = -xi ∧
    -i * (i * (h * x + i * h * xi)) + h * (-i * (i * x + xi)) = x := by
  have hi' : i * i + 1 = 0 := by rw [hi, Shell.neg_add]
  have hh' : (1 + 1) * h + -(1 : Shell p) = 0 := by rw [hh, Shell.add_neg]
  exact ⟨red2 (quarter_x i h x xi) hi' hh', red2 (quarter_xi i h x xi) hi' hh'⟩

end c14

end Cyclo
end FRC
