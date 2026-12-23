import FrcCore.Theme.Weil
import FrcCore.Theme.Field

/-!
# FrcCore.Theme.CayleyPlane — the Cayley element on the plane, the register's quarter turn, the control (the fractal theme)

The fifth file of the fractal theme (42-fractal, 22 December 2026). With `h = 2⁻¹` and a square root `i` of `−1`, the
Cayley element `C = [[1, (2i)⁻¹], [−i, 2⁻¹]]` acts on the plane by `C(x, ξ) = (x − i h ξ, −i x + h ξ)`, its inverse by
`N(x, ξ) = (h x + i h ξ, i x + ξ)` (`cayley_inverse`), and `C diag(z, z⁻¹) C⁻¹` is the rotation with `c = h(z + z⁻¹)`
and `d = (z − z⁻¹)/(2i) = −i h (z − z⁻¹)`, with `c² + d² = 1`; every rotation arises, from `z = c + i d` (row 42:C4,
`cayley_rotation`, `rotation_onto`). The register's quarter turn: `i(a + b i) = −b + a i`, so after `κ` chronons the
value at the residue `a + b i` is the chronon-0 value at `−b + a i` (42:C12, `register_quarter_turn`). The control: on
a prime shell `p = 4m + 3` the residue `−1` is not a square, and `x² + y² = 0` only at the origin (42:E5,
`no_isotropic_line`). No axioms.
-/

namespace FRC
namespace Cyclo

variable {R : Type} [CRing R] {p : Nat} [Pos p]

/-! ## Ring identities on the shell (generated; `RE.sound`, decided by the kernel) -/

theorem nc_x (i h x xi : Shell p) :
    ((h * (x + -((i * h) * xi))) + ((i * h) * ((-i * x) + (h * xi)))) = ((x + (((i * i) + 1) * -(h * x))) + ((((1 + 1) * h) + -(1)) * x)) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i, h, x, xi])
    (.add (.mul (.var 1) (.add (.var 2) (.neg (.mul (.mul (.var 0) (.var 1)) (.var 3))))) (.mul (.mul (.var 0) (.var 1)) (.add (.mul (.neg (.var 0)) (.var 2)) (.mul (.var 1) (.var 3)))))
    (.add (.add (.var 2) (.mul (.add (.mul (.var 0) (.var 0)) .one) (.neg (.mul (.var 1) (.var 2))))) (.mul (.add (.mul (.add .one .one) (.var 1)) (.neg .one)) (.var 2))) (by decide +kernel)

theorem nc_xi (i h x xi : Shell p) :
    ((i * (x + -((i * h) * xi))) + ((-i * x) + (h * xi))) = ((xi + (((i * i) + 1) * -(h * xi))) + ((((1 + 1) * h) + -(1)) * xi)) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i, h, x, xi])
    (.add (.mul (.var 0) (.add (.var 2) (.neg (.mul (.mul (.var 0) (.var 1)) (.var 3))))) (.add (.mul (.neg (.var 0)) (.var 2)) (.mul (.var 1) (.var 3))))
    (.add (.add (.var 3) (.mul (.add (.mul (.var 0) (.var 0)) .one) (.neg (.mul (.var 1) (.var 3))))) (.mul (.add (.mul (.add .one .one) (.var 1)) (.neg .one)) (.var 3))) (by decide +kernel)

theorem cn_x (i h x xi : Shell p) :
    (((h * x) + ((i * h) * xi)) + -((i * h) * ((i * x) + xi))) = ((x + (((i * i) + 1) * -(h * x))) + ((((1 + 1) * h) + -(1)) * x)) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i, h, x, xi])
    (.add (.add (.mul (.var 1) (.var 2)) (.mul (.mul (.var 0) (.var 1)) (.var 3))) (.neg (.mul (.mul (.var 0) (.var 1)) (.add (.mul (.var 0) (.var 2)) (.var 3)))))
    (.add (.add (.var 2) (.mul (.add (.mul (.var 0) (.var 0)) .one) (.neg (.mul (.var 1) (.var 2))))) (.mul (.add (.mul (.add .one .one) (.var 1)) (.neg .one)) (.var 2))) (by decide +kernel)

theorem cn_xi (i h x xi : Shell p) :
    ((-i * ((h * x) + ((i * h) * xi))) + (h * ((i * x) + xi))) = ((xi + (((i * i) + 1) * -(h * xi))) + ((((1 + 1) * h) + -(1)) * xi)) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i, h, x, xi])
    (.add (.mul (.neg (.var 0)) (.add (.mul (.var 1) (.var 2)) (.mul (.mul (.var 0) (.var 1)) (.var 3)))) (.mul (.var 1) (.add (.mul (.var 0) (.var 2)) (.var 3))))
    (.add (.add (.var 3) (.mul (.add (.mul (.var 0) (.var 0)) .one) (.neg (.mul (.var 1) (.var 3))))) (.mul (.add (.mul (.add .one .one) (.var 1)) (.neg .one)) (.var 3))) (by decide +kernel)

theorem rot_x (i h z w x xi : Shell p) :
    ((z * ((h * x) + ((i * h) * xi))) + -((i * h) * (w * ((i * x) + xi)))) = ((((h * (z + w)) * x) + -(-((i * h) * (z + -w)) * xi)) + (((i * i) + 1) * -((h * w) * x))) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i, h, z, w, x, xi])
    (.add (.mul (.var 2) (.add (.mul (.var 1) (.var 4)) (.mul (.mul (.var 0) (.var 1)) (.var 5)))) (.neg (.mul (.mul (.var 0) (.var 1)) (.mul (.var 3) (.add (.mul (.var 0) (.var 4)) (.var 5))))))
    (.add (.add (.mul (.mul (.var 1) (.add (.var 2) (.var 3))) (.var 4)) (.neg (.mul (.neg (.mul (.mul (.var 0) (.var 1)) (.add (.var 2) (.neg (.var 3))))) (.var 5)))) (.mul (.add (.mul (.var 0) (.var 0)) .one) (.neg (.mul (.mul (.var 1) (.var 3)) (.var 4))))) (by decide +kernel)

theorem rot_xi (i h z w x xi : Shell p) :
    ((-i * (z * ((h * x) + ((i * h) * xi)))) + (h * (w * ((i * x) + xi)))) = (((-((i * h) * (z + -w)) * x) + ((h * (z + w)) * xi)) + (((i * i) + 1) * -((h * z) * xi))) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i, h, z, w, x, xi])
    (.add (.mul (.neg (.var 0)) (.mul (.var 2) (.add (.mul (.var 1) (.var 4)) (.mul (.mul (.var 0) (.var 1)) (.var 5))))) (.mul (.var 1) (.mul (.var 3) (.add (.mul (.var 0) (.var 4)) (.var 5)))))
    (.add (.add (.mul (.neg (.mul (.mul (.var 0) (.var 1)) (.add (.var 2) (.neg (.var 3))))) (.var 4)) (.mul (.mul (.var 1) (.add (.var 2) (.var 3))) (.var 5))) (.mul (.add (.mul (.var 0) (.var 0)) .one) (.neg (.mul (.mul (.var 1) (.var 2)) (.var 5))))) (by decide +kernel)

theorem circ_id (i h z w : Shell p) :
    (((h * (z + w)) * (h * (z + w))) + (-((i * h) * (z + -w)) * -((i * h) * (z + -w)))) = (((((1 + 1 + 1 + 1) * h) * h) * (z * w)) + (((i * i) + 1) * (((((h * h) * z) * z) + -(((((1 + 1) * h) * h) * z) * w)) + (((h * h) * w) * w)))) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i, h, z, w])
    (.add (.mul (.mul (.var 1) (.add (.var 2) (.var 3))) (.mul (.var 1) (.add (.var 2) (.var 3)))) (.mul (.neg (.mul (.mul (.var 0) (.var 1)) (.add (.var 2) (.neg (.var 3))))) (.neg (.mul (.mul (.var 0) (.var 1)) (.add (.var 2) (.neg (.var 3)))))))
    (.add (.mul (.mul (.mul (.add (.add (.add .one .one) .one) .one) (.var 1)) (.var 1)) (.mul (.var 2) (.var 3))) (.mul (.add (.mul (.var 0) (.var 0)) .one) (.add (.add (.mul (.mul (.mul (.var 1) (.var 1)) (.var 2)) (.var 2)) (.neg (.mul (.mul (.mul (.mul (.add .one .one) (.var 1)) (.var 1)) (.var 2)) (.var 3)))) (.mul (.mul (.mul (.var 1) (.var 1)) (.var 3)) (.var 3))))) (by decide +kernel)

theorem onto_zw (i c d : Shell p) :
    ((c + (i * d)) * (c + -(i * d))) = (((c * c) + (d * d)) + (((i * i) + 1) * -(d * d))) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i, c, d])
    (.mul (.add (.var 1) (.mul (.var 0) (.var 2))) (.add (.var 1) (.neg (.mul (.var 0) (.var 2)))))
    (.add (.add (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2))) (.mul (.add (.mul (.var 0) (.var 0)) .one) (.neg (.mul (.var 2) (.var 2))))) (by decide +kernel)

theorem onto_c (i h c d : Shell p) :
    (h * ((c + (i * d)) + (c + -(i * d)))) = (c + ((((1 + 1) * h) + -(1)) * c)) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i, h, c, d])
    (.mul (.var 1) (.add (.add (.var 2) (.mul (.var 0) (.var 3))) (.add (.var 2) (.neg (.mul (.var 0) (.var 3))))))
    (.add (.var 2) (.mul (.add (.mul (.add .one .one) (.var 1)) (.neg .one)) (.var 2))) (by decide +kernel)

theorem onto_d (i h c d : Shell p) :
    -((i * h) * ((c + (i * d)) + -(c + -(i * d)))) = ((d + (((i * i) + 1) * -(((1 + 1) * h) * d))) + ((((1 + 1) * h) + -(1)) * d)) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i, h, c, d])
    (.neg (.mul (.mul (.var 0) (.var 1)) (.add (.add (.var 2) (.mul (.var 0) (.var 3))) (.neg (.add (.var 2) (.neg (.mul (.var 0) (.var 3))))))))
    (.add (.add (.var 3) (.mul (.add (.mul (.var 0) (.var 0)) .one) (.neg (.mul (.mul (.add .one .one) (.var 1)) (.var 3))))) (.mul (.add (.mul (.add .one .one) (.var 1)) (.neg .one)) (.var 3))) (by decide +kernel)

theorem reg_quarter (i a b : Shell p) :
    (i * (a + (b * i))) = ((-b + (a * i)) + (((i * i) + 1) * b)) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i, a, b])
    (.mul (.var 0) (.add (.var 1) (.mul (.var 2) (.var 0))))
    (.add (.add (.neg (.var 2)) (.mul (.var 1) (.var 0))) (.mul (.add (.mul (.var 0) (.var 0)) .one) (.var 2))) (by decide +kernel)


/-! ## 42:C4 — the Cayley element conjugates the diagonal torus onto the rotations -/

section rot
variable {i h : Shell p}

/-- `C⁻¹ = N`: `N (C (x, ξ)) = (x, ξ)` and `C (N (x, ξ)) = (x, ξ)`. -/
theorem cayley_inverse (hi : i * i = -1) (hh : (1 + 1) * h = 1) (x xi : Shell p) :
    h * (x + -(i * h * xi)) + i * h * (-i * x + h * xi) = x ∧ i * (x + -(i * h * xi)) + (-i * x + h * xi) = xi ∧
    (h * x + i * h * xi) + -(i * h * (i * x + xi)) = x ∧ -i * (h * x + i * h * xi) + h * (i * x + xi) = xi := by
  have hi' : i * i + 1 = 0 := by rw [hi, Shell.neg_add]
  have hh' : (1 + 1) * h + -(1 : Shell p) = 0 := by rw [hh, Shell.add_neg]
  exact ⟨red2 (nc_x i h x xi) hi' hh', red2 (nc_xi i h x xi) hi' hh', red2 (cn_x i h x xi) hi' hh',
    red2 (cn_xi i h x xi) hi' hh'⟩

/-- 42:C4 — `C diag(z, w) C⁻¹` is the rotation of entries `c = h(z + w)` and `d = −i h (z − w)`, and for `z w = 1`,
`c² + d² = 1`. -/
theorem cayley_rotation (hi : i * i = -1) (hh : (1 + 1) * h = 1) (z w x xi : Shell p) :
    (z * (h * x + i * h * xi) + -(i * h * (w * (i * x + xi)))
      = h * (z + w) * x + -(-(i * h * (z + -w)) * xi)) ∧
    (-i * (z * (h * x + i * h * xi)) + h * (w * (i * x + xi))
      = -(i * h * (z + -w)) * x + h * (z + w) * xi) ∧
    (z * w = 1 → h * (z + w) * (h * (z + w)) + -(i * h * (z + -w)) * -(i * h * (z + -w)) = 1) := by
  have hi' : i * i + 1 = 0 := by rw [hi, Shell.neg_add]
  have hh' : (1 + 1) * h + -(1 : Shell p) = 0 := by rw [hh, Shell.add_neg]
  refine ⟨red1 (rot_x i h z w x xi) hi', red1 (rot_xi i h z w x xi) hi', fun hzw => ?_⟩
  rw [red1 (circ_id i h z w) hi', hzw, Shell.mul_one]
  -- 4 h h = 1
  have e : (1 + 1 + 1 + 1) * h * h = ((1 + 1) * h) * ((1 + 1) * h) := by
    rw [show (1 + 1 + 1 + 1 : Shell p) = (1 + 1) * (1 + 1) from by
      rw [Shell.right_distrib, Shell.one_mul, Shell.add_assoc], Shell.mul_mul_mul_comm, Shell.mul_assoc]
  rw [e, hh, Shell.one_mul]

/-- 42:C4 — onto: every `(c, d)` with `c² + d² = 1` is the rotation of `z = c + i d`, `w = c − i d`, `z w = 1`. -/
theorem rotation_onto (hi : i * i = -1) (hh : (1 + 1) * h = 1) {c d : Shell p} (hcd : c * c + d * d = 1) :
    (c + i * d) * (c + -(i * d)) = 1 ∧ h * ((c + i * d) + (c + -(i * d))) = c ∧
    -(i * h * ((c + i * d) + -(c + -(i * d)))) = d := by
  have hi' : i * i + 1 = 0 := by rw [hi, Shell.neg_add]
  have hh' : (1 + 1) * h + -(1 : Shell p) = 0 := by rw [hh, Shell.add_neg]
  exact ⟨by rw [red1 (onto_zw i c d) hi', hcd], red1 (onto_c i h c d) hh', red2 (onto_d i h c d) hi' hh'⟩

end rot

/-! ## 42:C12 — the quarter turn of the register -/

/-- The action of a matrix on a vector: `(A v)(x) = Σ_y A(x, y) v(y)`. -/
def mact (A : Mat R p) (v : Shell p → R) (x : Shell p) : R := ssum (fun y => A x y * v y)

theorem mact_dmat (b : Shell p) (v : Shell p → R) (x : Shell p) : mact (dmat b) v x = v (b * x) := by
  unfold mact dmat; exact ssum_single (b * x) v

/-- 42:C12 — `i (a + b i) = −b + a i`, so `dmat i`, the drive's power `D_g^κ`, carries the value at `a + b i` to the
chronon-0 value at `−b + a i`: on the register drawn once the cardinal frames are the right-angle turns. -/
theorem register_quarter_turn {i : Shell p} (hi : i * i = -1) (v : Shell p → R) (a b : Shell p) :
    i * (a + b * i) = -b + a * i ∧ mact (dmat i) v (a + b * i) = v (-b + a * i) := by
  have hi' : i * i + 1 = 0 := by rw [hi, Shell.neg_add]
  have e := red1 (reg_quarter i a b) hi'
  exact ⟨e, by rw [mact_dmat, e]⟩

/-! ## 42:E5 — the control `p = 4m + 3` -/

/-- 42:E5 — on a prime shell `p = 4m + 3` the residue `−1` is not a square. -/
theorem no_sqrt_neg_one {m : Nat} (hp : FRC.Nat.isPrime p) (hpm : p = 4 * m + 3) (x : Shell p) : x * x ≠ -1 := by
  intro hx
  have hx0 : x ≠ 0 := fun e => by
    rw [e, Shell.mul_zero] at hx
    exact Shell.Prime.one_ne_zero hp (by have e2 : -(0 : Shell p) = - -1 := congrArg (fun t => -t) hx
                                         rw [Shell.neg_neg, Shell.neg_zero] at e2; exact e2.symm)
  have hf := Shell.Prime.fermat hp hx0
  have hpm1 : p - 1 = 2 * (2 * m + 1) := by
    rw [hpm, show 4 * m + 3 - 1 = 4 * m + 2 from rfl, Nat.mul_add, ← Nat.mul_assoc]
  rw [hpm1, Shell.pow_mul, Shell.pow_two, hx, Shell.neg_one_pow,
    show (2 * m + 1) % 2 = 1 from by rw [FRC.Nat.add_mul_mod_self_left 1 m 2 (by decide)]] at hf
  -- −1 = 1 forces 2 = 0, impossible for p ≥ 3
  have h2 : (1 + 1 : Shell p) = 0 := by
    have e : -(1 : Shell p) + 1 = 1 + 1 := by rw [ite_eq_right (by decide)] at hf; rw [hf]
    rw [Shell.neg_add] at e; exact e.symm
  have hv : (1 + 1 : Shell p).val = 2 := by
    show (1 % p + 1 % p) % p = 2
    have h3 : 3 ≤ p := by rw [hpm]; exact Nat.le_add_left 3 (4 * m)
    have h1 : 1 % p = 1 := FRC.Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) h3)
    rw [h1]; exact FRC.Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) h3)
  rw [h2, Shell.val_zero] at hv
  exact absurd hv (by decide)

/-- 42:E5 — on a prime shell `p = 4m + 3`, `x² + y² = 0` only at the origin: the form has no isotropic line. -/
theorem no_isotropic_line {m : Nat} (hp : FRC.Nat.isPrime p) (hpm : p = 4 * m + 3) (x y : Shell p)
    (h : x * x + y * y = 0) : x = 0 ∧ y = 0 := by
  have hy : y = 0 := by
    exact match decEq y 0 with
      | isTrue e => e
      | isFalse e => absurd (by
          -- (x y^(p−2))² = −1
          have hf := Shell.Prime.fermat hp e
          have hp2 : p - 1 = (p - 2) + 1 := by rw [hpm]; rfl
          rw [hp2, Shell.pow_succ] at hf
          -- t = y^(p−2) is y⁻¹
          have hxy : x * x = -(y * y) := by
            have e2 : x * x + y * y + -(y * y) = 0 + -(y * y) := by rw [h]
            rw [Shell.add_assoc, Shell.add_neg, Shell.add_zero, Shell.zero_add] at e2; exact e2
          show (x * y ^ (p - 2)) * (x * y ^ (p - 2)) = -1
          rw [Shell.mul_mul_mul_comm, hxy, ← Shell.neg_mul, Shell.mul_mul_mul_comm, Shell.mul_comm y (y ^ (p - 2)), hf,
            Shell.one_mul])
          (no_sqrt_neg_one hp hpm (x * y ^ (p - 2)))
  refine ⟨?_, hy⟩
  rw [hy, Shell.mul_zero, Shell.add_zero] at h
  exact match Shell.Prime.mul_eq_zero hp h with
    | Or.inl e => e
    | Or.inr e => e

end Cyclo
end FRC
