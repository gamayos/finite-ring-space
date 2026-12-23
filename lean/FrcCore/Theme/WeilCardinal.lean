import FrcCore.Theme.Wigner
import FrcCore.Theme.WeilCycle

/-!
# FrcCore.Theme.WeilCardinal — cardinal exclusivity of the Weil root (the fractal theme)

The eighth file of the fractal theme (42-fractal, 22 December 2026). The Weil root `Φ = U_C D U_C⁻¹` of
`WeilCycle` conjugates a dilation `dmat b` into `T_s = Φ^s (dmat b) Φ^{−s}`. At a cardinal power `s = rκ` the
conjugate is again a dilation, `dmat b` for `r` even and `dmat b⁻¹` for `r` odd. Off the cardinal powers every entry
of `T_s` is a unit of the ring. The proof reads the column `T_s δ_a` through its Wigner function: the covariance of
`U_C`, of `U_C⁻¹` and of the dilations carries the vertical line `x = a` of `δ_a` to the line
`A x + B ξ = a` with `B = i h² (b − b⁻¹)(z² − z⁻²)`, `z = g^s`. When `B ≠ 0` each row meets the line once, and the
marginal `Σ_ξ W(x, ξ) = p f(x) f̄(x)` equals `1` (row 42:C13, `cardinal_exclusivity`). No axioms.
-/

namespace FRC
namespace Cyclo

variable {R : Type} [CRing R] {p : Nat} [Pos p]

/-! ## Matrices acting on vectors -/

theorem mact_congr {A B : Mat R p} (h : ∀ x w, A x w = B x w) (f : Shell p → R) (x : Shell p) :
    mact A f x = mact B f x := by
  unfold mact; exact ssum_congr (fun y => by rw [h])

theorem mact_congr_fun (A : Mat R p) {f f' : Shell p → R} (h : ∀ y, f y = f' y) (x : Shell p) :
    mact A f x = mact A f' x := by
  unfold mact; exact ssum_congr (fun y => by rw [h])

theorem mact_mmul (A B : Mat R p) (f : Shell p → R) (x : Shell p) :
    mact (mmul A B) f x = mact A (mact B f) x := by
  unfold mact mmul
  rw [ssum_congr (fun y => (ssum_mul_right (fun u => A x u * B u y) (f y)).symm), ssum_swap]
  refine ssum_congr (fun u => ?_)
  rw [← ssum_mul_left]
  exact ssum_congr (fun y => CR.mul_assoc _ _ _)

theorem mact_smul (c : R) (A : Mat R p) (f : Shell p → R) (x : Shell p) :
    mact (smul c A) f x = c * mact A f x := by
  unfold mact smul; rw [← ssum_mul_left]; exact ssum_congr (fun y => CR.mul_assoc _ _ _)

theorem mact_ind (A : Mat R p) (a x : Shell p) : mact A (fun y => ind y a) x = A x a := by
  unfold mact
  rw [ssum_congr (fun y => CR.mul_comm (A x y) (ind y a))]
  exact ssum_single a (fun y => A x y)

theorem mact_pI (f : Shell p → R) (y : Shell p) : mact (fun x w => rnat p * (imat x w : R)) f y = rnat p * f y := by
  show ssum (fun w => rnat p * (ind w y : R) * f w) = rnat p * f y
  rw [ssum_congr (fun w => CR.mul_assoc (rnat p) (ind w y) (f w)), ssum_mul_left, ssum_single]

/-! ## The Wigner function under a scalar, at a delta, and its marginal -/

theorem wig_congr (z : R) (h : Shell p) {f f' k k' : Shell p → R} (hf : ∀ y, f y = f' y) (hk : ∀ y, k y = k' y)
    (x xi : Shell p) : wig z h f k x xi = wig z h f' k' x xi := by
  unfold wig; exact ssum_congr (fun y => by rw [hf, hk])

theorem wig_scale (z : R) (h : Shell p) (c : R) (f k : Shell p → R) (x xi : Shell p) :
    wig z h (fun y => c * f y) (fun y => c * k y) x xi = c * c * wig z h f k x xi := by
  unfold wig; rw [← ssum_mul_left]
  refine ssum_congr (fun y => ?_)
  show psi z (-(xi * y)) * (c * f (x + h * y) * (c * k (x + -(h * y))))
    = c * c * (psi z (-(xi * y)) * (f (x + h * y) * k (x + -(h * y))))
  rw [CR.mul_mul_mul_comm c, CR.mul_left_comm]

theorem ind_sq (x a : Shell p) : (ind x a : R) * ind x a = ind x a := by
  unfold ind
  exact match decEq x a with
    | isTrue e => by rw [ite_eq_left e, CR.one_mul]
    | isFalse e => by rw [ite_eq_right e, CR.zero_mul]

/-- The Wigner function of `δ_a` is the vertical line `x = a`. -/
theorem wig_delta {z : R} {h : Shell p} (hh : (1 + 1) * h = 1) (a x xi : Shell p) :
    wig z h (fun y => ind y a) (fun y => ind y a) x xi = ind x a := by
  unfold wig
  have e : ∀ y : Shell p, psi z (-(xi * y)) * ((ind (x + h * y) a : R) * ind (x + -(h * y)) a)
      = ind y 0 * ind x a := by
    intro y
    exact match decEq y 0 with
      | isTrue e0 => by
          rw [e0, Shell.mul_zero, Shell.mul_zero, Shell.neg_zero, Shell.add_zero, psi_zero, CR.one_mul, ind_sq]
          show (ind x a : R) = (if (0 : Shell p) = 0 then 1 else 0) * ind x a
          rw [ite_eq_left rfl, CR.one_mul]
      | isFalse e0 => by
          have hz : (ind y 0 : R) = 0 := ite_eq_right e0
          rw [hz, CR.zero_mul]
          have hne : ¬ (x + h * y = a ∧ x + -(h * y) = a) := fun ⟨e1, e2⟩ => e0 (by
            have e3 := dd_id x h y
            rw [e1, e2, Shell.add_neg] at e3
            rw [← Shell.mul_assoc, hh, Shell.one_mul] at e3; exact e3.symm)
          unfold ind
          exact match decEq (x + h * y) a with
            | isTrue e1 => by
                rw [ite_eq_right (fun e2 => hne ⟨e1, e2⟩), CR.mul_zero, CR.mul_zero]
            | isFalse e1 => by rw [ite_eq_right e1, CR.zero_mul, CR.mul_zero]
  rw [ssum_congr e, ssum_single]

/-- The marginal `Σ_ξ W_{f,k}(x, ξ) = p f(x) k(x)`. -/
theorem wig_marginal {z : R} (H : Root z p) (h : Shell p) (f k : Shell p → R) (x : Shell p) :
    ssum (fun xi => wig z h f k x xi) = rnat p * (f x * k x) := by
  unfold wig
  rw [ssum_swap]
  have e : ∀ y : Shell p, ssum (fun xi => psi z (-(xi * y)) * (f (x + h * y) * k (x + -(h * y))))
      = ind y 0 * (rnat p * (f (x + h * y) * k (x + -(h * y)))) := by
    intro y
    have hx : ∀ xi : Shell p, psi z (-(xi * y)) = psi z (-y * xi) := fun xi => by
      rw [Shell.mul_comm xi y, Shell.neg_mul]
    rw [ssum_mul_right, ssum_congr hx, orth_sum H]
    unfold ind
    exact match decEq y 0 with
      | isTrue e0 => by rw [ite_eq_left (by rw [e0, Shell.neg_zero]), ite_eq_left e0, CR.one_mul]
      | isFalse e0 => by
          rw [ite_eq_right (fun e1 => e0 (by rw [← Shell.neg_neg y, e1, Shell.neg_zero])), ite_eq_right e0,
            CR.zero_mul, CR.zero_mul]
  rw [ssum_congr e, ssum_single, Shell.mul_zero, Shell.add_zero, Shell.neg_zero, Shell.add_zero]

/-! ## The covariance of `U_C⁻¹` -/

/-- The entrywise conjugate of `V̄`: `Vᵀ(x, y) = V(y, x)`. -/
def vtr (z : R) (i h : Shell p) : Mat R p := fun x y => vmat z i h y x

section cov
variable {z : R} {κ : Nat} {g : Shell p}

theorem vconj_vtr (F : Shell.Frame p κ g) (H : Root z p) {i h : Shell p} (hi : i * i = -1) (x w : Shell p) :
    mmul (vconj z i h) (vtr z i h) x w = rnat p * (imat x w : R) := by
  have e : ∀ y, vconj z i h x y * vtr z i h y w = vmat z i h w y * vbar z i h y x := by
    intro y
    have e1 : (1 + 1 : Shell p) * y * x = (1 + 1) * x * y := by
      rw [Shell.mul_assoc, Shell.mul_comm y x, ← Shell.mul_assoc]
    show psi z (-i * (h * x * x + -((1 + 1) * x * y) + y * y)) * psi z (i * (h * w * w + -((1 + 1) * w * y) + y * y))
      = psi z (i * (h * w * w + -((1 + 1) * w * y) + y * y)) * psi z (-i * (h * x * x + -((1 + 1) * y * x) + y * y))
    rw [e1, CR.mul_comm]
  have e2 : mmul (vconj z i h) (vtr z i h) x w = mmul (vmat z i h) (vbar z i h) w x := by
    unfold mmul; exact ssum_congr e
  rw [e2, vmat_vbar F H hi]
  show rnat p * (ind x w : R) = rnat p * ind w x
  rw [ind_comm]

/-- `W_{V̄ f, Vᵀ k}(x, ξ) = p W_{f,k}(C(x, ξ))` with `C(x, ξ) = (x − i h ξ, −i x + h ξ)`. -/
theorem wig_vbar (F : Shell.Frame p κ g) (H : Root z p) {i h : Shell p} (hi : i * i = -1) (hh : (1 + 1) * h = 1)
    {pinv : R} (hp : rnat p * pinv = 1) (f k : Shell p → R) (x xi : Shell p) :
    wig z h (mact (vbar z i h) f) (mact (vtr z i h) k) x xi
      = rnat p * wig z h f k (x + -(i * h * xi)) (-i * x + h * xi) := by
  have hc := cayley_inverse hi hh x xi
  have e0 := wig_cayley F H hi hh (mact (vbar z i h) f) (mact (vtr z i h) k) (x + -(i * h * xi)) (-i * x + h * xi)
  have n1 : h * ((x + -(i * h * xi)) + i * (-i * x + h * xi)) = x := by
    rw [Shell.left_distrib h, ← Shell.mul_assoc h i, Shell.mul_comm h i]; exact hc.1
  rw [n1, hc.2.1] at e0
  have ef : ∀ y, mact (vmat z i h) (mact (vbar z i h) f) y = rnat p * f y := fun y => by
    rw [← mact_mmul, mact_congr (vmat_vbar F H hi) f y, mact_pI]
  have ek : ∀ y, mact (vconj z i h) (mact (vtr z i h) k) y = rnat p * k y := fun y => by
    rw [← mact_mmul, mact_congr (vconj_vtr F H hi) k y, mact_pI]
  rw [wig_congr z h ef ek, wig_scale] at e0
  calc wig z h (mact (vbar z i h) f) (mact (vtr z i h) k) x xi
      = pinv * (rnat p * wig z h (mact (vbar z i h) f) (mact (vtr z i h) k) x xi) := by
        rw [← CR.mul_assoc, CR.mul_comm pinv, hp, CR.one_mul]
    _ = pinv * (rnat p * rnat p * wig z h f k (x + -(i * h * xi)) (-i * x + h * xi)) := by rw [e0]
    _ = rnat p * wig z h f k (x + -(i * h * xi)) (-i * x + h * xi) := by
        rw [CR.mul_assoc (rnat p), ← CR.mul_assoc pinv, CR.mul_comm pinv, hp, CR.one_mul]

/-- The normalised Cayley transform: `W_{U_C f, U_Cₑ k} = W_{f,k} ∘ N`. -/
theorem wig_uc (F : Shell.Frame p κ g) (H : Root z p) {Gi : R} (hG : gsum z (1 : Shell p) * Gi = 1)
    {i h : Shell p} (hi : i * i = -1) (hh : (1 + 1) * h = 1) (f k : Shell p → R) (x xi : Shell p) :
    wig z h (mact (smul Gi (vmat z i h)) f) (mact (smul Gi (vconj z i h)) k) x xi
      = wig z h f k (h * (x + i * xi)) (i * x + xi) := by
  rw [wig_congr z h (fun y => mact_smul Gi _ f y) (fun y => mact_smul Gi _ k y), wig_scale, wig_cayley F H hi hh,
    ← CR.mul_assoc, gi_sq F H hG, CR.one_mul]

/-- The normalised inverse: `W_{U_C⁻¹ f, (U_C⁻¹)ₑ k} = W_{f,k} ∘ C`. -/
theorem wig_uci (F : Shell.Frame p κ g) (H : Root z p) {Gi : R} (hG : gsum z (1 : Shell p) * Gi = 1)
    {i h : Shell p} (hi : i * i = -1) (hh : (1 + 1) * h = 1) (f k : Shell p → R) (x xi : Shell p) :
    wig z h (mact (smul Gi (vbar z i h)) f) (mact (smul Gi (vtr z i h)) k) x xi
      = wig z h f k (x + -(i * h * xi)) (-i * x + h * xi) := by
  have hp : rnat p * (Gi * Gi) = 1 := by rw [CR.mul_comm]; exact gi_sq F H hG
  rw [wig_congr z h (fun y => mact_smul Gi _ f y) (fun y => mact_smul Gi _ k y), wig_scale, wig_vbar F H hi hh hp,
    ← CR.mul_assoc, gi_sq F H hG, CR.one_mul]

end cov

/-! ## The plane map of the conjugate -/

theorem comp_id (i h b bp z zp x xi : Shell p) :
    ((zp * (h * ((b * ((z * (h * (x + (i * xi)))) + -((i * h) * (zp * ((i * x) + xi))))) + (i * (bp * ((-i * (z * (h * (x + (i * xi))))) + (h * (zp * ((i * x) + xi))))))))) + -((i * h) * (z * ((i * (b * ((z * (h * (x + (i * xi)))) + -((i * h) * (zp * ((i * x) + xi)))))) + (bp * ((-i * (z * (h * (x + (i * xi))))) + (h * (zp * ((i * x) + xi))))))))) = (((((h * h) * (((b * (z + zp)) * (z + zp)) + -((bp * (z + -zp)) * (z + -zp)))) * x) + (((((i * h) * h) * (b + -bp)) * ((z * z) + -(zp * zp))) * xi)) + (((i * i) + 1) * (((((((((((((((((i * i) * h) * h) * b) * z) * zp) * x) + -((((((i * h) * h) * b) * z) * z) * xi)) + ((((((i * h) * h) * b) * z) * zp) * xi)) + ((((((i * h) * h) * bp) * z) * z) * xi)) + -((((((i * h) * h) * bp) * z) * zp) * xi)) + -(((((h * h) * b) * z) * z) * x)) + -(((((h * h) * b) * z) * zp) * x)) + -(((((h * h) * b) * zp) * zp) * x)) + (((((h * h) * bp) * z) * z) * x)) + -(((((((1 + 1) * h) * h) * bp) * z) * zp) * x)) + (((((h * h) * bp) * zp) * zp) * x)))) :=
  Shell.Frame.RE.sound (Shell.Frame.look [i, h, b, bp, z, zp, x, xi])
    (.add (.mul (.var 5) (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 4) (.mul (.var 1) (.add (.var 6) (.mul (.var 0) (.var 7))))) (.neg (.mul (.mul (.var 0) (.var 1)) (.mul (.var 5) (.add (.mul (.var 0) (.var 6)) (.var 7))))))) (.mul (.var 0) (.mul (.var 3) (.add (.mul (.neg (.var 0)) (.mul (.var 4) (.mul (.var 1) (.add (.var 6) (.mul (.var 0) (.var 7)))))) (.mul (.var 1) (.mul (.var 5) (.add (.mul (.var 0) (.var 6)) (.var 7)))))))))) (.neg (.mul (.mul (.var 0) (.var 1)) (.mul (.var 4) (.add (.mul (.var 0) (.mul (.var 2) (.add (.mul (.var 4) (.mul (.var 1) (.add (.var 6) (.mul (.var 0) (.var 7))))) (.neg (.mul (.mul (.var 0) (.var 1)) (.mul (.var 5) (.add (.mul (.var 0) (.var 6)) (.var 7)))))))) (.mul (.var 3) (.add (.mul (.neg (.var 0)) (.mul (.var 4) (.mul (.var 1) (.add (.var 6) (.mul (.var 0) (.var 7)))))) (.mul (.var 1) (.mul (.var 5) (.add (.mul (.var 0) (.var 6)) (.var 7)))))))))))
    (.add (.add (.mul (.mul (.mul (.var 1) (.var 1)) (.add (.mul (.mul (.var 2) (.add (.var 4) (.var 5))) (.add (.var 4) (.var 5))) (.neg (.mul (.mul (.var 3) (.add (.var 4) (.neg (.var 5)))) (.add (.var 4) (.neg (.var 5))))))) (.var 6)) (.mul (.mul (.mul (.mul (.mul (.var 0) (.var 1)) (.var 1)) (.add (.var 2) (.neg (.var 3)))) (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5))))) (.var 7))) (.mul (.add (.mul (.var 0) (.var 0)) .one) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.var 1)) (.var 2)) (.var 4)) (.var 5)) (.var 6)) (.neg (.mul (.mul (.mul (.mul (.mul (.mul (.var 0) (.var 1)) (.var 1)) (.var 2)) (.var 4)) (.var 4)) (.var 7)))) (.mul (.mul (.mul (.mul (.mul (.mul (.var 0) (.var 1)) (.var 1)) (.var 2)) (.var 4)) (.var 5)) (.var 7))) (.mul (.mul (.mul (.mul (.mul (.mul (.var 0) (.var 1)) (.var 1)) (.var 3)) (.var 4)) (.var 4)) (.var 7))) (.neg (.mul (.mul (.mul (.mul (.mul (.mul (.var 0) (.var 1)) (.var 1)) (.var 3)) (.var 4)) (.var 5)) (.var 7)))) (.neg (.mul (.mul (.mul (.mul (.mul (.var 1) (.var 1)) (.var 2)) (.var 4)) (.var 4)) (.var 6)))) (.neg (.mul (.mul (.mul (.mul (.mul (.var 1) (.var 1)) (.var 2)) (.var 4)) (.var 5)) (.var 6)))) (.neg (.mul (.mul (.mul (.mul (.mul (.var 1) (.var 1)) (.var 2)) (.var 5)) (.var 5)) (.var 6)))) (.mul (.mul (.mul (.mul (.mul (.var 1) (.var 1)) (.var 3)) (.var 4)) (.var 4)) (.var 6))) (.neg (.mul (.mul (.mul (.mul (.mul (.mul (.add .one .one) (.var 1)) (.var 1)) (.var 3)) (.var 4)) (.var 5)) (.var 6)))) (.mul (.mul (.mul (.mul (.mul (.var 1) (.var 1)) (.var 3)) (.var 5)) (.var 5)) (.var 6))))) (by decide +kernel)


/-- The column `T_s δ_a` as a chain, `T_s = U_C (dmat z) U_C⁻¹ (dmat b) U_C (dmat z') U_C⁻¹`. -/
def tcol (z Gi : R) (i h b z1 z1' a : Shell p) : Shell p → R :=
  mact (smul Gi (vmat z i h)) (mact (dmat z1) (mact (smul Gi (vbar z i h)) (mact (dmat b)
    (mact (smul Gi (vmat z i h)) (mact (dmat z1') (mact (smul Gi (vbar z i h)) (fun y => ind y a)))))))

/-- Its partner of entrywise conjugate kernels. -/
def tcol' (z Gi : R) (i h b z1 z1' a : Shell p) : Shell p → R :=
  mact (smul Gi (vconj z i h)) (mact (dmat z1) (mact (smul Gi (vtr z i h)) (mact (dmat b)
    (mact (smul Gi (vconj z i h)) (mact (dmat z1') (mact (smul Gi (vtr z i h)) (fun y => ind y a)))))))

section col
variable {z : R} {κ : Nat} {g : Shell p}

/-- The Wigner function of the column is the line `A x + B ξ = a`. -/
theorem wig_tcol (F : Shell.Frame p κ g) (H : Root z p) {Gi : R} (hG : gsum z (1 : Shell p) * Gi = 1)
    {i h : Shell p} (hi : i * i = -1) (hh : (1 + 1) * h = 1) {b b' z1 z1' : Shell p} (hb : b * b' = 1)
    (hz : z1 * z1' = 1) (a x xi : Shell p) :
    wig z h (tcol z Gi i h b z1 z1' a) (tcol' z Gi i h b z1 z1' a) x xi
      = ind ((h * h * (b * (z1 + z1') * (z1 + z1') + -(b' * (z1 + -z1') * (z1 + -z1')))) * x
          + (i * h * h * (b + -b') * (z1 * z1 + -(z1' * z1'))) * xi) a := by
  have hz' : z1' * z1 = 1 := by rw [Shell.mul_comm]; exact hz
  have hi' : i * i + 1 = 0 := by rw [hi, Shell.neg_add]
  unfold tcol tcol'
  rw [wig_uc F H hG hi hh, wig_dmat h hz, wig_uci F H hG hi hh, wig_dmat h hb, wig_uc F H hG hi hh, wig_dmat h hz',
    wig_uci F H hG hi hh, wig_delta hh, comp_id, hi', Shell.zero_mul, Shell.add_zero]

/-- A line meets each row once: `Σ_ξ [c + B ξ = a] = 1` for `B` a unit. -/
theorem sum_line {B B' : Shell p} (hB : B * B' = 1) (c a : Shell p) :
    ssum (fun xi => (ind (c + B * xi) a : R)) = 1 := by
  have e : ∀ xi : Shell p, (ind (c + B * xi) a : R) = ind xi (B' * (a + -c)) * 1 := by
    intro xi
    rw [CR.mul_one]; unfold ind
    have iff1 : c + B * xi = a ↔ xi = B' * (a + -c) := by
      constructor
      · intro e1
        rw [← e1, Shell.add_comm c, Shell.add_assoc, Shell.add_neg, Shell.add_zero, ← Shell.mul_assoc,
          Shell.mul_comm B' B, hB, Shell.one_mul]
      · intro e1
        rw [e1, ← Shell.mul_assoc, hB, Shell.one_mul, Shell.add_comm a, ← Shell.add_assoc, Shell.add_neg,
          Shell.zero_add]
    exact match decEq (c + B * xi) a with
      | isTrue e1 => by rw [ite_eq_left e1, ite_eq_left (iff1.1 e1)]
      | isFalse e1 => by rw [ite_eq_right e1, ite_eq_right (fun e2 => e1 (iff1.2 e2))]
  rw [ssum_congr e, ssum_single]

/-- Every entry of the column is a unit when `B ≠ 0`: `f(x) · (f'(x) p) = 1`. -/
theorem tcol_unit (F : Shell.Frame p κ g) (H : Root z p) {Gi : R} (hG : gsum z (1 : Shell p) * Gi = 1)
    {i h : Shell p} (hi : i * i = -1) (hh : (1 + 1) * h = 1) {b b' z1 z1' : Shell p} (hb : b * b' = 1)
    (hz : z1 * z1' = 1) {B' : Shell p} (hB : (i * h * h * (b + -b') * (z1 * z1 + -(z1' * z1'))) * B' = 1)
    (a x : Shell p) :
    tcol z Gi i h b z1 z1' a x * (tcol' z Gi i h b z1 z1' a x * rnat p) = 1 := by
  have e := wig_marginal H h (tcol z Gi i h b z1 z1' a) (tcol' z Gi i h b z1 z1' a) x
  rw [ssum_congr (fun xi => wig_tcol F H hG hi hh hb hz a x xi), sum_line hB] at e
  rw [← CR.mul_assoc, CR.mul_comm, e]

end col

/-! ## The conjugate `T_s = Φ^s (dmat b) Φ^{−s}` -/

/-- `T_s = Φ^s (dmat b) Φ^{4κ − s}`. -/
def tmat (z Gi : R) (i h g b : Shell p) (κ s : Nat) : Mat R p :=
  mmul (mpow (phimat z Gi i h g) s) (mmul (dmat b) (mpow (phimat z Gi i h g) (4 * κ - s)))

section conj
variable {z : R} {κ : Nat} {g : Shell p}

/-- The entry `T_s(x, a)` is the column chain at `x`. -/
theorem tmat_col (F : Shell.Frame p κ g) (H : Root z p) {Gi : R} (hG : gsum z (1 : Shell p) * Gi = 1)
    {i h : Shell p} (hi : i * i = -1) (b : Shell p) (s : Nat) (x a : Shell p) :
    tmat z Gi i h g b κ s x a = tcol z Gi i h b (g ^ s) (g ^ (4 * κ - s)) a x := by
  have inner : ∀ y, mact (mpow (phimat z Gi i h g) (4 * κ - s)) (fun u => ind u a) y
      = mact (smul Gi (vmat z i h)) (mact (dmat (g ^ (4 * κ - s))) (mact (smul Gi (vbar z i h)) (fun u => ind u a))) y :=
    fun y => by
      rw [mact_congr (phi_pow F H hG hi (4 * κ - s)) _ y, mact_mmul, mact_congr_fun _ (fun u => mact_mmul _ _ _ u) y]
      rfl
  have mid : ∀ y, mact (mmul (dmat b) (mpow (phimat z Gi i h g) (4 * κ - s))) (fun u => ind u a) y
      = mact (dmat b) (mact (smul Gi (vmat z i h)) (mact (dmat (g ^ (4 * κ - s)))
          (mact (smul Gi (vbar z i h)) (fun u => ind u a)))) y :=
    fun y => by rw [mact_mmul, mact_congr_fun _ inner y]
  rw [← mact_ind (tmat z Gi i h g b κ s) a x]
  unfold tmat
  rw [mact_mmul, mact_congr_fun _ mid x, mact_congr (phi_pow F H hG hi s) _ x, mact_mmul,
    mact_congr_fun _ (fun u => mact_mmul _ _ _ u) x]
  rfl

/-- Off the cardinal powers the coefficient `B` of the line is a unit. -/
theorem line_slope_ne (F : Shell.Frame p κ g) {i h b b' : Shell p} (hi : i * i = -1) (hh : (1 + 1) * h = 1)
    (hb : b * b' = 1) (hbb : b * b ≠ 1) {s : Nat} (hs : s ≤ 4 * κ) (hsk : s % κ ≠ 0) :
    i * h * h * (b + -b') * (g ^ s * g ^ s + -(g ^ (4 * κ - s) * g ^ (4 * κ - s))) ≠ 0 := by
  have g4 : g ^ (4 * κ) = 1 := by rw [← F.n_eq]; exact F.pow_n
  have hzz : g ^ s * g ^ (4 * κ - s) = 1 := by rw [← Shell.pow_add, FRC.Nat.add_sub_of_le hs, g4]
  have i0 : i ≠ 0 := fun e => F.one_ne_zero (by
    rw [e, Shell.mul_zero] at hi
    have e2 : -(0 : Shell p) = - -1 := congrArg (fun t => -t) hi
    rw [Shell.neg_neg, Shell.neg_zero] at e2; exact e2.symm)
  have h0 : h ≠ 0 := fun e => F.one_ne_zero (by rw [e, Shell.mul_zero] at hh; exact hh.symm)
  have bb : b + -b' ≠ 0 := fun e => hbb (by have e1 := sub_eq_zero_iff e; rw [← e1] at hb; exact hb)
  have zz : g ^ s * g ^ s + -(g ^ (4 * κ - s) * g ^ (4 * κ - s)) ≠ 0 := fun e => by
    have e1 := sub_eq_zero_iff e
    -- g^{4s} = 1
    have e2a : g ^ s * g ^ s * (g ^ s * g ^ s) = g ^ s * g ^ s * (g ^ (4 * κ - s) * g ^ (4 * κ - s)) :=
      congrArg (fun t => g ^ s * g ^ s * t) e1
    have e2 : g ^ s * g ^ s * (g ^ s * g ^ s) = 1 := by
      rw [e2a, Shell.mul_mul_mul_comm, hzz, Shell.mul_one]
    rw [← Shell.pow_add, ← Shell.pow_add] at e2
    have hk := F.cap_pos
    obtain ⟨q, hq⟩ := FRC.Nat.mod_spec κ hk s
    have hr : s % κ < κ := FRC.Nat.mod_lt' s hk
    have e3 : s + s + (s + s) = 4 * κ * q + 4 * (s % κ) := by
      have e4 : s + s + (s + s) = 4 * s := by
        rw [← Nat.two_mul, ← Nat.two_mul, ← FRC.Nat.mul_assoc]
      rw [e4]; conv => lhs; rw [hq]
      rw [Nat.mul_add, ← FRC.Nat.mul_assoc]
    rw [e3, Shell.pow_add, Shell.pow_mul, g4, Shell.one_pow, Shell.one_mul] at e2
    have hlt : 4 * (s % κ) < p - 1 := by
      rw [F.n_eq]
      have := FRC.Nat.mul_lt_mul_of_lt_of_pos hr (show 0 < 4 by decide)
      rw [Nat.mul_comm (s % κ) 4, Nat.mul_comm κ 4] at this; exact this
    exact F.prim.2 _ hlt (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hsk)) e2
  intro e
  exact match F.mul_eq_zero e with
    | Or.inr e1 => zz e1
    | Or.inl e1 => match F.mul_eq_zero e1 with
      | Or.inr e2 => bb e2
      | Or.inl e2 => match F.mul_eq_zero e2 with
        | Or.inr e3 => h0 e3
        | Or.inl e3 => match F.mul_eq_zero e3 with
          | Or.inr e4 => h0 e4
          | Or.inl e4 => i0 e4

/-- Off the cardinal powers every entry of `T_s` is a unit. -/
theorem tmat_unit (F : Shell.Frame p κ g) (H : Root z p) {Gi : R} (hG : gsum z (1 : Shell p) * Gi = 1)
    {i h : Shell p} (hi : i * i = -1) (hh : (1 + 1) * h = 1) {b b' : Shell p} (hb : b * b' = 1) (hbb : b * b ≠ 1)
    {s : Nat} (hs : s ≤ 4 * κ) (hsk : s % κ ≠ 0) (x w : Shell p) : ∃ u, tmat z Gi i h g b κ s x w * u = 1 := by
  have g4 : g ^ (4 * κ) = 1 := by rw [← F.n_eq]; exact F.pow_n
  have hzz : g ^ s * g ^ (4 * κ - s) = 1 := by rw [← Shell.pow_add, FRC.Nat.add_sub_of_le hs, g4]
  obtain ⟨B', hB'⟩ := F.exists_inv (line_slope_ne F hi hh hb hbb hs hsk)
  exact ⟨_, by rw [tmat_col F H hG hi]; exact tcol_unit F H hG hi hh hb hzz hB' w x⟩

/-- The kernel of `W D_b P W`: `Σ_y ψ(x y) ψ(−(b y) w) = p [w = b⁻¹ x]`, both orders of the reflection. -/
theorem quarter_sum (H : Root z p) {b b' : Shell p} (hb : b * b' = 1) (c : Shell p) (x w : Shell p) (hc : c * c = 1) :
    ssum (fun y => psi z (c * x * y) * psi z (-1 * c * (b * y) * w)) = rnat p * ind w (b' * x) := by
  have e : ∀ y, psi z (c * x * y) * psi z (-1 * c * (b * y) * w) = psi z ((c * (x + -(b * w))) * y) := fun y => by
    rw [← psi_add H.pow_p]
    have : c * x * y + -1 * c * (b * y) * w = (c * (x + -(b * w))) * y :=
      Shell.Frame.RE.sound (Shell.Frame.look [c, x, y, b, w])
        (.add (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.mul (.mul (.neg .one) (.var 0)) (.mul (.var 3) (.var 2))) (.var 4)))
        (.mul (.mul (.var 0) (.add (.var 1) (.neg (.mul (.var 3) (.var 4))))) (.var 2)) (by decide +kernel)
    rw [this]
  rw [ssum_congr e, orth_sum H]
  unfold ind
  have iff1 : c * (x + -(b * w)) = 0 ↔ w = b' * x := by
    constructor
    · intro e1
      have e2 : c * (c * (x + -(b * w))) = 0 := by rw [e1, Shell.mul_zero]
      rw [← Shell.mul_assoc, hc, Shell.one_mul] at e2
      rw [sub_eq_zero_iff e2, ← Shell.mul_assoc, Shell.mul_comm b' b, hb, Shell.one_mul]
    · intro e1
      rw [e1, ← Shell.mul_assoc, hb, Shell.one_mul, Shell.add_neg, Shell.mul_zero]
  exact match decEq w (b' * x) with
    | isTrue e1 => by rw [ite_eq_left (iff1.2 e1), ite_eq_left e1, CR.mul_one]
    | isFalse e1 => by rw [ite_eq_right (fun e2 => e1 (iff1.1 e2)), ite_eq_right e1, CR.mul_zero]

/-- At the cardinal powers `s = rκ`, `r < 4`, the conjugate is `dmat b` for `r` even and `dmat b⁻¹` for `r` odd. -/
theorem tmat_cardinal (F : Shell.Frame p κ g) (H : Root z p) {Gi : R} (hG : gsum z (1 : Shell p) * Gi = 1)
    {h : Shell p} (hh : (1 + 1) * h = 1) {b b' : Shell p} (hb : b * b' = 1) (x w : Shell p) :
    let i := Shell.Frame.quarterTurn g κ
    tmat z Gi i h g b κ (0 * κ) x w = dmat b x w ∧ tmat z Gi i h g b κ (1 * κ) x w = dmat b' x w ∧
    tmat z Gi i h g b κ (2 * κ) x w = dmat b x w ∧ tmat z Gi i h g b κ (3 * κ) x w = dmat b' x w := by
  intro i
  have hc := phi_cardinal F H hG hh
  have hGG := gi_sq F H hG
  have nn : (-1 : Shell p) * -1 = 1 := by rw [Shell.neg_mul_neg, Shell.one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- r = 0
    unfold tmat
    rw [Nat.zero_mul, Nat.sub_zero, mmul_congr (fun a c => rfl) (fun a c => mmul_congr (fun d e => rfl)
      (fun d e => (hc d e).2.2.2) a c) x w]
    show mmul imat (mmul (dmat b) imat) x w = dmat b x w
    rw [mmul_imat_left, mmul_imat_right]
  · -- r = 1
    unfold tmat
    have e3 : 4 * κ - 1 * κ = 3 * κ := by
      rw [Nat.one_mul, show 4 * κ = 3 * κ + κ from by rw [Nat.succ_mul], FRC.Nat.add_sub_cancel]
    rw [e3, Nat.one_mul, mmul_congr (fun a c => (hc a c).1) (fun a c => mmul_congr (fun d e => rfl)
      (fun d e => (hc d e).2.2.1) a c) x w]
    have inner : ∀ y, mmul (dmat b) (smul Gi (mmul (dmat (-1)) (wmat z))) y w = Gi * psi z (-1 * (b * y) * w) :=
      fun y => by rw [mmul_dmat_left]; show Gi * mmul (dmat (-1)) (wmat z) (b * y) w = _; rw [mmul_dmat_left]; rfl
    have e : ∀ y, smul Gi (wmat z) x y * mmul (dmat b) (smul Gi (mmul (dmat (-1)) (wmat z))) y w
        = Gi * Gi * (psi z (1 * x * y) * psi z (-1 * 1 * (b * y) * w)) := fun y => by
      rw [inner y, Shell.one_mul x, Shell.mul_one (-1 : Shell p)]
      show Gi * psi z (x * y) * (Gi * psi z (-1 * (b * y) * w)) = _
      rw [CR.mul_mul_mul_comm]
    show ssum (fun y => smul Gi (wmat z) x y * mmul (dmat b) (smul Gi (mmul (dmat (-1)) (wmat z))) y w) = _
    rw [ssum_congr e, ssum_mul_left, quarter_sum H hb 1 x w (Shell.one_mul 1), ← CR.mul_assoc, hGG, CR.one_mul]
    rfl
  · -- r = 2
    unfold tmat
    have e2 : 4 * κ - 2 * κ = 2 * κ := by
      rw [show 4 * κ = 2 * κ + 2 * κ from by rw [← FRC.Nat.add_mul], FRC.Nat.add_sub_cancel]
    rw [e2, mmul_congr (fun a c => (hc a c).2.1) (fun a c => mmul_congr (fun d e => rfl)
      (fun d e => (hc d e).2.1) a c) x w, mmul_dmat_left, dmat_mul]
    show (ind w (-1 * b * (-1 * x)) : R) = ind w (b * x)
    rw [Shell.neg_one_mul, Shell.neg_one_mul, Shell.neg_mul_neg]
  · -- r = 3
    unfold tmat
    have e1 : 4 * κ - 3 * κ = κ := by
      rw [show 4 * κ = 3 * κ + κ from by rw [Nat.succ_mul], FRC.Nat.add_sub_cancel_left]
    rw [e1, mmul_congr (fun a c => (hc a c).2.2.1) (fun a c => mmul_congr (fun d e => rfl)
      (fun d e => (hc d e).1) a c) x w]
    have e : ∀ y, smul Gi (mmul (dmat (-1)) (wmat z)) x y * mmul (dmat b) (smul Gi (wmat z)) y w
        = Gi * Gi * (psi z (-1 * x * y) * psi z (-1 * -1 * (b * y) * w)) := fun y => by
      rw [mmul_dmat_left, nn, Shell.one_mul]
      show Gi * mmul (dmat (-1)) (wmat z) x y * (Gi * psi z (b * y * w)) = _
      rw [mmul_dmat_left]
      show Gi * psi z (-1 * x * y) * (Gi * psi z (b * y * w)) = _
      rw [CR.mul_mul_mul_comm]
    show ssum (fun y => smul Gi (mmul (dmat (-1)) (wmat z)) x y * mmul (dmat b) (smul Gi (wmat z)) y w) = _
    rw [ssum_congr e, ssum_mul_left, quarter_sum H hb (-1) x w nn, ← CR.mul_assoc, hGG, CR.one_mul]
    rfl

/-- A matrix is monomial when each row has at most one nonzero entry. -/
def Monomial (T : Mat R p) : Prop := ∀ x, ∃ w0, ∀ w, w ≠ w0 → T x w = 0

/-- 42:C13 — **cardinal exclusivity of the Weil root.** For a dilation `dmat b` with `b² ≠ 1` and `0 ≤ s < 4κ`:
the conjugate `T_s = Φ^s (dmat b) Φ^{−s}` is monomial exactly when `κ` divides `s`; at `s = rκ` it is `dmat b` for
`r` even and `dmat b⁻¹` for `r` odd; otherwise every entry of `T_s` is a unit. Here `i = −g^κ` is the frame's
quarter-turn and `1 ≠ 0` in the ring. -/
theorem cardinal_exclusivity (F : Shell.Frame p κ g) (H : Root z p) {Gi : R} (hG : gsum z (1 : Shell p) * Gi = 1)
    (h10 : (1 : R) ≠ 0) {h : Shell p} (hh : (1 + 1) * h = 1) {b b' : Shell p} (hb : b * b' = 1) (hbb : b * b ≠ 1) :
    let i := Shell.Frame.quarterTurn g κ
    (∀ x w, tmat z Gi i h g b κ (0 * κ) x w = dmat b x w ∧ tmat z Gi i h g b κ (1 * κ) x w = dmat b' x w ∧
      tmat z Gi i h g b κ (2 * κ) x w = dmat b x w ∧ tmat z Gi i h g b κ (3 * κ) x w = dmat b' x w) ∧
    (∀ s, s < 4 * κ → s % κ ≠ 0 → ∀ x w, ∃ u, tmat z Gi i h g b κ s x w * u = 1) ∧
    (∀ s, s < 4 * κ → (Monomial (tmat z Gi i h g b κ s) ↔ s % κ = 0)) := by
  intro i
  have hi : i * i = -1 := F.quarter_turn_sq
  have card := fun x w => tmat_cardinal (z := z) F H hG hh hb x w
  have unit := fun s (hs : s < 4 * κ) (hsk : s % κ ≠ 0) x w =>
    tmat_unit F H hG hi hh hb hbb (Nat.le_of_lt hs) hsk x w
  refine ⟨card, unit, fun s hs => ⟨fun hm => ?_, fun hsk => ?_⟩⟩
  · -- a monomial conjugate sits at a cardinal power
    exact match Nat.decEq (s % κ) 0 with
      | isTrue e => e
      | isFalse e => by
          obtain ⟨w0, hw0⟩ := hm 0
          have hne : w0 + 1 ≠ w0 := fun e1 => F.one_ne_zero (by
            have e2 : w0 + 1 = w0 + 0 := by rw [e1, Shell.add_zero]
            have e3 := congrArg (fun t => -w0 + t) e2
            rw [← Shell.add_assoc, Shell.neg_add, Shell.zero_add, ← Shell.add_assoc, Shell.neg_add, Shell.zero_add] at e3
            exact e3)
          obtain ⟨u, hu⟩ := unit s hs e 0 (w0 + 1)
          rw [hw0 _ hne, CR.zero_mul] at hu
          exact absurd hu.symm h10
  · -- a cardinal power gives a dilation, which is monomial
    have hk := F.cap_pos
    obtain ⟨q, hq⟩ := FRC.Nat.mod_spec κ hk s
    rw [hsk, Nat.add_zero] at hq
    have hq4 : q < 4 := match Nat.lt_or_ge q 4 with
      | Or.inl h1 => h1
      | Or.inr h1 => absurd hs (by
          rw [hq, Nat.mul_comm 4 κ]
          exact Nat.not_lt.mpr (Nat.mul_le_mul_left κ h1))
    have hsq : s = q * κ := by rw [hq, Nat.mul_comm]
    have mono : ∀ c : Shell p, (∀ x w, tmat z Gi i h g b κ s x w = dmat c x w) → Monomial (tmat z Gi i h g b κ s) :=
      fun c hc x => ⟨c * x, fun w hw => by rw [hc]; exact ite_eq_right hw⟩
    rw [hsq]; rw [hsq] at mono
    exact match q with
      | 0 => mono b (fun x w => (card x w).1)
      | 1 => mono b' (fun x w => (card x w).2.1)
      | 2 => mono b (fun x w => (card x w).2.2.1)
      | 3 => mono b' (fun x w => (card x w).2.2.2)
      | n + 4 => absurd hq4 (Nat.not_lt.mpr (Nat.le_add_left 4 n))

end conj

end Cyclo
end FRC
