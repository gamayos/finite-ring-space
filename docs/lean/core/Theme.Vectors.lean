import FrcCore.Theme.Registered
import FrcCore.Theme.Steps

/-!
# FrcCore.Theme.Vectors — the vector forms of the generator, the drive and the registered domains (20-rh, 19 December 2026)

The statements of rows G5, G15, E15 and G22 on every vector and in every frame: the generator `H = −i(N + ½)` is skew for the
pairing `⟨v, w⟩ = Σ_{x≠0} v(x)w(x)` on the vectors with no constant part (G5) and self-adjoint for `[v, w] = Σ_{x≠0} v(x)w(x⁻¹)`
on every vector, with the frequencies as its spectrum (G15); the eigenvectors of the drive `(Dv)(x) = v(gx)` are the multiples of
the modes, `D` is not symmetric and `D + D⁻¹` is (E15); the inverse of a primitive root is a primitive root, all the frames
agree at a place of the time domain exactly at `0` and `2κ`, and a point of the orbital sphere stands for one residue in every
frame exactly on the prime meridian (G22 (vii), (viii)). No axioms.
-/

namespace FRC.Horizon

open FRC.Shell FRC.Shell.Frame

variable {p : Nat} [Pos p] {κ : Nat} {g : Shell p}

section vectors20261219

/-! ## The generator on vectors (20:G5, 20:G15) -/

/-- 20:G5 — the generator on vectors: with `H` acting on the mode coefficients by `c_k ↦ γ_k·c_k`,
`⟨Hv, w⟩ + ⟨v, Hw⟩ = −(γ_0 + γ_0)·c_0·d_0`. -/
theorem generator_skew_vector_const (F : Frame p κ g) (c d : Nat → Shell p) :
    pairing (modeVector (fun k => frequency g κ k * c k)) (modeVector d)
      + pairing (modeVector c) (modeVector (fun k => frequency g κ k * d k))
      = -((frequency g κ 0 + frequency g κ 0) * (c 0 * d 0)) := by
  rw [pairing_modes, pairing_modes, ← sum_add]
  have hterm : ∀ k m, frequency g κ k * c k * d m * gram p k m + c k * (frequency g κ m * d m) * gram p k m
      = c k * d m * ((frequency g κ k + frequency g κ m) * gram p k m) := fun k m =>
    RE.sound (look [frequency g κ k, frequency g κ m, c k, d m, gram p k m])
      (.add (.mul (.mul (.mul (.var 0) (.var 2)) (.var 3)) (.var 4))
        (.mul (.mul (.var 2) (.mul (.var 1) (.var 3))) (.var 4)))
      (.mul (.mul (.var 2) (.var 3)) (.mul (.add (.var 0) (.var 1)) (.var 4))) (by decide +kernel)
  have hout : sumRange (fun k => sumRange (fun m => frequency g κ k * c k * d m * gram p k m) (p - 1)
        + sumRange (fun m => c k * (frequency g κ m * d m) * gram p k m) (p - 1)) (p - 1)
      = sumRange (fun k => sumRange (fun m =>
          c k * d m * ((frequency g κ k + frequency g κ m) * gram p k m)) (p - 1)) (p - 1) :=
    sum_congr (p - 1) (fun k _ => by rw [← sum_add]; exact sum_congr (p - 1) (fun m _ => hterm k m))
  refine Eq.trans hout ?_
  have hk0 : ∀ k, k < p - 1 → k ≠ 0 →
      sumRange (fun m => c k * d m * ((frequency g κ k + frequency g κ m) * gram p k m)) (p - 1) = 0 :=
    fun k hk hne => sum_zero (p - 1) (fun m hm => by
      rw [generator_skew F hk hm (.inl (Nat.pos_of_ne_zero hne)), mul_zero])
  rw [sum_eq_single F.n_pos hk0]
  have hm0 : ∀ m, m < p - 1 → m ≠ 0 →
      c 0 * d m * ((frequency g κ 0 + frequency g κ m) * gram p 0 m) = 0 :=
    fun m hm hne => by rw [generator_skew F F.n_pos hm (.inr (Nat.pos_of_ne_zero hne)), mul_zero]
  rw [sum_eq_single F.n_pos hm0, gram_constant]
  exact RE.sound (look [frequency g κ 0, c 0, d 0])
    (.mul (.mul (.var 1) (.var 2)) (.mul (.add (.var 0) (.var 0)) (.neg .one)))
    (.neg (.mul (.add (.var 0) (.var 0)) (.mul (.var 1) (.var 2)))) (by decide +kernel)

/-- 20:G5 — `H` is skew for the pairing on the vectors with no constant part: `⟨Hv, w⟩ + ⟨v, Hw⟩ = 0` when `c_0 = 0`. -/
theorem generator_skew_vector (F : Frame p κ g) (c d : Nat → Shell p) (hc : c 0 = 0) :
    pairing (modeVector (fun k => frequency g κ k * c k)) (modeVector d)
      + pairing (modeVector c) (modeVector (fun k => frequency g κ k * d k)) = 0 := by
  rw [generator_skew_vector_const F c d, hc, zero_mul, mul_zero, neg_zero]

/-- The vector `w(x⁻¹)` of the mode coefficients `d`: `Σ_m d_m·x^(p − 1 − m)` at the label `x = l + 1`. -/
def invVector (d : Nat → Shell p) (l : Nat) : Shell p :=
  sumRange (fun m => d m * (ofNat (l + 1) : Shell p) ^ (p - 1 - m)) (p - 1)

/-- The value of `invVector` is the vector at the inverse: `x^(p − 1 − m)·x^m = 1` for `x ≠ 0`. -/
theorem invVector_inverse (F : Frame p κ g) (d : Nat → Shell p) {l m : Nat} (hl : l < p - 1) (hm : m ≤ p - 1) :
    (ofNat (l + 1) : Shell p) ^ (p - 1 - m) * (ofNat (l + 1) : Shell p) ^ m = 1 := by
  have hl1 : l + 1 < p := Nat.lt_of_lt_of_le (Nat.succ_lt_succ hl) (Nat.le_of_eq (FRC.Nat.sub_add_cancel
    (Nat.le_of_lt F.one_lt_p)))
  rw [← pow_add, FRC.Nat.sub_add_cancel hm]; exact unit_pow_card F (label_ne_zero (Nat.succ_pos l) hl1)

/-- The pairing `[v, w]` through the mode coefficients. -/
theorem inv_pairing_modes (c d : Nat → Shell p) :
    pairing (modeVector c) (invVector d)
      = sumRange (fun k => sumRange (fun m => c k * d m * gram p k (p - 1 - m)) (p - 1)) (p - 1) := by
  unfold pairing modeVector invVector gram
  have h1 : sumRange (fun l => sumRange (fun k => c k * (ofNat (l + 1) : Shell p) ^ k) (p - 1) *
        sumRange (fun m => d m * (ofNat (l + 1) : Shell p) ^ (p - 1 - m)) (p - 1)) (p - 1)
      = sumRange (fun l => sumRange (fun k => sumRange (fun m =>
          c k * (ofNat (l + 1) : Shell p) ^ k * (d m * (ofNat (l + 1) : Shell p) ^ (p - 1 - m))) (p - 1)) (p - 1))
          (p - 1) :=
    sum_congr (p - 1) (fun l _ => sum_mul_sum _ _ _ _)
  rw [h1, sum_comm]
  apply sum_congr; intro k _
  rw [sum_comm]
  apply sum_congr; intro m _
  rw [← sum_mul_left]
  apply sum_congr; intro l _
  exact mul_mul_mul_comm _ _ _ _

/-- 20:G15 — the generator is self-adjoint for `[v, w] = Σ_{x≠0} v(x)w(x⁻¹)` on every vector: `[Hv, w] = [v, Hw]`. -/
theorem generator_selfadjoint_vector (F : Frame p κ g) (c d : Nat → Shell p) :
    pairing (modeVector (fun k => frequency g κ k * c k)) (invVector d)
      = pairing (modeVector c) (invVector (fun m => frequency g κ m * d m)) := by
  rw [inv_pairing_modes, inv_pairing_modes]
  apply sum_congr; intro k hk
  apply sum_congr; intro m hm
  have hmm : m + (p - 1 - m) = p - 1 := FRC.Nat.add_sub_of_le (Nat.le_of_lt hm)
  have hm0 : 0 < p - 1 - m := Nat.pos_of_ne_zero (fun e => by
    rw [e, Nat.add_zero] at hmm; rw [hmm] at hm; exact Nat.lt_irrefl _ hm)
  have hsa := generator_selfadjoint F hk hmm hm0
  calc frequency g κ k * c k * d m * gram p k (p - 1 - m)
      = c k * d m * (frequency g κ k * gram p k (p - 1 - m)) :=
        RE.sound (look [frequency g κ k, c k, d m, gram p k (p - 1 - m)])
          (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3))
          (.mul (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 3))) (by decide +kernel)
    _ = c k * d m * (frequency g κ m * gram p k (p - 1 - m)) := by rw [hsa]
    _ = c k * (frequency g κ m * d m) * gram p k (p - 1 - m) :=
        RE.sound (look [frequency g κ m, c k, d m, gram p k (p - 1 - m)])
          (.mul (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 3)))
          (.mul (.mul (.var 1) (.mul (.var 0) (.var 2))) (.var 3)) (by decide +kernel)

/-- 20:G15 — the spectrum of the generator is the frequencies: if `γ_k·c_k = λ·c_k` for every count and `c_{k₀} ≠ 0`, then
`λ = γ_{k₀}`; and the modes are eigenvectors with the eigenvalues `γ_k`. -/
theorem generator_spectrum (F : Frame p κ g) {c : Nat → Shell p} {lam : Shell p} {k₀ : Nat}
    (h : ∀ k, k < p - 1 → frequency g κ k * c k = lam * c k) (hk₀ : k₀ < p - 1) (hc : c k₀ ≠ 0) :
    lam = frequency g κ k₀ := by
  have e := h k₀ hk₀
  rw [mul_comm (frequency g κ k₀), mul_comm lam] at e
  exact (F.mul_left_cancel hc e).symm

/-! ## The drive on vectors (20:E15) -/

/-- 20:E15 (ii) — the eigenvectors of the drive are the multiples of the modes. With the vector read on the phases (`v_l` the
value at `g^l`) and `(Dv)_l = v_{l+1 mod p−1}`: if `Dv = λv` and `v ≠ 0`, then `λ = g^k` for a count `k < p − 1` and
`v_l = v_0·(g^l)^k` at every place, the mode `k` times `v_0`. -/
theorem drive_eigen_mode (F : Frame p κ g) {v : Nat → Shell p} {lam : Shell p}
    (h : ∀ l, l < p - 1 → v ((l + 1) % (p - 1)) = lam * v l) {l₀ : Nat} (hl₀ : l₀ < p - 1) (hv : v l₀ ≠ 0) :
    ∃ k, k < p - 1 ∧ lam = g ^ k ∧ ∀ l, l < p - 1 → v l = v 0 * (g ^ l) ^ k := by
  have hp : p - 1 = (p - 2) + 1 := (FRC.Nat.sub_add_cancel (Nat.le_trans (by decide) F.two_lt_p |>
    fun h => (show 1 ≤ p - 1 from FRC.Nat.le_sub_of_add_le h))).symm
  -- `v_l = λ^l v_0` along the cycle
  have hpow : ∀ l, l < p - 1 → v l = lam ^ l * v 0 := by
    intro l
    induction l with
    | zero => intro _; rw [pow_zero, one_mul]
    | succ l ih =>
      intro hl
      have hl' : l < p - 1 := Nat.lt_of_succ_lt hl
      have e := h l hl'
      rw [FRC.Nat.mod_eq_of_lt hl] at e
      rw [e, ih hl', pow_succ, mul_comm (lam ^ l) lam, mul_assoc]
  have hv0 : v 0 ≠ 0 := fun e => hv (by rw [hpow l₀ hl₀, e, mul_zero])
  -- closing the cycle: `v_0 = λ^(p−1) v_0`
  have hlast : p - 2 < p - 1 := by rw [hp]; exact Nat.lt_succ_self _
  have hclose : v 0 = lam ^ (p - 1) * v 0 := by
    have e := h (p - 2) hlast
    have hmod : (p - 2 + 1) % (p - 1) = 0 := by rw [← hp]; exact FRC.Nat.mod_self _ F.n_pos
    rw [hmod, hpow (p - 2) hlast, ← mul_assoc, mul_comm lam (lam ^ (p - 2)), ← pow_succ, ← hp] at e
    exact e
  have hlam1 : lam ^ (p - 1) = 1 := by
    have e : v 0 * lam ^ (p - 1) = v 0 * 1 := by rw [mul_one, mul_comm]; exact hclose.symm
    exact F.mul_left_cancel hv0 e
  have hlam0 : lam ≠ 0 := fun e => F.one_ne_zero (by
    rw [← hlam1, e, hp, pow_succ, mul_zero])
  match F.eq_pow_of_ne_zero hlam0 with
  | ⟨k, hk, hgk⟩ =>
    refine ⟨k, hk, hgk.symm, fun l hl => ?_⟩
    rw [hpow l hl, ← hgk, ← pow_mul, ← pow_mul, Nat.mul_comm, mul_comm]

/-- 20:E15 (i) — `D + D⁻¹` is symmetric for the pairing: `⟨(D + D⁻¹)v, w⟩ = ⟨v, (D + D⁻¹)w⟩`. -/
theorem drive_sum_symmetric (F : Frame p κ g) (v w : Nat → Shell p) :
    sumRange (fun l => (v ((l + 1) % (p - 1)) + v ((l + (p - 2)) % (p - 1))) * w l) (p - 1)
      = sumRange (fun l => v l * (w ((l + 1) % (p - 1)) + w ((l + (p - 2)) % (p - 1)))) (p - 1) := by
  have e1 : ∀ l, l < p - 1 → (v ((l + 1) % (p - 1)) + v ((l + (p - 2)) % (p - 1))) * w l
      = v ((l + 1) % (p - 1)) * w l + w l * v ((l + (p - 2)) % (p - 1)) := fun l _ => by
    rw [right_distrib, mul_comm (v ((l + (p - 2)) % (p - 1)))]
  have e2 : ∀ l, l < p - 1 → v l * (w ((l + 1) % (p - 1)) + w ((l + (p - 2)) % (p - 1)))
      = w ((l + 1) % (p - 1)) * v l + v l * w ((l + (p - 2)) % (p - 1)) := fun l _ => by
    rw [left_distrib, mul_comm (v l) (w ((l + 1) % (p - 1)))]
  rw [sum_congr (p - 1) e1, sum_congr (p - 1) e2, sum_add, sum_add, drive_orthogonal F v w,
    ← drive_orthogonal F w v, add_comm]

/-- 20:E15 (i) — the drive is not symmetric: for the vectors `v` supported on the place `1` and `w` supported on the place `0`,
`⟨Dv, w⟩ = 1` and `⟨v, Dw⟩ = 0`. -/
theorem drive_not_symmetric (F : Frame p κ g) :
    ∃ v w : Nat → Shell p, sumRange (fun l => v ((l + 1) % (p - 1)) * w l) (p - 1)
      ≠ sumRange (fun l => v l * w ((l + 1) % (p - 1))) (p - 1) := by
  let v : Nat → Shell p := fun l => match l with | 1 => 1 | _ => 0
  let w : Nat → Shell p := fun l => match l with | 0 => 1 | _ => 0
  have h4 : 4 ≤ p - 1 := by rw [F.n_eq]; exact Nat.le_mul_of_pos_right 4 F.cap_pos
  refine ⟨v, w, fun e => ?_⟩
  have hL : sumRange (fun l => v ((l + 1) % (p - 1)) * w l) (p - 1) = 1 := by
    have hz : ∀ l, l < p - 1 → l ≠ 0 → v ((l + 1) % (p - 1)) * w l = 0 := fun l _ hne => by
      match l, hne with
      | l + 1, _ => show v ((l + 1 + 1) % (p - 1)) * 0 = 0; rw [mul_zero]
    rw [sum_eq_single F.n_pos hz]
    show v ((0 + 1) % (p - 1)) * 1 = 1
    rw [FRC.Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) h4)]
    show (1 : Shell p) * 1 = 1
    rw [mul_one]
  have hR : sumRange (fun l => v l * w ((l + 1) % (p - 1))) (p - 1) = 0 := by
    have hz : ∀ l, l < p - 1 → l ≠ 1 → v l * w ((l + 1) % (p - 1)) = 0 := fun l _ hne => by
      match l, hne with
      | 0, _ => show (0 : Shell p) * _ = 0; rw [zero_mul]
      | l + 2, _ => show (0 : Shell p) * _ = 0; rw [zero_mul]
    rw [sum_eq_single (Nat.lt_of_lt_of_le (by decide) h4) hz]
    show (1 : Shell p) * w ((1 + 1) % (p - 1)) = 0
    rw [FRC.Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) h4)]
    show (1 : Shell p) * 0 = 0
    rw [mul_zero]
  rw [hL, hR] at e
  exact F.one_ne_zero e

/-! ## Every frame (20:G22 (vii), (viii)) -/

/-- 20:G22 (iii) — the inverse `g^(4κ − 1)` of a primitive root is a primitive root. -/
theorem inverse_primitive (F : Frame p κ g) : IsPrimitive (g ^ (4 * κ - 1)) (p - 1) := by
  have h4 : 0 < 4 * κ := Nat.mul_pos (Nat.succ_pos 3) F.cap_pos
  have hgg : g ^ (4 * κ - 1) * g = 1 := by
    rw [← pow_succ, FRC.Nat.sub_add_cancel h4, ← F.n_eq, F.pow_n]
  refine ⟨by rw [pow_mul_comm, F.pow_n, one_pow], fun l hl hl0 h => F.prim.2 l hl hl0 ?_⟩
  calc g ^ l = (g ^ (4 * κ - 1)) ^ l * g ^ l := by rw [h, one_mul]
    _ = (g ^ (4 * κ - 1) * g) ^ l := (mul_pow _ _ _).symm
    _ = 1 := by rw [hgg, one_pow]

/-- 20:G22 — the frame of the inverse primitive root. -/
theorem inverse_frame (F : Frame p κ g) : Frame p κ (g ^ (4 * κ - 1)) := ⟨F.cap, F.cap_pos, inverse_primitive F⟩

/-- 20:G22 (vii) — all the frames of the shell assign every vector the same value at the place `m < 4κ` of the time domain
exactly when `m = 0` or `m = 2κ`. -/
theorem time_place_all_frames (F : Frame p κ g) {m : Nat} (hm : m < 4 * κ) :
    (∀ g' : Shell p, Frame p κ g' → ∀ v : Shell p → Shell p, v (g' ^ m) = v (g ^ m)) ↔ (m = 0 ∨ m = 2 * κ) := by
  constructor
  · intro h
    exact time_place_fixed F hm (h (g ^ (4 * κ - 1)) (inverse_frame F) (fun x => x)).symm
  · intro hm0 g' F' v
    match hm0 with
    | .inl e => rw [e, pow_zero, pow_zero]
    | .inr e => rw [e, F'.half_period, F.half_period]

/-- 20:G22 (viii) — a point `(a, m)` of the orbital sphere, `m < 4κ`, stands for the same residue `a·g^m` in every frame exactly
when it lies on the prime meridian: `a = 0`, `m = 0` or `m = 2κ`. -/
theorem sphere_point_all_frames (F : Frame p κ g) {a : Shell p} {m : Nat} (hm : m < 4 * κ) :
    (∀ g' : Shell p, Frame p κ g' → a * g' ^ m = a * g ^ m) ↔ (a = 0 ∨ m = 0 ∨ m = 2 * κ) := by
  constructor
  · intro h
    exact sphere_point_fixed F hm (h (g ^ (4 * κ - 1)) (inverse_frame F)).symm
  · intro h g' F'
    match h with
    | .inl e => rw [e, zero_mul, zero_mul]
    | .inr (.inl e) => rw [e, pow_zero, pow_zero]
    | .inr (.inr e) => rw [e, F'.half_period, F.half_period]

/-- 20:G22 (vii) — two frames with opposite quarter-turns give a position `n` of the momentum meridian the same value exactly
at the origin: `i·n = (−i)·n` exactly when `n = 0`. -/
theorem momentum_place_iff (F : Frame p κ g) {n : Shell p} :
    quarterTurn g κ * n = -quarterTurn g κ * n ↔ n = 0 :=
  ⟨momentum_place_fixed F, fun e => by rw [e, mul_zero, mul_zero]⟩

end vectors20261219

end FRC.Horizon
