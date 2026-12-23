import FrcCore.Theme.Reciprocity
import FrcCore.Theme.PrimeTwist
import FrcCore.Theme.GaussCRT
import FrcCore.Theme.PrimePower
import FrcCore.Theme.FrameSign

/-!
# The frame law of the sign: law (a)

The divisor roots of a frame, the squares of the Gauss sums on powers of two, on odd divisors and on every divisor
divisible by four, and law (a), `S(g)² = 2i` (row 42:C16). No axioms.
-/

set_option linter.unusedSectionVars false

namespace FRC
namespace Cyclo
namespace FrameLaw

open FRC.Cyclo.Prod FRC.Cyclo.GaussLemma

section shell
variable {p : Nat} [Pos p]

theorem rpow_eq (x : Shell p) : ∀ n, rpow x n = x ^ n
  | 0 => rfl
  | n + 1 => by rw [rpow_succ, rpow_eq x n]; rfl

theorem geo_id (b w : Shell p) : (b + -1) + (w + -1) * b = b * w + -1 :=
  Shell.Frame.RE.sound (Shell.Frame.look [b, w])
    (.add (.add (.var 0) (.neg .one)) (.mul (.add (.var 1) (.neg .one)) (.var 0)))
    (.add (.mul (.var 0) (.var 1)) (.neg .one)) (by decide +kernel)

theorem geo (w : Shell p) : ∀ n, (w + -1) * rsum (fun l => rpow w l) n = rpow w n + -1
  | 0 => by
    show (w + -1) * (0 : Shell p) = (1 : Shell p) + -1
    rw [Shell.mul_zero, Shell.add_neg]
  | n + 1 => by
    rw [rsum_succ, Shell.left_distrib, geo w n, rpow_succ]
    exact geo_id (rpow w n) w

variable {κ : Nat} {g : Shell p}

/-- `g^e` is a root of order `d` with the orthogonality relations modulo `d`, for `d e = 4κ`. -/
theorem frame_root_div (F : Shell.Frame p κ g) {d e : Nat} [Pos d] (hde : d * e = 4 * κ) : Root (rpow g e) d where
  pow_p := by rw [← rpow_mul, Nat.mul_comm, hde, rpow_eq, ← F.n_eq]; exact F.prim.1
  orth := fun a ha => by
    have hgn : rpow g (4 * κ) = 1 := by rw [rpow_eq, ← F.n_eq]; exact F.prim.1
    have hz : rpow (rpow g e) d = 1 := by rw [← rpow_mul, Nat.mul_comm, hde]; exact hgn
    have ex : ssum (fun x : Shell d => psi (rpow g e) (a * x)) = rsum (fun l => rpow (rpow (rpow g e) a.val) l) d := by
      unfold ssum
      refine rsum_congr d (fun l hl => ?_)
      show rpow (rpow g e) ((a.val * (l % d)) % d) = rpow (rpow (rpow g e) a.val) l
      rw [← rpow_mod hz, FRC.Nat.mod_eq_of_lt hl, rpow_mul]
    rw [ex]
    have hpos : 0 < a.val := match a, ha with
      | ⟨0, _⟩, ha => absurd (Shell.ext rfl) ha
      | ⟨k + 1, _⟩, _ => Nat.zero_lt_succ k
    have hw : rpow (rpow g e) a.val + -1 ≠ 0 := fun h0 => by
      have h1 : g ^ (e * a.val) = 1 := by rw [← rpow_eq, rpow_mul]; exact CR.eq_of_sub_eq_zero h0
      have h4 : 0 < 4 * κ := Nat.mul_pos (by decide) F.cap_pos
      have he : 0 < e := Nat.pos_of_ne_zero (fun e0 => by
        rw [e0, Nat.mul_zero] at hde
        exact absurd hde (Nat.ne_of_lt h4))
      have hlt : e * a.val < p - 1 := by
        rw [F.n_eq, ← hde, Nat.mul_comm e a.val]
        exact FRC.Nat.mul_lt_mul_of_lt_of_pos a.lt he
      exact F.prim.2 (e * a.val) hlt (Nat.mul_pos he hpos) h1
    have h0 : (rpow (rpow g e) a.val + -1) * rsum (fun l => rpow (rpow (rpow g e) a.val) l) d = 0 := by
      rw [geo, ← rpow_mul, Nat.mul_comm a.val d, rpow_mul, hz, one_rpow, Shell.add_neg]
    exact match F.mul_eq_zero h0 with
      | Or.inl h => absurd h hw
      | Or.inr h => h


/-! ### The square of a Gauss sum on a power of two -/

theorem rnat_mul {R : Type} [CRing R] (m : Nat) : ∀ n, (rnat (m * n) : R) = rnat m * rnat n
  | 0 => by show (0 : R) = rnat m * 0; rw [CR.mul_zero]
  | n + 1 => by rw [Nat.mul_succ, rnat_add, rnat_mul m n, rnat_succ, CR.left_distrib, CR.mul_one]

theorem base4_1 (w : Shell p) :
    (((((0 + 1) + (1 * w)) + 1) + (1 * w)) * ((((0 + 1) + (1 * w)) + 1) + (1 * w))) = ((((((((((0 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) * (1 * w)) + (((w * w) + 1) * (0 + ((((0 + 1) + 1) + 1) + 1)))) :=
  Shell.Frame.RE.sound (Shell.Frame.look [w]) (.mul (.add (.add (.add (.add .zero .one) (.mul .one (.var 0))) .one) (.mul .one (.var 0))) (.add (.add (.add (.add .zero .one) (.mul .one (.var 0))) .one) (.mul .one (.var 0)))) (.add (.mul (.add (.add (.add (.add (.add (.add (.add (.add .zero .one) .one) .one) .one) .one) .one) .one) .one) (.mul .one (.var 0))) (.mul (.add (.mul (.var 0) (.var 0)) .one) (.add .zero (.add (.add (.add (.add .zero .one) .one) .one) .one)))) (by decide +kernel)


theorem base8_1 (z : Shell p) :
    (((((((((0 + 1) + (1 * z)) + ((((1 * z) * z) * z) * z)) + (1 * z)) + 1) + (1 * z)) + ((((1 * z) * z) * z) * z)) + (1 * z)) * ((((((((0 + 1) + (1 * z)) + ((((1 * z) * z) * z) * z)) + (1 * z)) + 1) + (1 * z)) + ((((1 * z) * z) * z) * z)) + (1 * z))) = ((((((((((((((((((0 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) * (1 * (z * z))) + ((((z * z) * (z * z)) + 1) * (((0 + ((((((((0 + 1) + 1) + 1) + 1) * z) * z) * z) * z)) + (((((((((((((((((0 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) * z)) + ((((0 + 1) + 1) + 1) + 1)))) :=
  Shell.Frame.RE.sound (Shell.Frame.look [z]) (.mul (.add (.add (.add (.add (.add (.add (.add (.add .zero .one) (.mul .one (.var 0))) (.mul (.mul (.mul (.mul .one (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul .one (.var 0))) .one) (.mul .one (.var 0))) (.mul (.mul (.mul (.mul .one (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul .one (.var 0))) (.add (.add (.add (.add (.add (.add (.add (.add .zero .one) (.mul .one (.var 0))) (.mul (.mul (.mul (.mul .one (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul .one (.var 0))) .one) (.mul .one (.var 0))) (.mul (.mul (.mul (.mul .one (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul .one (.var 0)))) (.add (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .zero .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) (.mul .one (.mul (.var 0) (.var 0)))) (.mul (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))) .one) (.add (.add (.add .zero (.mul (.mul (.mul (.mul (.add (.add (.add (.add .zero .one) .one) .one) .one) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .zero .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) (.var 0))) (.add (.add (.add (.add .zero .one) .one) .one) .one)))) (by decide +kernel)





theorem base4_one (w : Shell p) (hr : w * w + 1 = 0) :
    gsum w (⟨1, by decide⟩ : Shell 4) * gsum w (⟨1, by decide⟩ : Shell 4) = rnat 8 * (1 * w) := by
  have key := base4_1 w
  rw [hr, Shell.zero_mul, Shell.add_zero] at key
  have e1 : gsum w (⟨1, by decide⟩ : Shell 4) = 0 + 1 + 1 * w + 1 + 1 * w := rfl
  have e2 : (rnat 8 : Shell p) = 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := rfl
  rw [e1, e2]; exact key

set_option maxHeartbeats 1000000 in
theorem base8_one (z : Shell p) (hr : z * z * (z * z) + 1 = 0) :
    gsum z (⟨1, by decide⟩ : Shell 8) * gsum z (⟨1, by decide⟩ : Shell 8) = rnat 16 * (1 * (z * z)) := by
  have key := base8_1 z
  rw [hr, Shell.zero_mul, Shell.add_zero] at key
  have e1 : gsum z (⟨1, by decide⟩ : Shell 8) =
      0 + 1 + 1 * z + 1 * z * z * z * z + 1 * z + 1 + 1 * z + 1 * z * z * z * z + 1 * z := rfl
  have e2 : (rnat 16 : Shell p) = 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := rfl
  rw [e1, e2]; exact key

theorem mul_rpow (a b : Shell p) : ∀ n, rpow (a * b) n = rpow a n * rpow b n
  | 0 => by show (1 : Shell p) = 1 * 1; rw [Shell.one_mul]
  | n + 1 => by rw [rpow_succ, rpow_succ, rpow_succ, mul_rpow a b n, Shell.mul_mul_mul_comm]

theorem neg_one_sq : rpow (-1 : Shell p) 2 = 1 := by
  show 1 * -1 * -1 = (1 : Shell p); rw [Shell.one_mul, Shell.neg_mul_neg, Shell.one_mul]

theorem odd_pow (u : Shell p) (hu : u * u = -1) {c : Nat} (hc : c % 2 = 1) : rpow u c * rpow u c = -1 := by
  rw [← mul_rpow, hu]
  match FRC.Nat.mod_spec 2 (by decide) c with
  | ⟨j, hj⟩ =>
    rw [hc] at hj
    rw [hj, rpow_add, rpow_mul, neg_one_sq, one_rpow, Shell.one_mul, rpow_one]

theorem gsum_unit {d : Nat} [Pos d] (z : Shell p) (hz : rpow z d = 1) (c : Shell d) (one : Shell d) (h1 : c * one = c) :
    gsum z c = gsum (rpow z c.val) one := by
  rw [FRC.Cyclo.FrameSign.gsum_pow hz, h1]

theorem neg_rel {u : Shell p} (h : u + 1 = 0) : u = -1 :=
  Shell.neg_unique (a := (1 : Shell p)) ((Shell.add_comm 1 u).trans h) (Shell.add_neg 1)

theorem four_id (w : Shell p) : rpow w 4 = w * w * (w * w) :=
  Shell.Frame.RE.sound (Shell.Frame.look [w]) (.mul (.mul (.mul (.mul .one (.var 0)) (.var 0)) (.var 0)) (.var 0))
    (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))) (by decide +kernel)

theorem base4 (w : Shell p) (hr : w * w + 1 = 0) (c : Shell 4) (hc : c.val % 2 = 1) :
    gsum w c * gsum w c = rnat 8 * rpow w c.val := by
  have hw : w * w = -1 := neg_rel hr
  have hz : rpow w 4 = 1 := by rw [four_id, hw, Shell.neg_mul_neg, Shell.one_mul]
  have hy : rpow w c.val * rpow w c.val + 1 = 0 := by rw [odd_pow w hw hc]; exact Shell.neg_add 1
  rw [gsum_unit w hz c ⟨1, by decide⟩ (Shell.mul_one c)]
  have h := base4_one _ hy
  rw [Shell.one_mul] at h
  exact h

theorem eight_id (z : Shell p) : rpow z 8 = z * z * (z * z) * (z * z * (z * z)) :=
  Shell.Frame.RE.sound (Shell.Frame.look [z])
    (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul .one (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0))
    (.mul (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))))
    (by decide +kernel)

theorem base8 (z : Shell p) (hr : z * z * (z * z) + 1 = 0) (c : Shell 8) (hc : c.val % 2 = 1) :
    gsum z c * gsum z c = rnat 16 * rpow (z * z) c.val := by
  have hw : z * z * (z * z) = -1 := neg_rel hr
  have hz : rpow z 8 = 1 := by rw [eight_id, hw, Shell.neg_mul_neg, Shell.one_mul]
  have hu := odd_pow (z * z) hw hc
  rw [mul_rpow] at hu
  have hy : rpow z c.val * rpow z c.val * (rpow z c.val * rpow z c.val) + 1 = 0 := by
    rw [Shell.mul_mul_mul_comm, hu]; exact Shell.neg_add 1
  rw [gsum_unit z hz c ⟨1, by decide⟩ (Shell.mul_one c), mul_rpow]
  have h := base8_one _ hy
  rw [Shell.one_mul] at h
  exact h

theorem quarter_sq (F : Shell.Frame p κ g) : rpow g κ * rpow g κ = -1 := by
  rw [← rpow_add, rpow_eq, ← Nat.two_mul]; exact F.half_period

theorem quarter_rel (F : Shell.Frame p κ g) : rpow g κ * rpow g κ + 1 = 0 := by
  rw [quarter_sq F]; exact Shell.neg_add 1

theorem frame_one (F : Shell.Frame p κ g) : rpow g (4 * κ) = 1 := by
  rw [rpow_eq, ← F.n_eq]; exact F.prim.1

theorem quarter_four (F : Shell.Frame p κ g) : rpow (rpow g κ) 4 = 1 := by
  rw [← rpow_mul, Nat.mul_comm]; exact frame_one F

theorem sq_four (a b W : Shell p) : a * a * (a * b * W) = a * (a * a * b) * W :=
  Shell.Frame.RE.sound (Shell.Frame.look [a, b, W])
    (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.var 0) (.var 1)) (.var 2)))
    (.mul (.mul (.var 0) (.mul (.mul (.var 0) (.var 0)) (.var 1))) (.var 2)) (by decide +kernel)

/-- For a frame `g` of `p = 4κ + 1`, `d = 2^{a+2}` and `e d = 4κ`, the Gauss sum of `ζ = g^e` on `d` at an
odd `c` squares to `2d · (g^κ)^c`. -/
theorem two_square (F : Shell.Frame p κ g) : ∀ (a : Nat) {d e : Nat} [Pos d], d = 4 * 2 ^ a → e * d = 4 * κ →
    ∀ c : Shell d, c.val % 2 = 1 →
    gsum (rpow g e) c * gsum (rpow g e) c = rnat (2 * d) * rpow (rpow g κ) c.val
  | 0, d, e, _, hd, he, c, hc => by
    subst hd
    have he' : e = κ := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) ((Nat.mul_comm 4 e).trans he)
    subst he'
    exact base4 (rpow g e) (quarter_rel F) c hc
  | 1, d, e, _, hd, he, c, hc => by
    subst hd
    have hk : κ = e + e := (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      ((show 4 * (e + e) = e * (4 * 2 ^ 1) by rw [← Nat.two_mul, ← Nat.mul_assoc, Nat.mul_comm]).trans he)).symm
    subst hk
    have hr := quarter_rel F
    rw [rpow_add] at hr ⊢
    exact base8 (rpow g e) hr c hc
  | a + 2, d, e, _, hd, he, c, hc => by
    have hPL : Pos (2 * 2 ^ a) := ⟨Nat.mul_pos (by decide) (Nat.pos_pow_of_pos a (by decide))⟩
    have hPM : Pos (4 * 2 ^ a) := ⟨Nat.mul_pos (by decide) (Nat.pos_pow_of_pos a (by decide))⟩
    have hM : 4 * 2 ^ a = 2 * (2 * 2 ^ a) := show 2 * 2 * 2 ^ a = 2 * (2 * 2 ^ a) from Nat.mul_assoc 2 2 _
    have hm : d = 4 * (4 * 2 ^ a) := by
      rw [hd]; show 4 * (2 ^ a * 2 * 2) = 4 * (4 * 2 ^ a)
      rw [Nat.mul_assoc, Nat.mul_comm (2 ^ a)]
    have hz : rpow (rpow g e) d = 1 := by rw [← rpow_mul, he]; exact frame_one F
    have H4 : Root (rpow (rpow g e) (4 * 2 ^ a)) 4 := by
      rw [← rpow_mul]
      refine frame_root_div F ?_
      rw [Nat.mul_left_comm, ← hm]; exact he
    have step := FRC.Cyclo.PrimePower.gauss_two (K := 2 ^ a) rfl hM hm hz H4 hc
    have hc' : (Shell.ofNat c.val : Shell (4 * 2 ^ a)).val % 2 = 1 :=
      (FRC.Cyclo.GaussCRT.modmod1 hM c.val).trans hc
    have he' : e * 4 * (4 * 2 ^ a) = 4 * κ := by rw [Nat.mul_assoc, ← hm]; exact he
    have ih := two_square F a rfl he' (Shell.ofNat c.val) hc'
    rw [← rpow_mul] at step
    have hw : rpow (rpow g κ) (4 * 2 ^ a) = 1 := by rw [rpow_mul, quarter_four F, one_rpow]
    have hmod : rpow (rpow g κ) (Shell.ofNat c.val : Shell (4 * 2 ^ a)).val = rpow (rpow g κ) c.val :=
      (rpow_mod hw c.val).symm
    have h4 : (rnat 4 : Shell p) = rnat 2 * rnat 2 := rnat_mul 2 2
    have h2d : (rnat (2 * d) : Shell p) = rnat 2 * (rnat 2 * rnat 2 * rnat (4 * 2 ^ a)) := by
      rw [hm, rnat_mul, rnat_mul 4, h4]
    have h2M : (rnat (2 * (4 * 2 ^ a)) : Shell p) = rnat 2 * rnat (4 * 2 ^ a) := rnat_mul 2 _
    rw [step, Shell.mul_mul_mul_comm, ih, hmod, h2M, h2d]
    exact sq_four _ _ _

/-! ### The square of a Gauss sum on an odd prime divisor of `4κ` -/

theorem leg_neg_one {q h : Nat} [Pos q] (hq : FRC.Nat.isPrime q) (hh : q = h + h + 1) :
    (FRC.Cyclo.PrimeTwist.leg h (-1 : Shell q) : Shell p) = rpow (-1 : Shell p) h := by
  unfold FRC.Cyclo.PrimeTwist.leg
  rw [ite_eq_right (Shell.Prime.neg_one_ne_zero hq), FRC.Cyclo.Reciprocity.neg_one_pow h, rpow_eq,
    FRC.Cyclo.Reciprocity.neg_one_pow h]
  exact match FRC.Nat.mod_two_cases h with
    | Or.inl h0 => by rw [ite_eq_left h0, ite_eq_left rfl, ite_eq_left h0]
    | Or.inr h1 => by
        have hn : ¬ h % 2 = 0 := by rw [h1]; decide
        rw [ite_eq_right hn, ite_eq_right (Shell.Prime.neg_one_ne_one (FRC.Cyclo.Reciprocity.two_lt_of hq hh)),
          ite_eq_right hn]

/-- For an odd prime `q = 2h + 1` with `e q = 4κ` and `c ≠ 0` in `Shell q`,
`S_q(c; g^e)² = (−1)^h q`. -/
theorem prime_square (F : Shell.Frame p κ g) {q h e : Nat} [Pos q] (hq : FRC.Nat.isPrime q) (hh : q = h + h + 1)
    (he : e * q = 4 * κ) {c : Shell q} (hc : c ≠ 0) :
    gsum (rpow g e) c * gsum (rpow g e) c = rpow (-1 : Shell p) h * rnat q := by
  have H : Root (rpow g e) q := frame_root_div F (by rw [Nat.mul_comm]; exact he)
  rw [FRC.Cyclo.PrimeTwist.gauss_twist hq hh H hc, Shell.mul_mul_mul_comm,
    FRC.Cyclo.PrimeTwist.leg_sq hq hh hc, Shell.one_mul, FRC.Cyclo.PrimeTwist.gauss_square hq hh H, leg_neg_one hq hh]

/-! ### The residue sign of an odd modulus -/

/-- The sign of an odd modulus: `1` if `m ≡ 1 (mod 4)` and `−1` otherwise. -/
def sgn4 (m : Nat) : Shell p := if m % 4 = 1 then 1 else -1

theorem mod4_of_odd {a : Nat} (ha : a % 2 = 1) : a % 4 = 1 ∨ a % 4 = 3 := by
  have h1 : a % 4 % 2 = 1 := (FRC.Cyclo.GaussCRT.modmod1 (n1 := 2) (n2 := 2) (m := 4) rfl a).trans ha
  have h2 : a % 4 < 4 := Nat.mod_lt a (by decide)
  generalize a % 4 = r at h1 h2 ⊢
  match r, h2 with
  | 0, _ => exact absurd h1 (by decide)
  | 1, _ => exact Or.inl rfl
  | 2, _ => exact absurd h1 (by decide)
  | 3, _ => exact Or.inr rfl
  | k + 4, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 4 k))

theorem sgn4_mul {a b : Nat} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    (sgn4 (a * b) : Shell p) = sgn4 a * sgn4 b := by
  unfold sgn4
  rw [FRC.Nat.mul_mod a b 4 (by decide)]
  exact match mod4_of_odd ha, mod4_of_odd hb with
    | Or.inl h, Or.inl h' => by rw [h, h']; show (1 : Shell p) = 1 * 1; exact (Shell.one_mul 1).symm
    | Or.inl h, Or.inr h' => by rw [h, h']; show (-1 : Shell p) = 1 * -1; exact (Shell.one_mul _).symm
    | Or.inr h, Or.inl h' => by rw [h, h']; show (-1 : Shell p) = -1 * 1; exact (Shell.mul_one _).symm
    | Or.inr h, Or.inr h' => by
        rw [h, h']; show (1 : Shell p) = -1 * -1; rw [Shell.neg_mul_neg, Shell.one_mul]

theorem sgn4_sq {a : Nat} (ha : a % 2 = 1) : (sgn4 a : Shell p) * sgn4 a = 1 := by
  unfold sgn4
  exact match mod4_of_odd ha with
    | Or.inl h => by rw [h]; show (1 : Shell p) * 1 = 1; exact Shell.one_mul 1
    | Or.inr h => by rw [h]; show (-1 : Shell p) * -1 = 1; rw [Shell.neg_mul_neg, Shell.one_mul]

/-- For an odd prime `q = 2h + 1`, the sign `sgn4 q` is `(−1)^h`. -/
theorem sgn4_half {q h : Nat} (hh : q = h + h + 1) : (sgn4 q : Shell p) = rpow (-1 : Shell p) h := by
  unfold sgn4
  rw [rpow_eq, FRC.Cyclo.Reciprocity.neg_one_pow h]
  have e1 : q % 4 = (h % 4 + h % 4 + 1) % 4 := by
    rw [hh, FRC.Nat.add_mod (h + h) 1 4 (by decide), FRC.Nat.add_mod h h 4 (by decide),
      FRC.Nat.add_mod (h % 4 + h % 4) 1 4 (by decide), FRC.Nat.add_mod (h % 4) (h % 4) 4 (by decide),
      FRC.Nat.mod_mod h 4 (by decide)]
  have e2 : h % 2 = h % 4 % 2 := (FRC.Cyclo.GaussCRT.modmod1 (n1 := 2) (n2 := 2) (m := 4) rfl h).symm
  rw [e1, e2]
  have ht : h % 4 < 4 := Nat.mod_lt h (by decide)
  generalize h % 4 = t at ht ⊢
  match t, ht with
  | 0, _ => show (1 : Shell p) = 1; rfl
  | 1, _ => show (-1 : Shell p) = -1; rfl
  | 2, _ => show (1 : Shell p) = 1; rfl
  | 3, _ => show (-1 : Shell p) = -1; rfl
  | k + 4, h' => exact absurd h' (Nat.not_lt_of_le (Nat.le_add_left 4 k))

/-- The prime piece in the form of the residue sign: `S_q(c; g^e)² = sgn4(q) · q`. -/
theorem prime_square_sgn (F : Shell.Frame p κ g) {q h e : Nat} [Pos q] (hq : FRC.Nat.isPrime q)
    (hh : q = h + h + 1) (he : e * q = 4 * κ) {c : Shell q} (hc : c ≠ 0) :
    gsum (rpow g e) c * gsum (rpow g e) c = sgn4 q * rnat q := by
  rw [prime_square F hq hh he hc, sgn4_half hh]

/-! ### Units under reduction, the Bezout certificate -/

section transfer
variable {m N k : Nat} [Pos m] [Pos N] [Pos k] (hm : m = N * k)
include hm

theorem red_mul (a b : Shell m) :
    (Shell.ofNat (a * b).val : Shell N) = Shell.ofNat a.val * Shell.ofNat b.val :=
  Shell.ext (by
    show a.val * b.val % m % N = a.val % N * (b.val % N) % N
    rw [FRC.Cyclo.GaussCRT.modmod1 hm, FRC.Nat.mul_mod _ _ N Pos.pos])

theorem red_one : (Shell.ofNat (1 : Shell m).val : Shell N) = 1 :=
  Shell.ext (by show 1 % m % N = 1 % N; rw [FRC.Cyclo.GaussCRT.modmod1 hm])

/-- A unit modulo `m` reduces to a unit modulo every divisor `N` of `m`. -/
theorem red_unit {c c' : Shell m} (h : c * c' = 1) :
    (Shell.ofNat c.val : Shell N) * Shell.ofNat c'.val = 1 := by
  rw [← red_mul hm, h, red_one hm]

end transfer

/-- A unit modulo `m` is nonzero modulo every prime divisor `q` of `m`. -/
theorem unit_ne_zero {m q k : Nat} [Pos m] [Pos q] [Pos k] (hm : m = q * k) (hq : FRC.Nat.isPrime q)
    {c c' : Shell m} (h : c * c' = 1) : (Shell.ofNat c.val : Shell q) ≠ 0 := fun h0 => by
  have hu := red_unit hm h
  rw [h0, Shell.zero_mul] at hu
  exact Shell.Prime.one_ne_zero hq hu.symm

/-- The Chinese remainder certificate: `X ≡ 1` modulo a prime `q` and modulo `N` with `q ∤ N` gives `X ≡ 1`
modulo `q N`. -/
theorem crt_one {q N : Nat} (hq : FRC.Nat.isPrime q) (hN : 0 < N) (hqN : N % q ≠ 0) (X : Nat)
    (h1 : X % q = 1 % q) (h2 : X % N = 1 % N) : X % (q * N) = 1 % (q * N) := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide) hq.1
  match FRC.Nat.mod_spec N hN X with
  | ⟨j, hj⟩ =>
    rw [h2] at hj
    match Nat.lt_or_ge 1 N with
    | Or.inr hle =>
      have hN1 : N = 1 := Nat.le_antisymm hle hN
      subst hN1
      rw [Nat.mul_one]; exact h1
    | Or.inl hlt =>
      rw [FRC.Nat.mod_eq_of_lt hlt] at hj
      have hq1 : 1 % q = 1 := FRC.Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) hq.1)
      have hr : (N * j) % q = 0 := by
        have e0 : (N * j % q + 1 % q) % q = 1 % q := by
          rw [← FRC.Nat.add_mod (N * j) 1 q hq0, ← hj]; exact h1
        have e : (N * j % q + 1) % q = 1 := by rw [hq1] at e0; exact e0
        have hlt' : N * j % q < q := Nat.mod_lt _ hq0
        match Nat.lt_or_ge (N * j % q + 1) q with
        | Or.inl hl =>
          rw [FRC.Nat.mod_eq_of_lt hl] at e
          exact Nat.add_right_cancel (e.trans (Nat.zero_add 1).symm)
        | Or.inr hg =>
          have eq : N * j % q + 1 = q := Nat.le_antisymm hlt' hg
          rw [eq, FRC.Nat.mod_self q hq0] at e
          exact absurd e (by decide)
      match FRC.Nat.prime_mul_mod hq hr with
      | Or.inl h => exact absurd h hqN
      | Or.inr h =>
        match FRC.Nat.mod_spec q hq0 j with
        | ⟨i, hi⟩ =>
          rw [h, Nat.add_zero] at hi
          have hX : X = q * N * i + 1 := by
            rw [hj, hi, ← Nat.mul_assoc, Nat.mul_comm N q]
          rw [hX, FRC.Nat.add_mul_mod_self_left 1 i (q * N) (Nat.mul_pos hq0 hN)]

/-! ### The square of a Gauss sum on an odd divisor of `4κ` -/

theorem prime_div_eq {q d : Nat} (hq : FRC.Nat.isPrime q) (h2 : 2 ≤ d) (hd : q % d = 0) : d = q :=
  match Nat.lt_trichotomy d q with
  | Or.inl h => absurd hd (hq.2 d h h2)
  | Or.inr (Or.inl h) => h
  | Or.inr (Or.inr h) => by
    rw [FRC.Nat.mod_eq_of_lt h] at hd
    exact absurd (hd ▸ hq.1) (by decide)

theorem odd_of_mul_left {a b : Nat} (h : (a * b) % 2 = 1) : a % 2 = 1 :=
  match FRC.Nat.mod_two_cases a with
  | Or.inr h1 => h1
  | Or.inl h0 => by
    rw [FRC.Nat.mul_mod a b 2 (by decide), h0, Nat.zero_mul] at h
    exact absurd h (by decide)

theorem sq_odd {q : Nat} (hq : q % 2 = 1) : (q * q) % 2 = 1 := by
  rw [FRC.Nat.mul_mod q q 2 (by decide), hq]

theorem one_case (z : Shell p) (c : Shell 1) : gsum z c * gsum z c = sgn4 1 * rnat 1 :=
  match c with
  | ⟨0, _⟩ => by
    show (0 + 1 : Shell p) * (0 + 1) = 1 * (0 + 1)
    rw [Shell.zero_add, Shell.one_mul]
  | ⟨k + 1, h⟩ => absurd h (Nat.not_lt_of_le (Nat.le_add_left 1 k))

theorem unit_mul {n : Nat} [Pos n] {x x' y y' : Shell n} (hx : x * x' = 1) (hy : y * y' = 1) :
    x * y * (x' * y') = 1 := by
  rw [Shell.mul_mul_mul_comm, hx, hy, Shell.one_mul]

theorem red_val {n : Nat} [Pos n] (a b : Nat) : (Shell.ofNat (a * b) : Shell n) = Shell.ofNat a * Shell.ofNat b :=
  Shell.ext (by show a * b % n = a % n * (b % n) % n; exact FRC.Nat.mul_mod a b n Pos.pos)

theorem rearr (a b c d : Shell p) : a * a * (b * c) = b * (c * (a * a)) :=
  Shell.Frame.RE.sound (Shell.Frame.look [a, b, c])
    (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 2))) (.mul (.var 1) (.mul (.var 2) (.mul (.var 0) (.var 0))))
    (by decide +kernel)

/-- For odd `m`, `e m = 4κ` and a unit `c` modulo `m`, `S_m(c; g^e)² = sgn4(m) · m`. -/
theorem odd_square (F : Shell.Frame p κ g) : ∀ (B m : Nat) {e : Nat} [Pos m], m ≤ B → m % 2 = 1 → e * m = 4 * κ →
    ∀ c c' : Shell m, c * c' = 1 → gsum (rpow g e) c * gsum (rpow g e) c = sgn4 m * rnat m
  | 0, m, e, _, hB, _, _, _, _, _ => absurd (Nat.le_antisymm hB (Nat.zero_le m) ▸ (Pos.pos : 0 < m)) (Nat.lt_irrefl 0)
  | B + 1, m, e, _, hB, hodd, he, c, c', hcc => by
    have hm0 : 0 < m := Pos.pos
    match Nat.lt_or_ge 1 m with
    | Or.inr hle =>
      have hm1 : m = 1 := Nat.le_antisymm hle hm0
      subst hm1
      exact one_case _ c
    | Or.inl hlt =>
      match FRC.Cyclo.GaussCRT.prime_factor m m (Nat.le_refl m) hlt with
      | ⟨q, _, hq, hqm⟩ =>
        have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide) hq.1
        have _ : Pos q := ⟨hq0⟩
        match FRC.Nat.mod_spec q hq0 m with
        | ⟨N, hN⟩ =>
          rw [hqm, Nat.add_zero] at hN
          -- hN : m = q * N
          have hNpos : 0 < N := Nat.pos_of_ne_zero (fun h0 => by
            rw [h0, Nat.mul_zero] at hN; exact absurd (hN ▸ hm0) (Nat.lt_irrefl 0))
          have _ : Pos N := ⟨hNpos⟩
          have hqodd : q % 2 = 1 := odd_of_mul_left (hN ▸ hodd)
          have hNodd : N % 2 = 1 := odd_of_mul_left ((Nat.mul_comm q N) ▸ hN ▸ hodd)
          match FRC.Nat.mod_spec 2 (by decide) q with
          | ⟨h, hh2⟩ =>
            rw [hqodd] at hh2
            have hh : q = h + h + 1 := by rw [hh2, Nat.two_mul]
            have hNm : N < m := by
              rw [hN]
              exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hNpos)
                ((Nat.two_mul N) ▸ Nat.mul_le_mul_right N hq.1)
            have hNB : N ≤ B := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hNm hB)
            have hz : rpow (rpow g e) m = 1 := by rw [← rpow_mul, he]; exact frame_one F
            have hcq := unit_ne_zero hN hq hcc
            match Nat.decEq (N % q) 0 with
            | isFalse hqN =>
              -- q ∥ m: the Chinese remainder split
              have hmN : m = N * q := hN.trans (Nat.mul_comm q N)
              match FRC.Cyclo.GaussCRT.coprime_unit hq0 (c := N) (fun d h2 hd => by
                    rw [prime_div_eq hq h2 hd]; exact hqN),
                  FRC.Cyclo.GaussCRT.coprime_unit hNpos (c := q) (fun d h2 hd hdq => by
                    rw [prime_div_eq hq h2 hdq] at hd; exact hqN hd) with
              | ⟨t, _, ht⟩, ⟨s, _, hs⟩ =>
                have ht' : (Shell.ofNat (N * t) : Shell q) = 1 := Shell.ext ht
                have hs' : (Shell.ofNat (q * s) : Shell N) = 1 := Shell.ext hs
                have hb : (Shell.ofNat (N * t + q * s) : Shell m) = 1 := Shell.ext (by
                  show (N * t + q * s) % m = 1 % m
                  rw [hN]
                  refine crt_one hq hNpos (fun h0 => hqN h0) _ ?_ ?_
                  · rw [Nat.add_comm, FRC.Nat.add_mul_mod_self_left (N * t) s q hq0]; exact ht
                  · rw [FRC.Nat.add_mul_mod_self_left (q * s) t N hNpos]; exact hs)
                have split := FRC.Cyclo.GaussCRT.gauss_crt hN ht' hs' hb hz c
                rw [split, Shell.mul_mul_mul_comm, ← rpow_mul, ← rpow_mul]
                -- the prime piece
                have hNq : (Shell.ofNat N : Shell q) * Shell.ofNat t = 1 := by rw [← red_val]; exact ht'
                have hA : (Shell.ofNat (c.val * N) : Shell q) ≠ 0 := fun h0 => by
                  have hu := unit_mul (red_unit hN hcc) hNq
                  rw [← red_val, h0, Shell.zero_mul] at hu
                  exact Shell.Prime.one_ne_zero hq hu.symm
                have heq : e * N * q = 4 * κ := by rw [Nat.mul_assoc, Nat.mul_comm N q, ← hN]; exact he
                rw [prime_square_sgn F hq hh heq hA]
                -- the piece on N
                have hqN' : (Shell.ofNat q : Shell N) * Shell.ofNat s = 1 := by rw [← red_val]; exact hs'
                have hu2 := unit_mul (red_unit hmN hcc) hqN'
                rw [← red_val] at hu2
                have heN : e * q * N = 4 * κ := by rw [Nat.mul_assoc, ← hN]; exact he
                rw [odd_square F B N hNB hNodd heN _ _ hu2]
                have key : sgn4 q * rnat q * (sgn4 N * rnat N) = (sgn4 m * rnat m : Shell p) := by
                  rw [hN, sgn4_mul hqodd hNodd, rnat_mul, Shell.mul_mul_mul_comm]
                exact key
            | isTrue hqN =>
              -- q² ∣ m: the prime-power reduction
              match FRC.Nat.mod_spec q hq0 N with
              | ⟨N', hN'⟩ =>
                rw [hqN, Nat.add_zero] at hN'
                have hN'pos : 0 < N' := Nat.pos_of_ne_zero (fun h0 => by
                  rw [h0, Nat.mul_zero] at hN'; exact absurd (hN' ▸ hNpos) (Nat.lt_irrefl 0))
                have _ : Pos N' := ⟨hN'pos⟩
                have _ : Pos (q * N') := ⟨Nat.mul_pos hq0 hN'pos⟩
                have hm2 : m = q * N' * q := by rw [hN, hN', Nat.mul_comm q (q * N')]
                have Hq : Root (rpow (rpow g e) (q * N')) q := by
                  rw [← rpow_mul]
                  refine frame_root_div F ?_
                  rw [Nat.mul_comm q, Nat.mul_assoc, ← hm2]; exact he
                have red := FRC.Cyclo.PrimePower.gauss_ppow hq hh rfl hm2 hz Hq hcq
                rw [red, Shell.mul_mul_mul_comm, ← rpow_mul]
                have hmN' : m = N' * (q * q) := by rw [hm2, Nat.mul_comm (q * N') q, ← Nat.mul_assoc, Nat.mul_comm]
                have _ : Pos (q * q) := ⟨Nat.mul_pos hq0 hq0⟩
                have hu := red_unit hmN' hcc
                have hN'odd : N' % 2 = 1 := odd_of_mul_left ((Nat.mul_comm q N') ▸ hN' ▸ hNodd)
                have hN'm : N' < m := Nat.lt_of_le_of_lt (by
                  rw [hN']; exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul N').symm)
                    (Nat.mul_le_mul_right N' (Nat.le_trans (by decide) hq.1))) hNm
                have hN'B : N' ≤ B := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hN'm hB)
                have he' : e * (q * q) * N' = 4 * κ := by rw [Nat.mul_assoc, Nat.mul_comm (q * q), ← hmN']; exact he
                rw [odd_square F B N' hN'B hN'odd he' _ _ hu]
                have key : rnat q * rnat q * (sgn4 N' * rnat N') = (sgn4 m * rnat m : Shell p) := by
                  rw [hmN', sgn4_mul hN'odd (sq_odd hqodd), sgn4_mul hqodd hqodd, sgn4_sq hqodd, Shell.mul_one,
                    rnat_mul, rnat_mul]
                  exact rearr _ _ _ 0
                exact key

/-! ### Law (a), `S(g)² = 2i` -/

theorem dvd_mod {x e r : Nat} (hr : 0 < r) (hE : 0 < e) (he : x % e = 0) (hr' : e % r = 0) : x % r = 0 :=
  match FRC.Nat.mod_spec e hE x, FRC.Nat.mod_spec r hr e with
  | ⟨u, hu⟩, ⟨v, hv⟩ => by
    rw [he, Nat.add_zero] at hu
    rw [hr', Nat.add_zero] at hv
    have h0 := FRC.Nat.add_mul_mod_self_left 0 (v * u) r hr
    rw [Nat.add_zero] at h0
    rw [hu, hv, Nat.mul_assoc]
    exact h0.trans (Nat.zero_mod r)

theorem pow2_prime {r : Nat} (hr : FRC.Nat.isPrime r) : ∀ k, (2 ^ k) % r = 0 → r = 2
  | 0, h => by
    rw [FRC.Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) hr.1)] at h
    exact absurd h (by decide)
  | k + 1, h =>
    match FRC.Nat.prime_mul_mod hr (show 2 ^ k * 2 % r = 0 from h) with
    | Or.inl h1 => pow2_prime hr k h1
    | Or.inr h2 => prime_div_eq (q := 2) (by decide) hr.1 h2

theorem odd_not_two_part {q : Nat} (hq : FRC.Nat.isPrime q) (hqodd : q % 2 = 1) (a N : Nat) (hN : N % q ≠ 0) :
    (4 * 2 ^ a * N) % q ≠ 0 := fun h =>
  match FRC.Nat.prime_mul_mod hq h with
  | Or.inr h2 => hN h2
  | Or.inl h1 => by
    have e : 4 * 2 ^ a = 2 ^ (a + 2) := by
      show 4 * 2 ^ a = 2 ^ a * 2 * 2
      rw [Nat.mul_assoc, Nat.mul_comm]
    rw [e] at h1
    have h2 := pow2_prime hq (a + 2) h1
    rw [h2] at hqodd
    exact absurd hqodd (by decide)

theorem pow_twist (w : Shell p) (hw : w * w = -1) {c q : Nat} (hc : c % 2 = 1) (hq : q % 2 = 1) :
    rpow w (c * q) = sgn4 q * rpow w c := by
  have h4 : rpow w 4 = 1 := by rw [four_id, hw, Shell.neg_mul_neg, Shell.one_mul]
  match FRC.Nat.mod_spec 4 (by decide) q with
  | ⟨j, hj⟩ =>
    have base : rpow w (c * q) = rpow w (c * (q % 4)) := by
      have e : c * q = 4 * (c * j) + c * (q % 4) := by
        rw [Nat.mul_left_comm, ← Nat.left_distrib, ← hj]
      rw [e, rpow_add, rpow_mul w 4, h4, one_rpow, Shell.one_mul]
    rw [base]
    unfold sgn4
    exact match mod4_of_odd hq with
      | Or.inl h => by
        rw [h]; show rpow w (c * 1) = 1 * rpow w c; rw [Nat.mul_one, Shell.one_mul]
      | Or.inr h => by
        rw [h]
        show rpow w (c * 2 + c) = -1 * rpow w c
        rw [rpow_add, rpow_mul w c 2]
        show 1 * rpow w c * rpow w c * rpow w c = -1 * rpow w c
        rw [Shell.one_mul, odd_pow w hw hc]

theorem unit_odd {n k : Nat} [Pos n] [Pos k] (hn : n = 2 * k) {c c' : Shell n} (h : c * c' = 1) : c.val % 2 = 1 := by
  have h1 : c.val * c'.val % n = 1 % n := congrArg Shell.val h
  have h2 : c.val * c'.val % 2 = 1 := by
    rw [← FRC.Cyclo.GaussCRT.modmod1 hn, h1, FRC.Cyclo.GaussCRT.modmod1 hn]
  exact odd_of_mul_left h2

theorem mix1 (s Q T M W : Shell p) : s * Q * (T * M * (s * W)) = s * s * (T * (Q * M) * W) :=
  Shell.Frame.RE.sound (Shell.Frame.look [s, Q, T, M, W])
    (.mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 2) (.var 3)) (.mul (.var 0) (.var 4))))
    (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.var 2) (.mul (.var 1) (.var 3))) (.var 4))) (by decide +kernel)

theorem mix2 (Q T M W : Shell p) : Q * Q * (T * M * W) = T * (M * (Q * Q)) * W :=
  Shell.Frame.RE.sound (Shell.Frame.look [Q, T, M, W])
    (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
    (.mul (.mul (.var 1) (.mul (.var 2) (.mul (.var 0) (.var 0)))) (.var 3)) (by decide +kernel)

theorem four_dvd_pow (w : Shell p) (hw : rpow w 4 = 1) (a N : Nat) : rpow w (4 * 2 ^ a * N) = 1 := by
  rw [Nat.mul_assoc, rpow_mul, hw, one_rpow]

/-- For `n = 4·2^a·m` with `m` odd, `e n = 4κ` and a unit `c` modulo `n`,
`S_n(c; g^e)² = 2n · (g^κ)^c`. -/
theorem mixed_square (F : Shell.Frame p κ g) (a : Nat) : ∀ (B m : Nat) {n e : Nat} [Pos n], m ≤ B → m % 2 = 1 →
    n = 4 * 2 ^ a * m → e * n = 4 * κ → ∀ c c' : Shell n, c * c' = 1 →
    gsum (rpow g e) c * gsum (rpow g e) c = rnat (2 * n) * rpow (rpow g κ) c.val
  | 0, m, n, e, _, hB, hodd, _, _, _, _, _ => by
    rw [Nat.le_antisymm hB (Nat.zero_le m)] at hodd; exact absurd hodd (by decide)
  | B + 1, m, n, e, _, hB, hodd, hn, he, c, c', hcc => by
    have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hodd; exact absurd hodd (by decide))
    have hk : Pos (2 * 2 ^ a * m) := ⟨Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pos_pow_of_pos a (by decide))) hm0⟩
    have hn2 : n = 2 * (2 * 2 ^ a * m) := by rw [hn, ← Nat.mul_assoc, ← Nat.mul_assoc]
    have hcodd : c.val % 2 = 1 := unit_odd hn2 hcc
    have hw4 := quarter_four F
    match Nat.lt_or_ge 1 m with
    | Or.inr hle =>
      have hm1 : m = 1 := Nat.le_antisymm hle hm0
      have hn' : n = 4 * 2 ^ a := by rw [hn, hm1, Nat.mul_one]
      exact two_square F a hn' he c hcodd
    | Or.inl hlt =>
      match FRC.Cyclo.GaussCRT.prime_factor m m (Nat.le_refl m) hlt with
      | ⟨q, _, hq, hqm⟩ =>
        have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide) hq.1
        have _ : Pos q := ⟨hq0⟩
        match FRC.Nat.mod_spec q hq0 m with
        | ⟨N, hN⟩ =>
          rw [hqm, Nat.add_zero] at hN
          have hNpos : 0 < N := Nat.pos_of_ne_zero (fun h0 => by
            rw [h0, Nat.mul_zero] at hN; exact absurd (hN ▸ hm0) (Nat.lt_irrefl 0))
          have hqodd : q % 2 = 1 := odd_of_mul_left (hN ▸ hodd)
          have hNodd : N % 2 = 1 := odd_of_mul_left ((Nat.mul_comm q N) ▸ hN ▸ hodd)
          match FRC.Nat.mod_spec 2 (by decide) q with
          | ⟨h, hh2⟩ =>
            rw [hqodd] at hh2
            have hh : q = h + h + 1 := by rw [hh2, Nat.two_mul]
            have hNm : N < m := by
              rw [hN]
              exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hNpos)
                ((Nat.two_mul N) ▸ Nat.mul_le_mul_right N hq.1)
            have hNB : N ≤ B := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hNm hB)
            have hn'pos : 0 < 4 * 2 ^ a * N :=
              Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pos_pow_of_pos a (by decide))) hNpos
            have _ : Pos (4 * 2 ^ a * N) := ⟨hn'pos⟩
            have hnq : n = q * (4 * 2 ^ a * N) := by rw [hn, hN, Nat.mul_left_comm]
            have hz : rpow (rpow g e) n = 1 := by rw [← rpow_mul, he]; exact frame_one F
            have hcq := unit_ne_zero hnq hq hcc
            match Nat.decEq (N % q) 0 with
            | isFalse hqN =>
              have hqn' := odd_not_two_part hq hqodd a N hqN
              have hmN : n = (4 * 2 ^ a * N) * q := hnq.trans (Nat.mul_comm _ _)
              match FRC.Cyclo.GaussCRT.coprime_unit hq0 (c := 4 * 2 ^ a * N) (fun d h2 hd => by
                    rw [prime_div_eq hq h2 hd]; exact hqn'),
                  FRC.Cyclo.GaussCRT.coprime_unit hn'pos (c := q) (fun d h2 hd hdq => by
                    rw [prime_div_eq hq h2 hdq] at hd; exact hqn' hd) with
              | ⟨t, _, ht⟩, ⟨s, _, hs⟩ =>
                have ht' : (Shell.ofNat ((4 * 2 ^ a * N) * t) : Shell q) = 1 := Shell.ext ht
                have hs' : (Shell.ofNat (q * s) : Shell (4 * 2 ^ a * N)) = 1 := Shell.ext hs
                have hb : (Shell.ofNat ((4 * 2 ^ a * N) * t + q * s) : Shell n) = 1 := Shell.ext (by
                  show ((4 * 2 ^ a * N) * t + q * s) % n = 1 % n
                  rw [hnq]
                  refine crt_one hq hn'pos (fun h0 => hqn' h0) _ ?_ ?_
                  · rw [Nat.add_comm, FRC.Nat.add_mul_mod_self_left _ s q hq0]; exact ht
                  · rw [FRC.Nat.add_mul_mod_self_left (q * s) t _ hn'pos]; exact hs)
                have split := FRC.Cyclo.GaussCRT.gauss_crt hnq ht' hs' hb hz c
                rw [split, Shell.mul_mul_mul_comm, ← rpow_mul, ← rpow_mul]
                have hNq : (Shell.ofNat (4 * 2 ^ a * N) : Shell q) * Shell.ofNat t = 1 := by
                  rw [← red_val]; exact ht'
                have hA : (Shell.ofNat (c.val * (4 * 2 ^ a * N)) : Shell q) ≠ 0 := fun h0 => by
                  have hu := unit_mul (red_unit hnq hcc) hNq
                  rw [← red_val, h0, Shell.zero_mul] at hu
                  exact Shell.Prime.one_ne_zero hq hu.symm
                have heq : e * (4 * 2 ^ a * N) * q = 4 * κ := by rw [Nat.mul_assoc, ← hmN]; exact he
                rw [prime_square_sgn F hq hh heq hA]
                have hqN' : (Shell.ofNat q : Shell (4 * 2 ^ a * N)) * Shell.ofNat s = 1 := by
                  rw [← red_val]; exact hs'
                have hu2 := unit_mul (red_unit hmN hcc) hqN'
                rw [← red_val] at hu2
                have heN : e * q * (4 * 2 ^ a * N) = 4 * κ := by rw [Nat.mul_assoc, ← hnq]; exact he
                rw [mixed_square F a B N hNB hNodd rfl heN _ _ hu2]
                have hmod : rpow (rpow g κ) (Shell.ofNat (c.val * q) : Shell (4 * 2 ^ a * N)).val
                    = rpow (rpow g κ) (c.val * q) := (rpow_mod (four_dvd_pow _ hw4 a N) _).symm
                rw [hmod, pow_twist _ (quarter_sq F) hcodd hqodd]
                have key : ∀ W : Shell p, sgn4 q * rnat q * (rnat (2 * (4 * 2 ^ a * N)) * (sgn4 q * W))
                    = rnat (2 * n) * W := fun W => by
                  rw [hnq, rnat_mul 2 (q * _), rnat_mul q, rnat_mul 2 (4 * 2 ^ a * N), mix1, sgn4_sq hqodd,
                    Shell.one_mul]
                exact key _
            | isTrue hqN =>
              match FRC.Nat.mod_spec q hq0 N with
              | ⟨N', hN'⟩ =>
                rw [hqN, Nat.add_zero] at hN'
                have hN'pos : 0 < N' := Nat.pos_of_ne_zero (fun h0 => by
                  rw [h0, Nat.mul_zero] at hN'; exact absurd (hN' ▸ hNpos) (Nat.lt_irrefl 0))
                have hn''pos : 0 < 4 * 2 ^ a * N' :=
                  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pos_pow_of_pos a (by decide))) hN'pos
                have _ : Pos (4 * 2 ^ a * N') := ⟨hn''pos⟩
                have _ : Pos (q * (4 * 2 ^ a * N')) := ⟨Nat.mul_pos hq0 hn''pos⟩
                have hn'' : 4 * 2 ^ a * N = q * (4 * 2 ^ a * N') := by rw [hN', Nat.mul_left_comm]
                have hm2 : n = q * (4 * 2 ^ a * N') * q := by rw [hnq, hn'', Nat.mul_comm q (q * _)]
                have Hq : Root (rpow (rpow g e) (q * (4 * 2 ^ a * N'))) q := by
                  rw [← rpow_mul]
                  refine frame_root_div F ?_
                  rw [Nat.mul_comm q, Nat.mul_assoc, ← hm2]; exact he
                have red := FRC.Cyclo.PrimePower.gauss_ppow hq hh rfl hm2 hz Hq hcq
                rw [red, Shell.mul_mul_mul_comm, ← rpow_mul]
                have hmN' : n = (4 * 2 ^ a * N') * (q * q) := by
                  rw [hm2, Nat.mul_comm q (4 * 2 ^ a * N'), Nat.mul_assoc]
                have _ : Pos (q * q) := ⟨Nat.mul_pos hq0 hq0⟩
                have hu := red_unit hmN' hcc
                have hN'odd : N' % 2 = 1 := odd_of_mul_left ((Nat.mul_comm q N') ▸ hN' ▸ hNodd)
                have hN'm : N' < m := Nat.lt_of_le_of_lt (by
                  rw [hN']; exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul N').symm)
                    (Nat.mul_le_mul_right N' (Nat.le_trans (by decide) hq.1))) hNm
                have hN'B : N' ≤ B := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hN'm hB)
                have he' : e * (q * q) * (4 * 2 ^ a * N') = 4 * κ := by
                  rw [Nat.mul_assoc, Nat.mul_comm (q * q), ← hmN']; exact he
                rw [mixed_square F a B N' hN'B hN'odd rfl he' _ _ hu]
                have hmod : rpow (rpow g κ) (Shell.ofNat c.val : Shell (4 * 2 ^ a * N')).val
                    = rpow (rpow g κ) c.val := (rpow_mod (four_dvd_pow _ hw4 a N') _).symm
                rw [hmod]
                have key : ∀ W : Shell p, rnat q * rnat q * (rnat (2 * (4 * 2 ^ a * N')) * W)
                    = rnat (2 * n) * W := fun W => by
                  rw [hmN', rnat_mul 2 (_ * (q * q)), rnat_mul (4 * 2 ^ a * N'), rnat_mul q q,
                    rnat_mul 2 (4 * 2 ^ a * N'), mix2]
                exact key _

theorem two_split : ∀ (B n : Nat), n ≤ B → 0 < n → ∃ a m, n = 2 ^ a * m ∧ m % 2 = 1
  | 0, n, h, hp => absurd (Nat.lt_of_lt_of_le hp h) (Nat.lt_irrefl 0)
  | B + 1, n, h, hp =>
    match FRC.Nat.mod_two_cases n with
    | Or.inr h1 => ⟨0, n, (Nat.one_mul n).symm, h1⟩
    | Or.inl h0 =>
      match FRC.Nat.mod_spec 2 (by decide) n with
      | ⟨j, hj⟩ => by
        rw [h0, Nat.add_zero] at hj
        have hjpos : 0 < j := Nat.pos_of_ne_zero (fun e => by
          rw [e] at hj; rw [hj] at hp; exact Nat.lt_irrefl 0 hp)
        have hjn : j < n := by
          rw [hj, Nat.two_mul]; exact Nat.lt_add_of_pos_right hjpos
        have hjB : j ≤ B := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hjn h)
        exact match two_split B j hjB hjpos with
          | ⟨a, m, hjm, hm⟩ => ⟨a + 1, m, by
              show n = 2 ^ a * 2 * m
              rw [hj, hjm, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ a)], hm⟩

theorem mix3 (t W : Shell p) : t * -1 * W = t * -W :=
  Shell.Frame.RE.sound (Shell.Frame.look [t, W]) (.mul (.mul (.var 0) (.neg .one)) (.var 1))
    (.mul (.var 0) (.neg (.var 1))) (by decide +kernel)

/-- For every frame `g` of `p = 4κ + 1`, `S(g)² = 2i` with `i = g^{−κ}` the quarter-turn. -/
theorem law_a (F : Shell.Frame p κ g) {m : Nat} [Pos m] (hm : m = 4 * κ) :
    gsum g (1 : Shell m) * gsum g (1 : Shell m) = (1 + 1) * Shell.Frame.quarterTurn g κ := by
  match two_split κ κ (Nat.le_refl κ) F.cap_pos with
  | ⟨a, mo, hκ, hmo⟩ =>
    have hn : m = 4 * 2 ^ a * mo := by rw [hm, hκ, Nat.mul_assoc]
    have he : 1 * m = 4 * κ := by rw [Nat.one_mul]; exact hm
    have key := mixed_square F a mo mo (Nat.le_refl mo) hmo hn he (1 : Shell m) 1 (Shell.mul_one 1)
    rw [rpow_one] at key
    have h1 : (1 : Shell m).val = 1 := FRC.Nat.mod_eq_of_lt (by
      rw [hm]; exact Nat.lt_of_lt_of_le (by decide) (Nat.mul_le_mul_left 4 F.cap_pos))
    rw [h1, rpow_one, rnat_mul] at key
    have hp1 : (rnat m : Shell p) = -1 := by
      rw [hm]
      apply neg_rel
      rw [← rnat_succ, ← F.cap, FRC.Cyclo.FrameSign.rnat_eq]
      exact Shell.ext (FRC.Nat.mod_self p Pos.pos)
    rw [hp1, rpow_eq] at key
    have h2 : (rnat 2 : Shell p) = 1 + 1 := by show (0 : Shell p) + 1 + 1 = 1 + 1; rw [Shell.zero_add]
    rw [h2] at key
    unfold Shell.Frame.quarterTurn
    rw [key, mix3]

end shell

end FrameLaw
end Cyclo
end FRC
