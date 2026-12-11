import FrcCore.Theme.Field

/-!
# FrcCore.Theme.Euler — Euler's criterion on a prime shell, with no generator (the foundation theme)

On the prime shell `p = 2h + 1` a nonzero residue `x` is a square exactly when `x^h = 1` (`euler_criterion`), and a
nonsquare has `x^h = −1` (`nonsquare_pow_half`). A square has `x^h = 1` by Fermat's theorem. Conversely `X^h − 1` has
the `h` distinct squares `1², …, h²` as roots, and a further root would be a root too many (`Poly.root_bound_of`).
The file rests on `Theme/Field.lean` alone, so that a theme below the Kurepa theme can use the criterion
(48-monster's `Theme/ChargeCycle.lean`; 11 December 2026). The Kurepa theme's `Theme/KurepaEuler.lean` holds the same
criterion with its own proof. No axioms.
-/

namespace FRC
namespace Shell
namespace Prime

variable {p : Nat} [Pos p]

theorem ofNat_add_ofNat (a b : Nat) : (ofNat a + ofNat b : Shell p) = ofNat (a + b) :=
  ext (by rw [val_add, val_ofNat, val_ofNat, val_ofNat, FRC.Nat.mod_add_mod _ _ _ Pos.pos,
    FRC.Nat.add_mod_mod _ _ _ Pos.pos])

/-- The squares `1², …, h²` are distinct on the prime shell `p = 2h + 1`. -/
theorem half_square_inj (hp : FRC.Nat.isPrime p) {h : Nat} (hh : p = h + h + 1) {i j : Nat} (hi : i < h) (hj : j < h)
    (e : (ofNat (i + 1) : Shell p) * ofNat (i + 1) = ofNat (j + 1) * ofNat (j + 1)) : i = j := by
  have hip : i + 1 < p := by
    rw [hh]; exact Nat.lt_succ_of_le (Nat.le_trans (Nat.succ_le_of_lt hi) (Nat.le_add_left h h))
  have hjp : j + 1 < p := by
    rw [hh]; exact Nat.lt_succ_of_le (Nat.le_trans (Nat.succ_le_of_lt hj) (Nat.le_add_left h h))
  rcases sq_eq_sq hp e with e1 | e1
  · exact Nat.succ.inj (Poly.Frame.ofNat_inj_lt hip hjp e1)
  · exfalso
    have h0 : (ofNat ((i + 1) + (j + 1)) : Shell p) = 0 := by rw [← ofNat_add_ofNat, e1, neg_add]
    have hlt : (i + 1) + (j + 1) < p := by
      rw [hh]; exact Nat.lt_succ_of_le (Nat.add_le_add (Nat.succ_le_of_lt hi) (Nat.succ_le_of_lt hj))
    exact ofNat_ne_zero (Nat.zero_lt_succ _) hlt h0

/-- A nonzero square has the power `h` equal to `1` on the prime shell `p = 2h + 1`. -/
theorem square_pow_half (hp : FRC.Nat.isPrime p) {h : Nat} (hh : p = h + h + 1) {y : Shell p} (hy : y ≠ 0) :
    (y * y) ^ h = 1 := by
  have hf := fermat hp hy
  have e : p - 1 = h + h := by rw [hh]; rfl
  rw [e, pow_add] at hf
  rw [mul_pow]
  exact hf

/-- The `h` squares, and one further residue. -/
def halfSeq (h : Nat) (x : Shell p) (i : Nat) : Shell p := if i = h then x else ofNat (i + 1) * ofNat (i + 1)

theorem halfSeq_top (h : Nat) (x : Shell p) : halfSeq h x h = x := ite_eq_left rfl

theorem halfSeq_lt (h : Nat) (x : Shell p) {i : Nat} (hne : i ≠ h) : halfSeq h x i = ofNat (i + 1) * ofNat (i + 1) :=
  ite_eq_right hne

/-- A residue with `x^h = 1` is one of the squares `1², …, h²`: else `X^h − 1` had `h + 1` roots. -/
theorem pow_half_square (hp : FRC.Nat.isPrime p) {h : Nat} (hh : p = h + h + 1) {x : Shell p} (hx : x ^ h = 1) :
    ∃ j, j < h ∧ (ofNat (j + 1) : Shell p) * ofNat (j + 1) = x :=
  match decExistsLT (fun j => (ofNat (j + 1) : Shell p) * ofNat (j + 1) = x) h with
  | .isTrue e => e
  | .isFalse hno => by
    exfalso
    have hh0 : 0 < h := by
      rcases Nat.eq_zero_or_pos h with e | e
      · exact absurd hp.1 (by rw [hh, e]; decide)
      · exact e
    have hdist : ∀ i j, i ≤ h → j ≤ h → halfSeq h x i = halfSeq h x j → i = j := fun i j hi hj e => by
      by_cases ei : i = h
      · by_cases ej : j = h
        · exact ei.trans ej.symm
        · rw [ei, halfSeq_top, halfSeq_lt h x ej] at e
          exact absurd ⟨j, Nat.lt_of_le_of_ne hj ej, e.symm⟩ hno
      · by_cases ej : j = h
        · rw [ej, halfSeq_top, halfSeq_lt h x ei] at e
          exact absurd ⟨i, Nat.lt_of_le_of_ne hi ei, e⟩ hno
        · rw [halfSeq_lt h x ei, halfSeq_lt h x ej] at e
          exact half_square_inj hp hh (Nat.lt_of_le_of_ne hi ei) (Nat.lt_of_le_of_ne hj ej) e
    have hroot : ∀ i, i ≤ h → Poly.eval (Poly.xn1 h) h (halfSeq h x i) = 0 := fun i hi => by
      rw [Poly.eval_xn1 hh0]
      by_cases ei : i = h
      · rw [ei, halfSeq_top, hx]; exact add_neg 1
      · have hip : i + 1 < p := by
          rw [hh]
          exact Nat.lt_succ_of_le (Nat.le_trans (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hi ei)) (Nat.le_add_left h h))
        rw [halfSeq_lt h x ei, square_pow_half hp hh (ofNat_ne_zero (Nat.zero_lt_succ i) hip)]
        exact add_neg 1
    have hz := Poly.root_bound_of (fun h' => mul_eq_zero hp h') h (Poly.xn1 h) (Poly.xn1_bound h) (halfSeq h x)
      hdist hroot h
    rw [Poly.xn1_top] at hz
    exact one_ne_zero hp hz

/-- Euler's criterion on the prime shell `p = 2h + 1`, with no generator: a nonzero residue is a square exactly
when its power `h` is `1`. -/
theorem euler_criterion (hp : FRC.Nat.isPrime p) {h : Nat} (hh : p = h + h + 1) {x : Shell p} (hx : x ≠ 0) :
    x ^ h = 1 ↔ ∃ y : Shell p, y * y = x :=
  ⟨fun e => match pow_half_square hp hh e with | ⟨j, _, ej⟩ => ⟨ofNat (j + 1), ej⟩,
   fun ⟨y, e⟩ => by
    have hy : y ≠ 0 := fun ey => hx (by rw [← e, ey, zero_mul])
    rw [← e]
    exact square_pow_half hp hh hy⟩

/-- A nonsquare `ν` has `ν^h = −1` on the prime shell `p = 2h + 1`. -/
theorem nonsquare_pow_half (hp : FRC.Nat.isPrime p) {h : Nat} (hh : p = h + h + 1) {ν : Shell p}
    (hν : ¬ ∃ y : Shell p, y * y = ν) : ν ^ h = -1 := by
  have hν0 : ν ≠ 0 := fun e => hν ⟨0, by rw [e, zero_mul]⟩
  have hsq : ν ^ h * ν ^ h = 1 := by
    have e : h + h = p - 1 := by rw [hh]; rfl
    rw [← pow_add, e]
    exact fermat hp hν0
  rcases sq_eq_one hp hsq with e | e
  · exact absurd ((euler_criterion hp hh hν0).1 e) hν
  · exact e

end Prime
end Shell
end FRC
