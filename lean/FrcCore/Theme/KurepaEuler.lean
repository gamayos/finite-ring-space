import FrcCore.Theme.KurepaCharacter

/-!
# FrcCore.Theme.KurepaEuler — Euler's criterion on a prime shell (24-kurepa)

On an odd prime shell `p = 2h + 1` a nonzero residue `x` is a square exactly when `x^h = 1` (`euler_criterion`).
A square has `x^h = 1` by Fermat's theorem. Conversely the polynomial `X^h - 1` has the `h` squares
`1², …, h²` as roots, which are distinct, and a further root would be a root too many. So the indicator
`I h 1 k` of `FrcCore.KurepaCharacter` is the indicator that `k!` is a square (`factorial_square_iff`). No axioms.
-/

namespace FRC

namespace Kurepa

variable {p : Nat} [Pos p]

/-- The polynomial `X^h - 1`. -/
def xh (h : Nat) : Shell.Poly p := fun i => if i = h then 1 else if i = 0 then -1 else 0

theorem xh_bound (h : Nat) : Shell.Poly.Bound (xh h : Shell.Poly p) h := fun i hi => by
  have h1 : i ≠ h := Nat.ne_of_gt hi
  have h0 : i ≠ 0 := fun e => Nat.not_lt_zero h (by rw [e] at hi; exact hi)
  show (if i = h then (1 : Shell p) else if i = 0 then -1 else 0) = 0
  rw [ite_eq_right h1, ite_eq_right h0]

theorem xh_top (h : Nat) : (xh h h : Shell p) = 1 := ite_eq_left rfl

theorem xh_eval (a : Nat) (x : Shell p) :
    Shell.Poly.eval (xh (a + 1)) (a + 1) x = x ^ (a + 1) + -1 := by
  show Shell.sumRange (fun i => (xh (a + 1) i : Shell p) * x ^ i) (a + 1) + xh (a + 1) (a + 1) * x ^ (a + 1) =
    x ^ (a + 1) + -1
  have e2 : Shell.sumRange (fun i => (xh (a + 1) i : Shell p) * x ^ i) (a + 1) = xh (a + 1) 0 * x ^ 0 :=
    Shell.sum_eq_single (Nat.zero_lt_succ a) (fun l hl hne => by
      have h1 : l ≠ a + 1 := Nat.ne_of_lt hl
      show (if l = a + 1 then (1 : Shell p) else if l = 0 then -1 else 0) * x ^ l = 0
      rw [ite_eq_right h1, ite_eq_right hne, Shell.zero_mul])
  have e3 : (xh (a + 1) 0 : Shell p) = -1 := by
    show (if 0 = a + 1 then (1 : Shell p) else if 0 = 0 then -1 else 0) = -1
    rw [ite_eq_right (Nat.succ_ne_zero a).symm, ite_eq_left (rfl : (0 : Nat) = 0)]
  rw [xh_top, e2, e3, Shell.pow_zero, Shell.mul_one, Shell.one_mul]
  exact Shell.add_comm _ _

theorem ofNat_inj {i j : Nat} (hi : i < p) (hj : j < p) (h : (Shell.ofNat i : Shell p) = Shell.ofNat j) :
    i = j := by
  have := Shell.val_injective h
  rw [Shell.val_ofNat, Shell.val_ofNat, FRC.Nat.mod_eq_of_lt hi, FRC.Nat.mod_eq_of_lt hj] at this
  exact this

/-- The squares `1², …, h²` are distinct. -/
theorem square_inj {q h : Nat} (hq : q + 2 = p) (hh : h + h = q + 1) (hp : FRC.Nat.isPrime p) {i j : Nat}
    (hi : i < h) (hj : j < h)
    (e : (Shell.ofNat (i + 1) : Shell p) * Shell.ofNat (i + 1) = Shell.ofNat (j + 1) * Shell.ofNat (j + 1)) :
    i = j := by
  have hprod : ((Shell.ofNat (i + 1) : Shell p) + Shell.ofNat (j + 1)) *
      (Shell.ofNat (i + 1) + -Shell.ofNat (j + 1)) = 0 := by
    rw [diff_squares, e, Shell.add_neg]
  cases Shell.Prime.mul_eq_zero hp hprod with
  | inl e1 =>
    have h1 : (i + 1) + (j + 1) ≤ q + 1 := by rw [← hh]; exact Nat.add_le_add hi hj
    have hlt : (i + 1) + (j + 1) < p := by rw [← hq]; exact Nat.lt_succ_of_le h1
    rw [ofNat_add' (i + 1) (j + 1)] at e1
    exact absurd e1 (Shell.Prime.ofNat_ne_zero (Nat.zero_lt_succ ((i + 1) + j)) hlt)
  | inr e2 =>
    exact Nat.succ.inj (ofNat_inj (Nat.lt_of_le_of_lt hi (h_lt hq hh)) (Nat.lt_of_le_of_lt hj (h_lt hq hh))
      (Shell.Prime.eq_of_sub_eq_zero e2))

theorem square_pow {q h : Nat} (hq : q + 2 = p) (hh : h + h = q + 1) (hp : FRC.Nat.isPrime p) {y : Shell p}
    (hy : y ≠ 0) : (y * y) ^ h = 1 := by
  have hf := Shell.Prime.fermat hp hy
  rw [pred_eq hq, ← hh, Shell.pow_add] at hf
  rw [Shell.mul_pow]
  exact hf

/-- The `h` squares, and one further residue. -/
def rootSeq (h : Nat) (x : Shell p) (i : Nat) : Shell p :=
  if i = h then x else Shell.ofNat (i + 1) * Shell.ofNat (i + 1)

theorem rootSeq_top (h : Nat) (x : Shell p) : rootSeq h x h = x := ite_eq_left rfl

theorem rootSeq_lt (h : Nat) (x : Shell p) {i : Nat} (hne : i ≠ h) :
    rootSeq h x i = Shell.ofNat (i + 1) * Shell.ofNat (i + 1) := ite_eq_right hne

/-- A residue with `x^h = 1` is one of the squares `1², …, h²`. -/
theorem euler_square {q h : Nat} (hq : q + 2 = p) (hh : h + h = q + 1) (hp : FRC.Nat.isPrime p) {x : Shell p}
    (hx : x ^ h = 1) : ∃ j, j < h ∧ (Shell.ofNat (j + 1) : Shell p) * Shell.ofNat (j + 1) = x :=
  match Shell.decExistsLT (fun j => (Shell.ofNat (j + 1) : Shell p) * Shell.ofNat (j + 1) = x) h with
  | isTrue e => e
  | isFalse hno => by
    exfalso
    cases h with
    | zero => exact absurd hh.symm (Nat.succ_ne_zero q)
    | succ a =>
      have hdist : ∀ i j, i ≤ a + 1 → j ≤ a + 1 → rootSeq (a + 1) x i = rootSeq (a + 1) x j → i = j :=
        fun i j hi hj e =>
          match Nat.decEq i (a + 1), Nat.decEq j (a + 1) with
          | isTrue ei, isTrue ej => ei.trans ej.symm
          | isTrue ei, isFalse ej => by
            rw [ei, rootSeq_top, rootSeq_lt (a + 1) x ej] at e
            exact absurd ⟨j, Nat.lt_of_le_of_ne hj ej, e.symm⟩ hno
          | isFalse ei, isTrue ej => by
            rw [ej, rootSeq_top, rootSeq_lt (a + 1) x ei] at e
            exact absurd ⟨i, Nat.lt_of_le_of_ne hi ei, e⟩ hno
          | isFalse ei, isFalse ej => by
            rw [rootSeq_lt (a + 1) x ei, rootSeq_lt (a + 1) x ej] at e
            exact square_inj hq hh hp (Nat.lt_of_le_of_ne hi ei) (Nat.lt_of_le_of_ne hj ej) e
      have hroot : ∀ i, i ≤ a + 1 → Shell.Poly.eval (xh (a + 1)) (a + 1) (rootSeq (a + 1) x i) = 0 :=
        fun i hi => by
          rw [xh_eval]
          exact match Nat.decEq i (a + 1) with
            | isTrue ei => by rw [ei, rootSeq_top, hx]; exact Shell.add_neg 1
            | isFalse ei => by
              have hlt : i + 1 < p := Nat.lt_of_le_of_lt (Nat.lt_of_le_of_ne hi ei) (h_lt hq hh)
              rw [rootSeq_lt (a + 1) x ei,
                square_pow hq hh hp (Shell.Prime.ofNat_ne_zero (Nat.zero_lt_succ i) hlt)]
              exact Shell.add_neg 1
      have hz := Shell.Poly.root_bound_of (fun {_ _} => Shell.Prime.mul_eq_zero hp) (a + 1) (xh (a + 1))
        (xh_bound (a + 1)) (rootSeq (a + 1) x) hdist hroot (a + 1)
      rw [xh_top] at hz
      exact Shell.Prime.one_ne_zero hp hz

/-- 24:F4: Euler's criterion: on an odd prime shell `p = 2h + 1` a nonzero residue is a square exactly when its power
`h` is `1`. -/
theorem euler_criterion {q h : Nat} (hq : q + 2 = p) (hh : h + h = q + 1) (hp : FRC.Nat.isPrime p)
    {x : Shell p} (hx : x ≠ 0) : x ^ h = 1 ↔ ∃ y : Shell p, y * y = x :=
  ⟨fun e => match euler_square hq hh hp e with | ⟨j, _, ej⟩ => ⟨Shell.ofNat (j + 1), ej⟩,
   fun ⟨y, e⟩ => by
    have hy : y ≠ 0 := fun ey => hx (by rw [← e, ey, Shell.zero_mul])
    rw [← e]
    exact square_pow hq hh hp hy⟩

/-- 24:F4: for `k < p` the factorial `k!` has the character `1` exactly when it is a square. -/
theorem factorial_square_iff {q h : Nat} (hq : q + 2 = p) (hh : h + h = q + 1) (hp : FRC.Nat.isPrime p)
    (hodd : p % 2 = 1) {k : Nat} (hk : k < p) :
    (chiF h k : Shell p) = 1 ↔ ∃ y : Shell p, y * y = factS k :=
  euler_criterion hq hh hp (factS_ne_zero hq hp hodd hk)

/-- For `k < p` the factorial `k!` has the character `-1` exactly when it is not a square. -/
theorem factorial_nonsquare_iff {q h : Nat} (hq : q + 2 = p) (hh : h + h = q + 1) (hp : FRC.Nat.isPrime p)
    (hodd : p % 2 = 1) {k : Nat} (hk : k < p) :
    (chiF h k : Shell p) = -1 ↔ ¬ ∃ y : Shell p, y * y = factS k :=
  ⟨fun e hsq => Shell.Prime.neg_one_ne_one (two_lt hq hodd)
      (e.symm.trans ((factorial_square_iff hq hh hp hodd hk).mpr hsq)),
   fun hns => match pm_of_sq hp (chiF_sq hq hh hp hodd hk) with
     | Or.inl e1 => absurd ((factorial_square_iff hq hh hp hodd hk).mp e1) hns
     | Or.inr e2 => e2⟩

end Kurepa

end FRC
