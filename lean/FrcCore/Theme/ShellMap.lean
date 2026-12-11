import FrcCore.Theme.CountLaw
import FrcCore.Theme.Drive
import FrcCore.Ring

/-!
# FrcCore.Theme.ShellMap — the map of a prime shell and its genus (the countlaw theme)

The directions of a prime shell `p = 4κ + 1` are the `p` residues and the antipode `η`. Three laws act on them: the
successor `x ↦ x + 1`, the inversion `x ↦ −1/x` and their product `x ↦ −1/(x + 1)`. The inversion is an involution
whose fixed directions are the two roots of `x² = −1`. The product has order three, and its fixed directions are the
roots of `x² + x + 1`: two when `3 ∣ κ`, none otherwise. The successor fixes `η` and moves the residues in one cycle.
A cycle is counted by its least element, so an involution on `n` directions with `F` fixed has `(n + F)/2` cycles and
a law of order three has `(n + 2F)/3`. Euler's relation then gives the genus `N − 1` with `N = ⌈κ/3⌉` (48:E1), and
the map is planar exactly on the shells 5 and 13 (48:E2). No axioms.
-/

namespace FRC.ShellMap

open FRC.CountLaw

/-! ## Counting cycles by their least elements -/

theorem sumTo_one : ∀ n, sumTo (fun _ => 1) n = n
  | 0 => rfl
  | n + 1 => by rw [sumTo_succ, sumTo_one n]

/-- A bijection of the indices below `n` carries a count to itself. -/
theorem cnt_perm (f g : Nat → Nat) (n : Nat) (hf : ∀ x, x < n → f x < n) (hg : ∀ x, x < n → g x < n)
    (hgf : ∀ x, x < n → g (f x) = x) (hfg : ∀ x, x < n → f (g x) = x) (P : Nat → Prop) [DecidablePred P] :
    cnt (fun x => P (f x)) n = cnt P n := by
  apply Nat.le_antisymm
  · exact cnt_inj f n n (fun x => P (f x)) P (fun k hk h => ⟨hf k hk, h⟩)
      (fun j k hj hk _ _ e => by rw [← hgf j hj, ← hgf k hk, e])
  · exact cnt_inj g n n P (fun x => P (f x)) (fun k hk h => ⟨hg k hk, by rw [hfg k hk]; exact h⟩)
      (fun j k hj hk _ _ e => by rw [← hfg j hj, ← hfg k hk, e])

theorem ind_le (a b : Nat) :
    (if a ≤ b then 1 else 0 : Nat) + (if b ≤ a then 1 else 0) = 1 + (if b = a then 1 else 0) := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · rw [ite_eq_left (Nat.le_of_lt h), ite_eq_right (Nat.not_le_of_lt h),
      ite_eq_right (fun e : b = a => Nat.lt_irrefl a (e ▸ h))]
  · rw [ite_eq_left (Nat.le_of_eq h), ite_eq_left (Nat.le_of_eq h.symm), ite_eq_left h.symm]
  · rw [ite_eq_right (Nat.not_le_of_lt h), ite_eq_left (Nat.le_of_lt h),
      ite_eq_right (fun e : b = a => Nat.lt_irrefl a (e ▸ h))]

/-- An involution `α` of the indices below `n` has `(n + F)/2` cycles, `F` the number of its fixed indices. A cycle
`{x, α x}` is counted by its least element. -/
theorem involution_cycles (α : Nat → Nat) (n : Nat) (hr : ∀ x, x < n → α x < n) (hinv : ∀ x, x < n → α (α x) = x) :
    2 * cnt (fun x => x ≤ α x) n = n + cnt (fun x => α x = x) n := by
  have h1 : cnt (fun x => α x ≤ x) n = cnt (fun x => x ≤ α x) n := by
    rw [← cnt_perm α α n hr hr hinv hinv (fun x => x ≤ α x)]
    exact cnt_congr n (fun k hk => by rw [hinv k hk])
  have h2 : cnt (fun x => x ≤ α x) n + cnt (fun x => α x ≤ x) n = n + cnt (fun x => α x = x) n := by
    rw [cnt_eq_sum, cnt_eq_sum, cnt_eq_sum, ← sumTo_add_fn, sumTo_congr n (fun k _ => ind_le k (α k)),
      sumTo_add_fn, sumTo_one]
  rw [Nat.two_mul, ← h2, h1]

theorem ind3 (a b c : Nat) (hd : a ≠ b → b ≠ c ∧ a ≠ c) (he : a = b → b = c) :
    (if a ≤ b ∧ a ≤ c then 1 else 0 : Nat) + (if b ≤ a ∧ b ≤ c then 1 else 0) + (if c ≤ a ∧ c ≤ b then 1 else 0) =
      1 + ((if b = a then 1 else 0) + (if b = a then 1 else 0)) := by
  by_cases hab : a = b
  · have hbc := he hab
    have hca : c ≤ a := Nat.le_of_eq (hbc.symm.trans hab.symm)
    rw [ite_eq_left ⟨Nat.le_of_eq hab, Nat.le_of_eq (hab.trans hbc)⟩,
      ite_eq_left ⟨Nat.le_of_eq hab.symm, Nat.le_of_eq hbc⟩,
      ite_eq_left ⟨hca, Nat.le_of_eq hbc.symm⟩, ite_eq_left hab.symm]
  · obtain ⟨hbc, hac⟩ := hd hab
    rw [ite_eq_right (fun e : b = a => hab e.symm)]
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · rcases Nat.lt_or_gt_of_ne hac with h' | h'
      · rw [ite_eq_left ⟨Nat.le_of_lt h, Nat.le_of_lt h'⟩, ite_eq_right (fun e => Nat.not_le_of_lt h e.1),
          ite_eq_right (fun e => Nat.not_le_of_lt h' e.1)]
      · rw [ite_eq_right (fun e => Nat.not_le_of_lt h' e.2), ite_eq_right (fun e => Nat.not_le_of_lt h e.1),
          ite_eq_left ⟨Nat.le_of_lt h', Nat.le_of_lt (Nat.lt_trans h' h)⟩]
    · rcases Nat.lt_or_gt_of_ne hbc with h' | h'
      · rw [ite_eq_right (fun e => Nat.not_le_of_lt h e.1), ite_eq_left ⟨Nat.le_of_lt h, Nat.le_of_lt h'⟩,
          ite_eq_right (fun e => Nat.not_le_of_lt h' e.2)]
      · rw [ite_eq_right (fun e => Nat.not_le_of_lt h e.1), ite_eq_right (fun e => Nat.not_le_of_lt h' e.2),
          ite_eq_left ⟨Nat.le_of_lt (Nat.lt_trans h' h), Nat.le_of_lt h'⟩]

/-- A law `φ` of order three on the indices below `n` has `(n + 2F)/3` cycles, `F` the number of its fixed indices.
A cycle `{x, φ x, φ φ x}` is counted by its least element. -/
theorem order_three_cycles (φ : Nat → Nat) (n : Nat) (hr : ∀ x, x < n → φ x < n)
    (h3 : ∀ x, x < n → φ (φ (φ x)) = x) :
    3 * cnt (fun x => x ≤ φ x ∧ x ≤ φ (φ x)) n = n + 2 * cnt (fun x => φ x = x) n := by
  have hr2 : ∀ x, x < n → φ (φ x) < n := fun x hx => hr _ (hr x hx)
  have h3' : ∀ x, x < n → φ (φ (φ (φ x))) = φ x := fun x hx => h3 (φ x) (hr x hx)
  have h1 : cnt (fun x => φ x ≤ x ∧ φ x ≤ φ (φ x)) n = cnt (fun x => x ≤ φ x ∧ x ≤ φ (φ x)) n := by
    rw [← cnt_perm φ (fun x => φ (φ x)) n hr hr2 h3 h3
      (fun x => x ≤ φ x ∧ x ≤ φ (φ x))]
    exact cnt_congr n (fun k hk => by rw [h3 k hk]; exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩)
  have h2 : cnt (fun x => φ (φ x) ≤ x ∧ φ (φ x) ≤ φ x) n = cnt (fun x => x ≤ φ x ∧ x ≤ φ (φ x)) n := by
    rw [← cnt_perm (fun x => φ (φ x)) φ n hr2 hr h3 h3
      (fun x => x ≤ φ x ∧ x ≤ φ (φ x))]
    exact cnt_congr n (fun k hk => by
      show φ (φ k) ≤ k ∧ φ (φ k) ≤ φ k ↔ φ (φ k) ≤ φ (φ (φ k)) ∧ φ (φ k) ≤ φ (φ (φ (φ k)))
      rw [h3' k hk, h3 k hk])
  have hpt : ∀ k, k < n →
      (if k ≤ φ k ∧ k ≤ φ (φ k) then 1 else 0 : Nat) + (if φ k ≤ k ∧ φ k ≤ φ (φ k) then 1 else 0) +
        (if φ (φ k) ≤ k ∧ φ (φ k) ≤ φ k then 1 else 0) =
      1 + ((if φ k = k then 1 else 0) + (if φ k = k then 1 else 0)) := fun k hk =>
    ind3 k (φ k) (φ (φ k))
      (fun hne => ⟨fun e => hne (by
          have e2 : φ (φ k) = φ (φ (φ k)) := congrArg φ e
          rw [h3 k hk] at e2
          exact e2.symm.trans e.symm),
        fun e => hne (by
          have e2 : φ k = φ (φ (φ k)) := congrArg φ e
          rw [h3 k hk] at e2
          exact e2.symm)⟩)
      (fun e => congrArg φ e)
  have hsum : cnt (fun x => x ≤ φ x ∧ x ≤ φ (φ x)) n + cnt (fun x => φ x ≤ x ∧ φ x ≤ φ (φ x)) n +
      cnt (fun x => φ (φ x) ≤ x ∧ φ (φ x) ≤ φ x) n = n + (cnt (fun x => φ x = x) n + cnt (fun x => φ x = x) n) := by
    rw [cnt_eq_sum, cnt_eq_sum, cnt_eq_sum, cnt_eq_sum, ← sumTo_add_fn, ← sumTo_add_fn, sumTo_congr n hpt,
      sumTo_add_fn, sumTo_add_fn, sumTo_one]
  rw [h1, h2] at hsum
  rw [Nat.two_mul, ← hsum, Nat.succ_mul, Nat.two_mul]

/-! ## The three laws on the directions of a prime shell -/

open FRC.Shell

variable {p : Nat} [Pos p]

/-- The directions of the shell: `some x` is the residue `x`, `none` is the antipode `η`. -/
abbrev Dir (p : Nat) [Pos p] : Type := Option (Shell p)

/-- The successor `x ↦ x + 1`; it fixes the antipode. -/
def successor : Dir p → Dir p
  | none => none
  | some x => some (x + 1)

/-- The inversion `x ↦ −1/x`; it exchanges the origin and the antipode. -/
def inversion : Dir p → Dir p
  | none => some 0
  | some x => if x = 0 then none else some (-(x ^ (p - 2)))

/-- The product of the two laws, `x ↦ −1/(x + 1)`. -/
def product (d : Dir p) : Dir p := inversion (successor d)

theorem eq_neg_of_add_eq_zero {a b : Shell p} (h : a + b = 0) : a = -b :=
  Shell.add_right_cancel (h.trans (Shell.neg_add b).symm)

omit [Pos p] in
theorem shell_ge_five (hp : FRC.Nat.isPrime p) {κ : Nat} (hκ : p = 4 * κ + 1) : 5 ≤ p := by
  cases κ with
  | zero => exact absurd hp.1 (by rw [hκ]; decide)
  | succ k => rw [hκ]; exact Nat.le_add_left 5 (4 * k)

theorem three_ne_zero (hp : FRC.Nat.isPrime p) {κ : Nat} (hκ : p = 4 * κ + 1) : (1 + 1 + 1 : Shell p) ≠ 0 := by
  have h := Shell.Prime.ofNat_ne_zero (p := p) (k := 3) (by decide)
    (Nat.lt_of_lt_of_le (by decide) (shell_ge_five hp hκ))
  rw [← Kurepa.ofNat_add' 2 1, ← Kurepa.ofNat_add' 1 1] at h
  exact h

theorem mul_inv (hp : FRC.Nat.isPrime p) {x : Shell p} (hx : x ≠ 0) : x * x ^ (p - 2) = 1 := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, (FRC.Nat.sub_add_cancel hp.1).symm⟩
  have h := Shell.Prime.fermat hp hx
  have e1 : p - 1 = q + 1 := by rw [hq]; rfl
  have e2 : p - 2 = q := by rw [hq]; rfl
  rw [e1] at h
  rw [e2, Shell.mul_comm]
  exact h

theorem inversion_zero : inversion (some (0 : Shell p)) = none := by
  show (if (0 : Shell p) = 0 then (none : Dir p) else some (-((0 : Shell p) ^ (p - 2)))) = none
  exact ite_eq_left rfl

theorem inversion_of (hp : FRC.Nat.isPrime p) {x z : Shell p} (hx : x ≠ 0) (h : x * z = -1) :
    inversion (some x) = some z := by
  show (if x = 0 then none else some (-(x ^ (p - 2)))) = some z
  rw [ite_eq_right hx]
  have e : x * -(x ^ (p - 2)) = x * z := by rw [← Shell.mul_neg, mul_inv hp hx, h]
  rw [Shell.Prime.mul_left_cancel hp hx e]

theorem exists_inversion (hp : FRC.Nat.isPrime p) {x : Shell p} (hx : x ≠ 0) :
    ∃ z : Shell p, x * z = -1 ∧ z ≠ 0 ∧ inversion (some x) = some z := by
  have h : x * -(x ^ (p - 2)) = -1 := by rw [← Shell.mul_neg, mul_inv hp hx]
  refine ⟨-(x ^ (p - 2)), h, fun e => ?_, inversion_of hp hx h⟩
  rw [e, Shell.mul_zero] at h
  exact Shell.Prime.neg_one_ne_zero hp h.symm

/-- 48:E1: the inversion is an involution of the directions. -/
theorem inversion_inversion (hp : FRC.Nat.isPrime p) : ∀ d : Dir p, inversion (inversion d) = d
  | none => inversion_zero
  | some x => by
    by_cases hx : x = 0
    · rw [hx, inversion_zero]; rfl
    · obtain ⟨z, hz, hz0, e⟩ := exists_inversion hp hx
      rw [e]
      exact inversion_of hp hz0 (by rw [Shell.mul_comm]; exact hz)

/-- 48:E1: a direction is fixed by the inversion exactly when it is a residue `x` with `x² = −1`. -/
theorem inversion_fixed (hp : FRC.Nat.isPrime p) :
    ∀ d : Dir p, inversion d = d ↔ ∃ x : Shell p, d = some x ∧ x * x = -1
  | none => ⟨fun h => (nomatch h), fun ⟨_, e, _⟩ => (nomatch e)⟩
  | some x => by
    by_cases hx : x = 0
    · constructor
      · intro h; rw [hx, inversion_zero] at h; exact nomatch h
      · intro ⟨y, e, hy⟩
        have exy : x = y := Option.some.inj e
        rw [← exy, hx, Shell.zero_mul] at hy
        exact absurd hy.symm (Shell.Prime.neg_one_ne_zero hp)
    · obtain ⟨z, hz, _, e⟩ := exists_inversion hp hx
      rw [e]
      constructor
      · intro h
        have ezx : z = x := Option.some.inj h
        exact ⟨x, rfl, by rw [ezx] at hz; exact hz⟩
      · intro ⟨y, ey, hy⟩
        have exy : x = y := Option.some.inj ey
        rw [← exy] at hy
        rw [Shell.Prime.mul_left_cancel hp hx (hz.trans hy.symm)]

theorem product_none : product (none : Dir p) = some 0 := rfl

theorem product_some (x : Shell p) : product (some x) = inversion (some (x + 1)) := rfl

theorem product_zero (hp : FRC.Nat.isPrime p) : product (some (0 : Shell p)) = some (-1) := by
  rw [product_some, Shell.zero_add]
  exact inversion_of hp (Shell.Prime.one_ne_zero hp) (Shell.one_mul (-1))

theorem product_neg_one : product (some (-1 : Shell p)) = none := by
  rw [product_some, Shell.neg_add]; exact inversion_zero

theorem step {a b : Shell p} (h : (a + 1) * b = -1) : (a + 1) * (b + 1) = a := by
  rw [Shell.left_distrib, h, Shell.mul_one, Shell.add_left_comm, Shell.neg_add, Shell.add_zero]

/-- 48:E1: the product of the successor and the inversion has order three on the directions. -/
theorem product_cube (hp : FRC.Nat.isPrime p) : ∀ d : Dir p, product (product (product d)) = d
  | none => by rw [product_none, product_zero hp, product_neg_one]
  | some x => by
    by_cases h1 : x + 1 = 0
    · rw [eq_neg_of_add_eq_zero h1, product_neg_one, product_none, product_zero hp]
    · obtain ⟨z1, h1z, z10, e1⟩ := exists_inversion hp h1
      by_cases hx : x = 0
      · rw [hx, product_zero hp, product_neg_one, product_none]
      · have s1 : (x + 1) * (z1 + 1) = x := step h1z
        have h2 : z1 + 1 ≠ 0 := fun e => hx (by rw [← s1, e, Shell.mul_zero])
        obtain ⟨z2, h2z, _, e2⟩ := exists_inversion hp h2
        have s2 : (z1 + 1) * (z2 + 1) = z1 := step h2z
        have h3 : z2 + 1 ≠ 0 := fun e => z10 (by rw [← s2, e, Shell.mul_zero])
        have h3z : (z2 + 1) * x = -1 := by
          have e : (z2 + 1) * ((x + 1) * (z1 + 1)) = -1 := by
            rw [Shell.mul_left_comm, Shell.mul_comm (z2 + 1), s2, h1z]
          rw [s1] at e
          exact e
        rw [product_some x, e1, product_some z1, e2, product_some z2]
        exact inversion_of hp h3 h3z

/-- 48:E1: a direction is fixed by the product exactly when it is a residue `x` with `x² + x + 1 = 0`. -/
theorem product_fixed (hp : FRC.Nat.isPrime p) :
    ∀ d : Dir p, product d = d ↔ ∃ x : Shell p, d = some x ∧ x * x + x + 1 = 0
  | none => ⟨fun h => (nomatch h), fun ⟨_, e, _⟩ => (nomatch e)⟩
  | some x => by
    by_cases h1 : x + 1 = 0
    · constructor
      · intro h; rw [product_some, h1, inversion_zero] at h; exact nomatch h
      · intro ⟨y, e, hy⟩
        have exy : x = y := Option.some.inj e
        rw [← exy, Shell.add_assoc, h1, Shell.add_zero] at hy
        rcases Shell.Prime.mul_eq_zero hp hy with h0 | h0
        · rw [h0, Shell.zero_add] at h1; exact absurd h1 (Shell.Prime.one_ne_zero hp)
        · rw [h0, Shell.zero_add] at h1; exact absurd h1 (Shell.Prime.one_ne_zero hp)
    · obtain ⟨z, hz, _, e⟩ := exists_inversion hp h1
      have hxx : (x + 1) * x = x * x + x := by rw [Shell.right_distrib, Shell.one_mul]
      rw [product_some, e]
      constructor
      · intro h
        have ezx : z = x := Option.some.inj h
        rw [ezx, hxx] at hz
        exact ⟨x, rfl, by rw [hz, Shell.neg_add]⟩
      · intro ⟨y, ey, hy⟩
        have exy : x = y := Option.some.inj ey
        rw [← exy] at hy
        have h' : (x + 1) * x = -1 := by rw [hxx]; exact eq_neg_of_add_eq_zero hy
        rw [Shell.Prime.mul_left_cancel hp h1 (hz.trans h'.symm)]

/-- 48:E1: on the shell `p = 4κ + 1` the inversion fixes exactly two directions, the two roots `i`, `−i` of
`x² = −1`. -/
theorem inversion_fixed_pair (hp : FRC.Nat.isPrime p) {κ : Nat} (hκ : p = 4 * κ + 1) :
    ∃ i : Shell p, i ≠ -i ∧ ∀ d : Dir p, inversion d = d ↔ d = some i ∨ d = some (-i) := by
  obtain ⟨i, hi⟩ := Shell.Prime.exists_quarter_turn hp hκ
  have h2 : 2 < p := Nat.lt_of_lt_of_le (by decide) (shell_ge_five hp hκ)
  refine ⟨i, fun e => ?_, fun d => ?_⟩
  · have h : i * -i = -1 := by rw [← e]; exact hi
    rw [← Shell.mul_neg, hi, Shell.neg_neg] at h
    exact Shell.Prime.neg_one_ne_one h2 h.symm
  · refine (inversion_fixed hp d).trans ⟨?_, ?_⟩
    · intro ⟨x, e, hx⟩
      rcases Shell.Prime.sq_eq_sq hp (hx.trans hi.symm) with h | h
      · exact .inl (by rw [e, h])
      · exact .inr (by rw [e, h])
    · intro h
      rcases h with h | h
      · exact ⟨i, h, hi⟩
      · exact ⟨-i, h, by rw [Shell.neg_mul_neg]; exact hi⟩

theorem cube_identity (y : Shell p) : (y + -1) * (y * y + y + 1) = y * y * y + -1 :=
  Shell.Frame.RE.sound (Shell.Frame.look [y])
    (.mul (.add (.var 0) (.neg .one)) (.add (.add (.mul (.var 0) (.var 0)) (.var 0)) .one))
    (.add (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.neg .one)) (by decide +kernel)

theorem pair_identity (x w : Shell p) :
    (x + -w) * (x + w + 1) = (x * x + x + 1) + -(w * w + w + 1) :=
  Shell.Frame.RE.sound (Shell.Frame.look [x, w])
    (.mul (.add (.var 0) (.neg (.var 1))) (.add (.add (.var 0) (.var 1)) .one))
    (.add (.add (.add (.mul (.var 0) (.var 0)) (.var 0)) .one)
      (.neg (.add (.add (.mul (.var 1) (.var 1)) (.var 1)) .one))) (by decide +kernel)

theorem conj_root_identity (w : Shell p) : -(w + 1) * -(w + 1) + -(w + 1) + 1 = w * w + w + 1 :=
  Shell.Frame.RE.sound (Shell.Frame.look [w])
    (.add (.add (.mul (.neg (.add (.var 0) .one)) (.neg (.add (.var 0) .one))) (.neg (.add (.var 0) .one))) .one)
    (.add (.add (.mul (.var 0) (.var 0)) (.var 0)) .one) (by decide +kernel)

theorem disc_identity (w : Shell p) :
    (w + (w + 1)) * (w + (w + 1)) + (1 + 1 + 1) = (1 + 1 + 1 + 1) * (w * w + w + 1) :=
  Shell.Frame.RE.sound (Shell.Frame.look [w])
    (.add (.mul (.add (.var 0) (.add (.var 0) .one)) (.add (.var 0) (.add (.var 0) .one)))
      (.add (.add .one .one) .one))
    (.mul (.add (.add (.add .one .one) .one) .one) (.add (.add (.mul (.var 0) (.var 0)) (.var 0)) .one))
    (by decide +kernel)

theorem cube_of_root {x : Shell p} (hx : x * x + x + 1 = 0) : x * x * x = 1 := by
  have h := cube_identity x
  rw [hx, Shell.mul_zero] at h
  exact Shell.Prime.eq_of_sub_eq_zero h.symm

/-- 48:E1: on the shell `p = 4κ + 1` with `κ = 3m` the product fixes exactly two directions, the two roots of
`x² + x + 1`. -/
theorem product_fixed_pair (hp : FRC.Nat.isPrime p) {m : Nat} (hκ : p = 4 * (3 * m) + 1) :
    ∃ w : Shell p, w ≠ -(w + 1) ∧ ∀ d : Dir p, product d = d ↔ d = some w ∨ d = some (-(w + 1)) := by
  have hdvd : 3 ∣ p - 1 := ⟨4 * m, by rw [hκ]; exact Nat.mul_left_comm 4 3 m⟩
  obtain ⟨w, _, hw⟩ := Shell.Prime.exists_order_of_dvd hp 3 3 (Nat.le_refl 3) (by decide) hdvd
  have hw3 : w * w * w = 1 := by
    have h := hw.2.1
    rw [Shell.pow_succ, Shell.pow_succ, Shell.pow_one] at h
    exact h
  have hw1 : w ≠ 1 := fun e => hw.2.2 1 (by decide) (by decide) (by rw [Shell.pow_one]; exact e)
  have hroot : w * w + w + 1 = 0 := by
    have h := cube_identity w
    rw [hw3, Shell.add_neg] at h
    rcases Shell.Prime.mul_eq_zero hp h with h0 | h0
    · exact absurd (Shell.Prime.eq_of_sub_eq_zero h0) hw1
    · exact h0
  refine ⟨w, fun e => ?_, fun d => ?_⟩
  · have h0 : w + (w + 1) = 0 := by
      have h := Shell.neg_add (w + 1)
      rw [← e] at h
      exact h
    have h := disc_identity w
    rw [h0, hroot, Shell.mul_zero, Shell.mul_zero, Shell.zero_add] at h
    exact three_ne_zero hp hκ h
  · refine (product_fixed hp d).trans ⟨?_, ?_⟩
    · intro ⟨x, e, hx⟩
      have h := pair_identity x w
      rw [hx, hroot, Shell.neg_zero, Shell.add_zero] at h
      rcases Shell.Prime.mul_eq_zero hp h with h0 | h0
      · exact .inl (by rw [e, Shell.Prime.eq_of_sub_eq_zero h0])
      · rw [Shell.add_assoc] at h0
        exact .inr (by rw [e, eq_neg_of_add_eq_zero h0])
    · intro h
      rcases h with h | h
      · exact ⟨w, h, hroot⟩
      · exact ⟨-(w + 1), h, by rw [conj_root_identity]; exact hroot⟩

/-- 48:E1: on the shell `p = 4κ + 1` with `κ = 3m + 1` the product fixes no direction: a root of `x² + x + 1` has
order three, and three does not divide `p − 1`. -/
theorem product_fixed_none (hp : FRC.Nat.isPrime p) {m : Nat} (hκ : p = 4 * (3 * m + 1) + 1) :
    ∀ d : Dir p, product d ≠ d := fun d hd => by
  obtain ⟨x, _, hx⟩ := (product_fixed hp d).1 hd
  have h3 : x * x * x = 1 := cube_of_root hx
  have hx1 : x ≠ 1 := fun e => by
    rw [e, Shell.one_mul] at hx
    exact three_ne_zero hp hκ hx
  have hx2 : x * x ≠ 1 := fun e => by
    rw [e, Shell.one_mul] at h3
    exact hx1 h3
  have hx0 : x ≠ 0 := fun e => by
    rw [e, Shell.zero_mul] at h3
    exact Shell.Prime.one_ne_zero hp h3.symm
  have hord : Shell.Prime.HasOrder x 3 := by
    refine ⟨by decide, by rw [Shell.pow_succ, Shell.pow_succ, Shell.pow_one]; exact h3, fun l hl h0 => ?_⟩
    cases l with
    | zero => exact absurd h0 (Nat.lt_irrefl 0)
    | succ l =>
      cases l with
      | zero => show x ^ 1 ≠ 1; rw [Shell.pow_one]; exact hx1
      | succ l =>
        cases l with
        | zero => show x ^ 2 ≠ 1; rw [Shell.pow_succ, Shell.pow_one]; exact hx2
        | succ l => exact absurd hl (Nat.not_lt_of_le (Nat.le_add_left 3 l))
  have hdvd := Shell.Prime.dvd_of_pow_eq_one hord (Shell.Prime.fermat hp hx0)
  have hmod := (FRC.Nat.dvd_iff_mod (by decide : 0 < 3)).1 hdvd
  have e : p - 1 = 3 * (4 * m + 1) + 1 := by
    rw [hκ]
    show 4 * (3 * m + 1) = 3 * (4 * m + 1) + 1
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_left_comm]
  rw [e, FRC.Nat.add_mul_mod_self_left 1 (4 * m + 1) 3 (by decide)] at hmod
  exact absurd hmod (by decide)

/-- The iterate of a law on the directions. -/
def iter (f : Dir p → Dir p) : Nat → Dir p → Dir p
  | 0, d => d
  | n + 1, d => f (iter f n d)

theorem iter_successor : ∀ n : Nat, iter successor n (some (0 : Shell p)) = some (ofNat n)
  | 0 => rfl
  | n + 1 => by
    show successor (iter successor n (some 0)) = some (ofNat (n + 1))
    rw [iter_successor n]
    exact congrArg some (Kurepa.ofNat_add' n 1)

/-- The successor fixes the antipode and no residue. -/
theorem successor_fixed (hp : FRC.Nat.isPrime p) : ∀ d : Dir p, successor d = d ↔ d = none
  | none => ⟨fun _ => rfl, fun _ => rfl⟩
  | some x => ⟨fun h => by
      have e : x + 1 = x := Option.some.inj h
      have e' : 1 + x = 0 + x := by rw [Shell.add_comm, e, Shell.zero_add]
      exact absurd (Shell.add_right_cancel e') (Shell.Prime.one_ne_zero hp), fun h => (nomatch h)⟩

/-- 48:E1: the successor has two cycles on the directions of a prime shell: it fixes the antipode and no residue, and
it carries the origin to every residue. -/
theorem successor_cycles (hp : FRC.Nat.isPrime p) :
    (∀ d : Dir p, successor d = d ↔ d = none) ∧ ∀ x : Shell p, iter successor x.val (some 0) = some x :=
  ⟨successor_fixed hp, fun x => by rw [iter_successor, ofNat_val]⟩

/-! ## The directions in order, the cycles and the genus -/

/-- The index of a direction: a residue by its representative, the antipode last. -/
def code : Dir p → Nat
  | none => p
  | some x => x.val

/-- The direction of an index. -/
def decode (v : Nat) : Dir p := if v < p then some (ofNat v) else none

theorem code_lt : ∀ d : Dir p, code d < p + 1
  | none => Nat.lt_succ_self p
  | some x => Nat.lt_succ_of_lt x.lt

theorem decode_code : ∀ d : Dir p, decode (code d) = d
  | none => ite_eq_right (Nat.lt_irrefl p)
  | some x => by
    show (if x.val < p then some (ofNat x.val) else none) = some x
    rw [ite_eq_left x.lt, ofNat_val]

theorem code_decode {v : Nat} (hv : v < p + 1) : code (decode v : Dir p) = v := by
  by_cases h : v < p
  · have e : (decode v : Dir p) = some (ofNat v) := ite_eq_left h
    rw [e]
    show (ofNat v : Shell p).val = v
    rw [val_ofNat]
    exact FRC.Nat.mod_eq_of_lt h
  · have e : (decode v : Dir p) = none := ite_eq_right h
    rw [e]
    exact Nat.le_antisymm (Nat.le_of_not_lt h) (Nat.le_of_lt_succ hv)

/-- A law on the directions, read on the indices. -/
def lift (F : Dir p → Dir p) (v : Nat) : Nat := code (F (decode v))

theorem lift_lt (F : Dir p → Dir p) (v : Nat) : lift F v < p + 1 := code_lt _

theorem lift_lift (F G : Dir p → Dir p) (v : Nat) : lift F (lift G v) = lift (fun d => F (G d)) v := by
  show code (F (decode (code (G (decode v))))) = code (F (G (decode v)))
  rw [decode_code]

theorem lift_id {F : Dir p → Dir p} (h : ∀ d, F d = d) {v : Nat} (hv : v < p + 1) : lift F v = v := by
  show code (F (decode v)) = v
  rw [h, code_decode hv]

theorem lift_fixed (F : Dir p → Dir p) {v : Nat} (hv : v < p + 1) : lift F v = v ↔ F (decode v) = decode v :=
  ⟨fun h => by
    have e : decode (lift F v) = F (decode v) := decode_code _
    rw [← e, h],
   fun h => by
    show code (F (decode v)) = v
    rw [h, code_decode hv]⟩

theorem cnt_two (P : Nat → Prop) [DecidablePred P] (n a b : Nat) (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (hP : ∀ k, k < n → (P k ↔ k = a ∨ k = b)) : cnt P n = 2 := by
  have h1 := cnt_remove P a n ha ((hP a ha).2 (.inl rfl))
  have h2 := cnt_remove (fun x => P x ∧ x ≠ a) b n hb ⟨(hP b hb).2 (.inr rfl), fun e => hab e.symm⟩
  have h3 : cnt (fun x => (P x ∧ x ≠ a) ∧ x ≠ b) n = 0 := cnt_zero _ n (fun k hk h => by
    rcases (hP k hk).1 h.1.1 with e | e
    · exact h.1.2 e
    · exact h.2 e)
  rw [← h1, ← h2, h3]

/-- A law with exactly two fixed directions has two fixed indices. -/
theorem fixed_two (F : Dir p → Dir p) (d1 d2 : Dir p) (hne : d1 ≠ d2) (h : ∀ d, F d = d ↔ d = d1 ∨ d = d2) :
    cnt (fun v => lift F v = v) (p + 1) = 2 :=
  cnt_two _ (p + 1) (code d1) (code d2) (code_lt _) (code_lt _)
    (fun e => hne (by rw [← decode_code d1, e, decode_code]))
    (fun k hk => by
      refine (lift_fixed F hk).trans ((h _).trans ⟨?_, ?_⟩)
      · intro hd
        rcases hd with hd | hd
        · exact .inl (by rw [← hd, code_decode hk])
        · exact .inr (by rw [← hd, code_decode hk])
      · intro hd
        rcases hd with hd | hd
        · exact .inl (by rw [hd, decode_code])
        · exact .inr (by rw [hd, decode_code]))

/-- A law with no fixed direction has no fixed index. -/
theorem fixed_zero (F : Dir p → Dir p) (h : ∀ d, F d ≠ d) : cnt (fun v => lift F v = v) (p + 1) = 0 :=
  cnt_zero _ _ (fun _ hk e => h _ ((lift_fixed F hk).1 e))

/-- The number of cycles of the inversion on the `p + 1` directions, each cycle counted by its least index. -/
def inversionCycles (p : Nat) [Pos p] : Nat :=
  cnt (fun v => v ≤ lift (inversion (p := p)) v) (p + 1)

/-- The number of cycles of the product on the `p + 1` directions, each cycle counted by its least index. -/
def productCycles (p : Nat) [Pos p] : Nat :=
  cnt (fun v => v ≤ lift (product (p := p)) v ∧ v ≤ lift (product (p := p)) (lift (product (p := p)) v)) (p + 1)

/-- 48:E1: on the shell `p = 4κ + 1` the inversion has `(p + 3)/2` cycles. -/
theorem inversion_cycles (hp : FRC.Nat.isPrime p) {κ : Nat} (hκ : p = 4 * κ + 1) : 2 * inversionCycles p = p + 3 := by
  have h := involution_cycles (lift (inversion (p := p))) (p + 1) (fun x _ => lift_lt _ x)
    (fun x hx => by rw [lift_lift]; exact lift_id (inversion_inversion hp) hx)
  obtain ⟨i, hne, hfix⟩ := inversion_fixed_pair hp hκ
  rw [fixed_two inversion (some i) (some (-i)) (fun e => hne (Option.some.inj e)) hfix] at h
  exact h

theorem product_cycles (hp : FRC.Nat.isPrime p) :
    3 * productCycles p = p + 1 + 2 * cnt (fun v => lift (product (p := p)) v = v) (p + 1) :=
  order_three_cycles (lift (product (p := p))) (p + 1) (fun x _ => lift_lt _ x)
    (fun x hx => by rw [lift_lift, lift_lift]; exact lift_id (product_cube hp) hx)

/-- 48:E1: with `κ = 3m` the product has `(p + 5)/3` cycles. -/
theorem product_cycles_three (hp : FRC.Nat.isPrime p) {m : Nat} (hκ : p = 4 * (3 * m) + 1) :
    3 * productCycles p = p + 5 := by
  have h := product_cycles hp
  obtain ⟨w, hne, hfix⟩ := product_fixed_pair hp hκ
  rw [fixed_two product (some w) (some (-(w + 1))) (fun e => hne (Option.some.inj e)) hfix] at h
  exact h

/-- 48:E1: with `κ = 3m + 1` the product has `(p + 1)/3` cycles. -/
theorem product_cycles_one (hp : FRC.Nat.isPrime p) {m : Nat} (hκ : p = 4 * (3 * m + 1) + 1) :
    3 * productCycles p = p + 1 := by
  have h := product_cycles hp
  rw [fixed_zero product (product_fixed_none hp hκ)] at h
  exact h

theorem lin_a : ∀ m : Nat, 4 * (3 * m) + 1 + 3 = 2 * (6 * m + 2)
  | 0 => rfl
  | m + 1 => congrArg (fun t => t + 12) (lin_a m)

theorem lin_b : ∀ m : Nat, 4 * (3 * m) + 1 + 5 = 3 * (4 * m + 2)
  | 0 => rfl
  | m + 1 => congrArg (fun t => t + 12) (lin_b m)

theorem shuffle (A B C : Nat) : 2 + (A + 2) + (B + 2) + C = A + B + C + 6 := by
  rw [Nat.add_comm 2 (A + 2)]
  show A + 4 + (B + 2) + C = A + B + C + 6
  rw [Nat.add_right_comm A 4 (B + 2)]
  show A + B + 6 + C = A + B + C + 6
  rw [Nat.add_right_comm (A + B) 6 C]

theorem shuffle' (A B C : Nat) : 2 + (A + 4) + (B + 2) + C = A + B + C + 8 := by
  rw [Nat.add_comm 2 (A + 4)]
  show A + 6 + (B + 2) + C = A + B + C + 8
  rw [Nat.add_right_comm A 6 (B + 2)]
  show A + B + 8 + C = A + B + C + 8
  rw [Nat.add_right_comm (A + B) 8 C]

theorem twelve (m : Nat) : 6 * m + 4 * m + 2 * m = 4 * (3 * m) := by
  have h : (6 + 4 + 2) * m = 6 * m + 4 * m + 2 * m := by rw [FRC.Nat.add_mul, FRC.Nat.add_mul]
  have h' : 4 * 3 * m = 4 * (3 * m) := FRC.Nat.mul_assoc 4 3 m
  exact h.symm.trans h'

theorem lin_c (m : Nat) : 2 + (6 * m + 2) + (4 * m + 2) + 2 * m = 4 * (3 * m) + 1 + 5 :=
  (shuffle _ _ _).trans (congrArg (fun t => t + 6) (twelve m))

theorem lin_d : ∀ m : Nat, 4 * (3 * m + 1) + 1 + 3 = 2 * (6 * m + 4)
  | 0 => rfl
  | m + 1 => congrArg (fun t => t + 12) (lin_d m)

theorem lin_e : ∀ m : Nat, 4 * (3 * m + 1) + 1 + 1 = 3 * (4 * m + 2)
  | 0 => rfl
  | m + 1 => congrArg (fun t => t + 12) (lin_e m)

theorem lin_f (m : Nat) : 2 + (6 * m + 4) + (4 * m + 2) + 2 * (m + 1) = 4 * (3 * m + 1) + 1 + 5 :=
  congrArg (fun t => t + 2) ((shuffle' _ _ _).trans (congrArg (fun t => t + 8) (twelve m)))

/-- 48:E1 with `κ = 3m`: two cycles of the successor, the cycles of the inversion and of the product, and twice
`N = m` make `p + 5`; by Euler's relation the genus is `m − 1`. -/
theorem genus_three (hp : FRC.Nat.isPrime p) {m : Nat} (hκ : p = 4 * (3 * m) + 1) :
    2 + inversionCycles p + productCycles p + 2 * m = p + 5 := by
  have he : inversionCycles p = 6 * m + 2 :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ((inversion_cycles hp hκ).trans (by rw [hκ]; exact lin_a m))
  have hf : productCycles p = 4 * m + 2 :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) ((product_cycles_three hp hκ).trans (by rw [hκ]; exact lin_b m))
  rw [he, hf, hκ]
  exact lin_c m

/-- 48:E1 with `κ = 3m + 1`: the same count with `N = m + 1`; the genus is `m`. -/
theorem genus_one (hp : FRC.Nat.isPrime p) {m : Nat} (hκ : p = 4 * (3 * m + 1) + 1) :
    2 + inversionCycles p + productCycles p + 2 * (m + 1) = p + 5 := by
  have he : inversionCycles p = 6 * m + 4 :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ((inversion_cycles hp hκ).trans (by rw [hκ]; exact lin_d m))
  have hf : productCycles p = 4 * m + 2 :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) ((product_cycles_one hp hκ).trans (by rw [hκ]; exact lin_e m))
  rw [he, hf, hκ]
  exact lin_f m

omit [Pos p] in
theorem lt_three {r : Nat} (h : r < 3) : r = 0 ∨ r = 1 ∨ r = 2 :=
  match r, h with
  | 0, _ => .inl rfl
  | 1, _ => .inr (.inl rfl)
  | 2, _ => .inr (.inr rfl)
  | r + 3, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 r))

omit [Pos p] in
/-- On a prime shell `p = 4κ + 1` the capacity is `3m` or `3m + 1`: with `κ = 3m + 2` three divides `p`. -/
theorem capacity_cases (hp : FRC.Nat.isPrime p) {κ : Nat} (hκ : p = 4 * κ + 1) :
    (∃ m, κ = 3 * m) ∨ (∃ m, κ = 3 * m + 1) := by
  obtain ⟨m, hm⟩ := FRC.Nat.mod_spec 3 (by decide) κ
  rcases lt_three (FRC.Nat.mod_lt' κ (by decide : 0 < 3)) with hr | hr | hr
  · exact .inl ⟨m, by rw [hr] at hm; exact hm⟩
  · exact .inr ⟨m, by rw [hr] at hm; exact hm⟩
  · exfalso
    rw [hr] at hm
    have e : p = 3 * (4 * m + 3) := by
      rw [hκ, hm]
      show 4 * (3 * m) + 9 = 3 * (4 * m) + 9
      rw [Nat.mul_left_comm]
    have h0 : p % 3 = 0 := by
      rw [e]
      exact FRC.Nat.add_mul_mod_self_left 0 (4 * m + 3) 3 (by decide)
    have h5 : 5 ≤ p := by
      cases κ with
      | zero => exact absurd hp.1 (by rw [hκ]; decide)
      | succ k => rw [hκ]; exact Nat.le_add_left 5 (4 * k)
    exact hp.2 3 (Nat.lt_of_lt_of_le (by decide) h5) (by decide) h0

/-- 48:E1, the genus of the map of a prime shell `p = 4κ + 1`. With `N = ⌈κ/3⌉`, that is `κ ≤ 3N < κ + 3`, the two
cycles of the successor, the cycles of the inversion and the cycles of the product satisfy
`2 + c(inversion) + c(product) + 2N = p + 5`. Euler's relation `c(successor) + c(inversion) + c(product) − (p + 1) =
2 − 2g` on the `p + 1` directions then gives the genus `g = N − 1`. -/
theorem genus (hp : FRC.Nat.isPrime p) {κ N : Nat} (hκ : p = 4 * κ + 1) (h1 : κ ≤ 3 * N) (h2 : 3 * N < κ + 3) :
    2 + inversionCycles p + productCycles p + 2 * N = p + 5 := by
  rcases capacity_cases hp hκ with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [hm] at h1 h2 hκ
    have hle : m ≤ N := Nat.le_of_mul_le_mul_left h1 (by decide)
    have hge : N ≤ m := by
      rcases Nat.lt_or_ge N (m + 1) with h | h
      · exact Nat.le_of_lt_succ h
      · exact absurd (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 3 h) h2) (Nat.lt_irrefl _)
    rw [Nat.le_antisymm hge hle]
    exact genus_three hp hκ
  · rw [hm] at h1 h2 hκ
    have hle : m + 1 ≤ N := by
      rcases Nat.lt_or_ge m N with h | h
      · exact h
      · exact absurd (Nat.le_trans h1 (Nat.mul_le_mul_left 3 h)) (Nat.not_succ_le_self _)
    have hge : N ≤ m + 1 := by
      rcases Nat.lt_or_ge N (m + 2) with h | h
      · exact Nat.le_of_lt_succ h
      · have h' : 3 * m + 6 < 3 * m + 4 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 3 h) h2
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_right (3 * m + 4) 2) h') (Nat.lt_irrefl _)
    rw [Nat.le_antisymm hge hle]
    exact genus_one hp hκ

/-- 48:E2: the map of a prime shell `p = 4κ + 1` is planar exactly on the shells 5 and 13. Planar is Euler's relation
with genus zero: the cycles of the three laws number `(p + 1) + 2`. -/
theorem planar_iff (hp : FRC.Nat.isPrime p) {κ : Nat} (hκ : p = 4 * κ + 1) :
    2 + inversionCycles p + productCycles p = p + 3 ↔ p = 5 ∨ p = 13 := by
  rcases capacity_cases hp hκ with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [hm] at hκ
    have G := genus_three hp hκ
    constructor
    · intro h
      rw [h] at G
      have e : 2 * m = 2 * 1 := Nat.add_left_cancel G
      have hm1 : m = 1 := Nat.eq_of_mul_eq_mul_left (by decide) e
      exact .inr (hκ.trans (by rw [hm1]))
    · intro h
      have hm1 : m = 1 := by
        rcases h with h | h
        · have e : 4 * (3 * m) + 1 = 5 := hκ.symm.trans h
          exact match m, e with
            | 0, e => absurd e (by decide)
            | m + 1, e => absurd (Nat.le_trans (Nat.le_add_left 13 (4 * (3 * m)) : 13 ≤ 4 * (3 * (m + 1)) + 1)
                (Nat.le_of_eq e)) (by decide)
        · have e : 4 * (3 * m) + 1 = 13 := hκ.symm.trans h
          exact match m, e with
            | 0, e => absurd e (by decide)
            | 1, _ => rfl
            | m + 2, e => absurd (Nat.le_trans (Nat.le_add_left 25 (4 * (3 * m)) : 25 ≤ 4 * (3 * (m + 2)) + 1)
                (Nat.le_of_eq e)) (by decide)
      rw [hm1] at G
      exact Nat.add_right_cancel (G : 2 + inversionCycles p + productCycles p + 2 = p + 3 + 2)
  · rw [hm] at hκ
    have G := genus_one hp hκ
    constructor
    · intro h
      rw [h] at G
      have e : 2 * (m + 1) = 2 * 1 := Nat.add_left_cancel G
      have hm0 : m = 0 := Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (by decide) e)
      exact .inl (hκ.trans (by rw [hm0]))
    · intro h
      have hm0 : m = 0 := by
        rcases h with h | h
        · have e : 4 * (3 * m + 1) + 1 = 5 := hκ.symm.trans h
          exact match m, e with
            | 0, _ => rfl
            | m + 1, e => absurd (Nat.le_trans (Nat.le_add_left 17 (4 * (3 * m)) : 17 ≤ 4 * (3 * (m + 1) + 1) + 1)
                (Nat.le_of_eq e)) (by decide)
        · have e : 4 * (3 * m + 1) + 1 = 13 := hκ.symm.trans h
          exact match m, e with
            | 0, e => absurd e (by decide)
            | 1, e => absurd e (by decide)
            | m + 2, e => absurd (Nat.le_trans (Nat.le_add_left 29 (4 * (3 * m)) : 29 ≤ 4 * (3 * (m + 2) + 1) + 1)
                (Nat.le_of_eq e)) (by decide)
      rw [hm0] at G
      exact Nat.add_right_cancel (G : 2 + inversionCycles p + productCycles p + 2 = p + 3 + 2)

end FRC.ShellMap
