import FrcCore.Theme.Gauss

/-!
# The norm law of the Gauss sum modulo `4κ`

`ζ` is an element of a commutative ring with `ζ^{4κ} = 1` and the orthogonality relations modulo `4κ` (`Root ζ (4κ)`):
for a frame `g` of a shell `p = 4κ + 1` the element `g` itself, since `g^a ≠ 1` for `0 < a < 4κ` and the shell is a
field. The quadratic sum `S(α) = Σ_{y mod 4κ} ζ^{α y²}` obeys `S(1) S(−1) = 2 · 4κ`: the sum `Σ_x ζ^{−2tx}` is `4κ`
at `t = 0` and `t = 2κ` and `0` otherwise, and `ζ^{−(2κ)²} = 1`. A part of the proof of the frame law of the sign (row 42:C16). No axioms.
-/

namespace FRC
namespace Cyclo
namespace FrameSign

variable {R : Type} [CRing R] {m : Nat} [Pos m] {z : R}

theorem four_eq {κ : Nat} : 4 * κ = 2 * κ + 2 * κ := FRC.Nat.add_mul 2 2 κ

/-- `v + v ≡ 0 (mod 4κ)` with `v < 4κ` forces `v = 0` or `v = 2κ`. -/
theorem double_zero {κ v : Nat} (hm : m = 4 * κ) (hv : v < m) (h : (v + v) % m = 0) : v = 0 ∨ v = 2 * κ := by
  have h4 : m = 2 * κ + 2 * κ := hm.trans four_eq
  match Nat.lt_or_ge (v + v) m with
  | Or.inl hl =>
    rw [FRC.Nat.mod_eq_of_lt hl] at h
    exact Or.inl (Nat.le_antisymm (h ▸ Nat.le_add_right v v) (Nat.zero_le v))
  | Or.inr hg =>
    rw [FRC.Nat.mod_eq_sub_mod Pos.pos hg,
      FRC.Nat.mod_eq_of_lt (FRC.Nat.sub_lt_of_lt_add (Nat.add_lt_add hv hv) hg)] at h
    have e : v + v = m := Nat.le_antisymm (by
      have := FRC.Nat.le_add_of_sub_le hg (Nat.le_of_eq h); rw [Nat.zero_add] at this; exact this) hg
    rw [h4] at e
    refine Or.inr ?_
    match Nat.lt_or_ge v (2 * κ) with
    | Or.inl hl => exact absurd e (Nat.ne_of_lt (Nat.add_lt_add hl hl))
    | Or.inr hg2 =>
      match Nat.lt_or_ge (2 * κ) v with
      | Or.inl hl => exact absurd e.symm (Nat.ne_of_lt (Nat.add_lt_add hl hl))
      | Or.inr hl2 => exact Nat.le_antisymm hl2 hg2

theorem kappa_pos {κ : Nat} (hm : m = 4 * κ) : 0 < κ :=
  match κ, hm with
  | 0, hm => absurd (show 0 < 0 by have h0 : 0 < m := Pos.pos; rw [hm] at h0; exact h0) (Nat.lt_irrefl 0)
  | k + 1, _ => Nat.zero_lt_succ k

theorem half_lt {κ : Nat} (hm : m = 4 * κ) : 2 * κ < m := by
  rw [hm.trans four_eq]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.zero_lt_succ 1) (kappa_pos hm))

theorem half_val {κ : Nat} (hm : m = 4 * κ) : (Shell.ofNat (2 * κ) : Shell m).val = 2 * κ :=
  FRC.Nat.mod_eq_of_lt (half_lt hm)

theorem half_ne {κ : Nat} (hm : m = 4 * κ) : (Shell.ofNat (2 * κ) : Shell m) ≠ 0 := fun h => by
  have := congrArg Shell.val h
  rw [half_val hm, Shell.val_zero] at this
  exact Nat.ne_of_gt (Nat.mul_pos (Nat.zero_lt_succ 1) (kappa_pos hm)) this

theorem dbl (t : Shell m) : (1 + 1) * 1 * t = t + t := by
  rw [Shell.mul_one, ← Shell.Frame.two_eq_one_add_one, Shell.Frame.two_mul']

theorem half_dbl {κ : Nat} (hm : m = 4 * κ) : (1 + 1) * 1 * (Shell.ofNat (2 * κ) : Shell m) = 0 := by
  rw [dbl]
  apply Shell.ext
  rw [Shell.val_add, half_val hm, ← four_eq, ← hm, FRC.Nat.mod_self m Pos.pos]; rfl

theorem half_sq {κ : Nat} (hm : m = 4 * κ) : (Shell.ofNat (2 * κ) : Shell m) * Shell.ofNat (2 * κ) = 0 := by
  apply Shell.ext
  have e : (2 * κ) * (2 * κ) = m * κ := by
    rw [hm, FRC.Nat.mul_assoc, FRC.Nat.mul_left_comm κ 2 κ, FRC.Nat.mul_assoc 4]
    exact (FRC.Nat.mul_assoc 2 2 (κ * κ)).symm
  rw [Shell.val_mul, half_val hm, e]
  exact FRC.Nat.add_mul_mod_self_left 0 κ m Pos.pos

/-- The solutions of `−2t = 0` modulo `4κ` are `0` and `2κ`. -/
theorem dbl_zero {κ : Nat} (hm : m = 4 * κ) {t : Shell m} (h : -((1 + 1) * 1 * t) = 0) :
    t = 0 ∨ t = Shell.ofNat (2 * κ) := by
  have h1 : (1 + 1) * 1 * t = 0 := by
    have := congrArg (fun s => -s) h
    rw [Shell.neg_neg, Shell.neg_zero] at this; exact this
  rw [dbl] at h1
  have h2 := congrArg Shell.val h1
  rw [Shell.val_add, Shell.val_zero] at h2
  exact match double_zero hm t.lt h2 with
    | Or.inl e => Or.inl (Shell.ext (e.trans Shell.val_zero.symm))
    | Or.inr e => Or.inr (Shell.ext (e.trans (half_val hm).symm))

/-- The norm law: `S(1) S(−1) = 4κ + 4κ` for the quadratic sum modulo `4κ`. -/
theorem norm_law {κ : Nat} (hm : m = 4 * κ) (H : Root z m) :
    gsum z (1 : Shell m) * gsum z (-1 : Shell m) = rnat m + rnat m := by
  unfold gsum
  rw [ssum_mul_ssum]
  have e1 : ∀ x : Shell m, ssum (fun y : Shell m => psi z (1 * (x * x)) * psi z (-1 * (y * y)))
      = ssum (fun t : Shell m => psi z (-1 * (t * t)) * psi z (-((1 + 1) * 1 * t) * x)) := by
    intro x
    rw [← ssum_bij (fun t => x + t) (fun y => -x + y)
      (fun t => by rw [← Shell.add_assoc, Shell.neg_add, Shell.zero_add])
      (fun y => by rw [← Shell.add_assoc, Shell.add_neg, Shell.zero_add])
      (fun y => psi z (1 * (x * x)) * psi z (-1 * (y * y)))]
    refine ssum_congr (fun t => ?_)
    show psi z (1 * (x * x)) * psi z (-1 * ((x + t) * (x + t))) = psi z (-1 * (t * t)) * psi z (-((1 + 1) * 1 * t) * x)
    rw [← psi_add H.pow_p, ← psi_add H.pow_p, conj_id]
  rw [ssum_congr e1, ssum_swap]
  have e2 : ∀ t : Shell m, ssum (fun x : Shell m => psi z (-1 * (t * t)) * psi z (-((1 + 1) * 1 * t) * x))
      = (ind t 0 + ind t (Shell.ofNat (2 * κ))) * rnat m := by
    intro t
    rw [ssum_mul_left, orth_sum H]
    unfold ind
    exact match decEq t 0 with
      | isTrue ht => by
          have e3 : -((1 + 1) * 1 * (0 : Shell m)) = 0 := by rw [Shell.mul_zero, Shell.neg_zero]
          have e4 : -1 * ((0 : Shell m) * 0) = 0 := by rw [Shell.mul_zero, Shell.mul_zero]
          have e5 : ¬ ((0 : Shell m) = Shell.ofNat (2 * κ)) := fun h => half_ne hm h.symm
          rw [ht, ite_eq_left rfl, ite_eq_right e5, e3, e4, ite_eq_left rfl, psi_zero, CR.one_mul, CR.add_zero,
            CR.one_mul]
      | isFalse ht => match decEq t (Shell.ofNat (2 * κ)) with
        | isTrue hh => by
            have e4 : -1 * ((Shell.ofNat (2 * κ) : Shell m) * Shell.ofNat (2 * κ)) = 0 := by
              rw [half_sq hm, Shell.mul_zero]
            have e3 : -((1 + 1) * 1 * (Shell.ofNat (2 * κ) : Shell m)) = 0 := by rw [half_dbl hm, Shell.neg_zero]
            have e5 : ¬ ((Shell.ofNat (2 * κ) : Shell m) = 0) := half_ne hm
            rw [hh, ite_eq_right e5, ite_eq_left rfl, e3, e4, ite_eq_left rfl, psi_zero, CR.one_mul, CR.zero_add,
              CR.one_mul]
        | isFalse hh => by
            rw [ite_eq_right ht, ite_eq_right hh, CR.zero_add, CR.zero_mul, ite_eq_right, CR.mul_zero]
            intro h0
            exact match dbl_zero hm h0 with
              | Or.inl e => ht e
              | Or.inr e => hh e
  rw [ssum_congr e2, ssum_congr (fun t => CR.right_distrib (ind t 0) (ind t (Shell.ofNat (2 * κ))) (rnat m)),
    ssum_add, ssum_single (0 : Shell m) (fun _ => rnat m), ssum_single (Shell.ofNat (2 * κ)) (fun _ => rnat m)]


/-! ## The frame: the shell as the ring of values, `g` as the root modulo `4κ` -/

section shell
variable {p : Nat} [Pos p]

/-- The shell as a commutative ring of values. -/
instance shellCRing : CRing (Shell p) where
  zero := 0
  one := 1
  add_assoc := Shell.add_assoc
  add_comm := Shell.add_comm
  zero_add := Shell.zero_add
  add_neg := Shell.add_neg
  mul_assoc := Shell.mul_assoc
  mul_comm := Shell.mul_comm
  one_mul := Shell.one_mul
  left_distrib := Shell.left_distrib

theorem rpow_eq (x : Shell p) : ∀ n, rpow x n = x ^ n
  | 0 => rfl
  | n + 1 => by rw [rpow_succ, rpow_eq x n]; rfl

theorem rnat_eq : ∀ n, (rnat n : Shell p) = Shell.ofNat n
  | 0 => Shell.ext (FRC.Nat.zero_mod p).symm
  | n + 1 => by
    rw [rnat_succ, rnat_eq n]
    apply Shell.ext
    show ((n % p) + 1 % p) % p = (n + 1) % p
    exact (FRC.Nat.add_mod n 1 p Pos.pos).symm

theorem geo_id (b w : Shell p) : (b + -1) + (w + -1) * b = b * w + -1 :=
  Shell.Frame.RE.sound (Shell.Frame.look [b, w])
    (.add (.add (.var 0) (.neg .one)) (.mul (.add (.var 1) (.neg .one)) (.var 0)))
    (.add (.mul (.var 0) (.var 1)) (.neg .one)) (by decide +kernel)

/-- The geometric sum: `(w − 1) Σ_{l<n} w^l = w^n − 1`. -/
theorem geo (w : Shell p) : ∀ n, (w + -1) * rsum (fun l => rpow w l) n = rpow w n + -1
  | 0 => by
    show (w + -1) * (0 : Shell p) = (1 : Shell p) + -1
    rw [Shell.mul_zero, Shell.add_neg]
  | n + 1 => by
    rw [rsum_succ, Shell.left_distrib, geo w n, rpow_succ]
    exact geo_id (rpow w n) w

variable {κ : Nat} {g : Shell p} {m : Nat} [Pos m]

/-- A frame `g` of `p = 4κ + 1` is a root of order `4κ` with the orthogonality relations modulo `4κ`. -/
theorem frame_root (F : Shell.Frame p κ g) (hm : m = 4 * κ) : Root g m where
  pow_p := by rw [rpow_eq, hm, ← F.n_eq]; exact F.prim.1
  orth := fun a ha => by
    have hgm : rpow g m = 1 := by rw [rpow_eq, hm, ← F.n_eq]; exact F.prim.1
    have e : ssum (fun x : Shell m => psi g (a * x)) = rsum (fun l => rpow (rpow g a.val) l) m := by
      unfold ssum
      refine rsum_congr m (fun l hl => ?_)
      show rpow g ((a.val * (l % m)) % m) = rpow (rpow g a.val) l
      rw [← rpow_mod hgm, FRC.Nat.mod_eq_of_lt hl, rpow_mul]
    rw [e]
    have hw : rpow g a.val + -1 ≠ 0 := fun h0 => by
      have h1 : g ^ a.val = 1 := by rw [← rpow_eq]; exact CR.eq_of_sub_eq_zero h0
      have hlt : a.val < p - 1 := by rw [F.n_eq, ← hm]; exact a.lt
      have hpos : 0 < a.val := match a, ha with
        | ⟨0, _⟩, ha => absurd (Shell.ext rfl) ha
        | ⟨k + 1, _⟩, _ => Nat.zero_lt_succ k
      exact F.prim.2 a.val hlt hpos h1
    have hz : (rpow g a.val + -1) * rsum (fun l => rpow (rpow g a.val) l) m = 0 := by
      rw [geo, ← rpow_mul, Nat.mul_comm a.val m, rpow_mul, hgm, one_rpow, Shell.add_neg]
    exact match F.mul_eq_zero hz with
      | Or.inl h => absurd h hw
      | Or.inr h => h

/-- The norm law on the shell: `S(g) S(g⁻¹) = −2`, where `S(g) = Σ_{y mod 4κ} g^{y²}` and `S(g⁻¹) = Σ g^{−y²}`. -/
theorem frame_norm (F : Shell.Frame p κ g) (hm : m = 4 * κ) :
    gsum g (1 : Shell m) * gsum g (-1 : Shell m) = -(1 + 1) := by
  rw [norm_law hm (frame_root F hm), rnat_eq, hm]
  have e : (Shell.ofNat (4 * κ) : Shell p) = -1 := by
    have h := F.two_pi; unfold Shell.Frame.halfPeriod at h; rw [← FRC.Nat.mul_assoc] at h; exact h
  rw [e]
  exact (Shell.neg_add_rev 1 1).symm

/-- The conjugate frame: if `S(g) = ε(1 + i)` and `S(g⁻¹) = ε'(1 − i)` with `ε² = 1`, then `ε' = −ε`
(the case `u = −1` of the frame law of 42:C16). -/
theorem conj_sign (F : Shell.Frame p κ g) (hm : m = 4 * κ) {ε ε' : Shell p} (hε : ε * ε = 1)
    (h1 : gsum g (1 : Shell m) = ε * (1 + Shell.Frame.quarterTurn g κ))
    (h2 : gsum g (-1 : Shell m) = ε' * (1 + -(Shell.Frame.quarterTurn g κ))) : ε' = -ε := by
  have hn := frame_norm F hm
  rw [h1, h2] at hn
  have hi : Shell.Frame.quarterTurn g κ * Shell.Frame.quarterTurn g κ = -1 := F.quarter_turn_sq
  have e1 : ∀ e e' i : Shell p, e * (1 + i) * (e' * (1 + -i)) = e * e' * (1 + -(i * i)) := fun e e' i =>
    Shell.Frame.RE.sound (Shell.Frame.look [e, e', i])
      (.mul (.mul (.var 0) (.add .one (.var 2))) (.mul (.var 1) (.add .one (.neg (.var 2)))))
      (.mul (.mul (.var 0) (.var 1)) (.add .one (.neg (.mul (.var 2) (.var 2))))) (by decide +kernel)
  rw [e1, hi, Shell.neg_neg] at hn
  have e2 : ∀ q : Shell p, q * (1 + 1) + (1 + 1) = (q + 1) * (1 + 1) := fun q =>
    Shell.Frame.RE.sound (Shell.Frame.look [q])
      (.add (.mul (.var 0) (.add .one .one)) (.add .one .one))
      (.mul (.add (.var 0) .one) (.add .one .one)) (by decide +kernel)
  have h3 : (ε * ε' + 1) * (1 + 1) = 0 := by
    rw [← e2, hn]; exact Shell.neg_add _
  have h4 : ε * ε' + 1 = 0 := match F.mul_eq_zero h3 with
    | Or.inl h => h
    | Or.inr h => absurd (by rw [Shell.Frame.two_eq_one_add_one]; exact h) F.two_ne_zero
  have h5 : ε * ε' = -1 := Shell.neg_unique (a := (1 : Shell p)) (by rw [Shell.add_comm]; exact h4) (Shell.add_neg 1)
  calc ε' = ε * ε * ε' := by rw [hε, Shell.one_mul]
    _ = ε * (ε * ε') := Shell.mul_assoc _ _ _
    _ = -ε := by rw [h5, ← Shell.mul_neg, Shell.mul_one]

end shell

/-! ## The square classes: `S(g^{v²}) = S(g)` and `ε(g^{v²}) = ε(g)` -/

section squares
variable {R : Type} [CRing R] {z : R}

/-- `S_{ζ^a}(α) = S_ζ(a α)`. -/
theorem gsum_pow {n : Nat} [Pos n] (hz : rpow z n = 1) (a α : Shell n) : gsum (rpow z a.val) α = gsum z (a * α) := by
  unfold gsum
  refine ssum_congr (fun y => ?_)
  show rpow (rpow z a.val) (α * (y * y)).val = rpow z (a * α * (y * y)).val
  rw [← rpow_mul, rpow_mod hz, Shell.mul_assoc]; rfl

/-- The substitution by a unit square modulo `n`: `S_{ζ^{v²}}(1) = S_ζ(1)`. -/
theorem square_sum {n : Nat} [Pos n] (hz : rpow z n = 1) {v v' : Shell n} (hv : v * v' = 1) :
    gsum (rpow z (v * v).val) (1 : Shell n) = gsum z (1 : Shell n) := by
  rw [gsum_pow hz, Shell.mul_one, ← Shell.one_mul (v * v), gauss_unit hv]

end squares

section squareframe
variable {p : Nat} [Pos p] {κ : Nat} {g : Shell p} {m : Nat} [Pos m]

theorem two_mul_mod_two (x : Nat) : (2 * x) % 2 = 0 := FRC.Nat.add_mul_mod_self_left 0 x 2 (Nat.zero_lt_succ 1)

theorem one_lt (hm : m = 4 * κ) : 1 < m :=
  Nat.lt_of_le_of_lt (Nat.mul_pos (Nat.zero_lt_succ 1) (kappa_pos hm)) (half_lt hm)

/-- A unit modulo `4κ` is odd. -/
theorem unit_odd (hm : m = 4 * κ) {v v' : Shell m} (hv : v * v' = 1) : v.val % 2 = 1 := by
  have h1 : (v.val * v'.val) % m = 1 := (congrArg Shell.val hv).trans (FRC.Nat.mod_eq_of_lt (one_lt hm))
  match FRC.Nat.mod_spec 2 (Nat.zero_lt_succ 1) v.val with
  | ⟨k, hk⟩ =>
    match Nat.lt_or_ge (v.val % 2) 1 with
    | Or.inr hge => exact Nat.le_antisymm (Nat.le_of_lt_succ (FRC.Nat.mod_lt' v.val (Nat.zero_lt_succ 1))) hge
    | Or.inl hlt =>
      have h0 : v.val % 2 = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hlt) (Nat.zero_le _)
      rw [h0, Nat.add_zero] at hk
      match FRC.Nat.mod_spec m Pos.pos (v.val * v'.val) with
      | ⟨q, hq⟩ =>
        rw [h1, hk, FRC.Nat.mul_assoc] at hq
        have e : m * q = 2 * (2 * (κ * q)) := by
          rw [hm, FRC.Nat.mul_assoc]; exact FRC.Nat.mul_assoc 2 2 (κ * q)
        rw [e] at hq
        have e2 : (2 * (k * v'.val)) % 2 = (2 * (2 * (κ * q)) + 1) % 2 := congrArg (· % 2) hq
        rw [two_mul_mod_two, FRC.Nat.add_mul_mod_self_left 1 _ 2 (Nat.zero_lt_succ 1)] at e2
        exact absurd e2 (by decide)

theorem ringN (k : Nat) : (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 := by
  have a1 : (2 * k + 1) * (2 * k + 1) = (2 * k + 1) * (2 * k) + (2 * k + 1) := by
    rw [Nat.left_distrib (2 * k + 1) (2 * k) 1, Nat.mul_one]
  have a2 : (2 * k + 1) * (2 * k) = 2 * k * (2 * k) + 2 * k := by rw [FRC.Nat.add_mul, Nat.one_mul]
  have a3 : 2 * k * (2 * k) = 4 * (k * k) := by
    rw [FRC.Nat.mul_assoc, FRC.Nat.mul_left_comm k 2 k, ← FRC.Nat.mul_assoc 2 2 (k * k)]
  have a4 : 4 * (k * (k + 1)) = 4 * (k * k) + 4 * k := by
    rw [Nat.left_distrib k k 1, Nat.mul_one, Nat.left_distrib]
  rw [a1, a2, a3, a4, ← Nat.add_assoc, Nat.add_assoc (4 * (k * k)) (2 * k) (2 * k), ← four_eq]

/-- The square of a unit modulo `4κ` is `1` modulo `4`. -/
theorem square_mod_four (hm : m = 4 * κ) {v v' : Shell m} (hv : v * v' = 1) : (v * v).val % 4 = 1 := by
  match FRC.Nat.mod_spec 2 (Nat.zero_lt_succ 1) v.val with
  | ⟨k, hk⟩ =>
    rw [unit_odd hm hv] at hk
    have hsq : v.val * v.val = 4 * (k * (k + 1)) + 1 := by rw [hk]; exact ringN k
    match FRC.Nat.mod_spec m Pos.pos (v.val * v.val) with
    | ⟨q, hq⟩ =>
      show (v.val * v.val % m) % 4 = 1
      have e : m * q = 4 * (κ * q) := by rw [hm, FRC.Nat.mul_assoc]
      rw [e] at hq
      have e2 : (v.val * v.val) % 4 = (4 * (κ * q) + v.val * v.val % m) % 4 := congrArg (· % 4) hq
      rw [FRC.Nat.add_mul_mod_self_left _ _ 4 (Nat.zero_lt_succ 3)] at e2
      have e3 : (v.val * v.val) % 4 = 1 := by
        rw [hsq, FRC.Nat.add_mul_mod_self_left _ _ 4 (Nat.zero_lt_succ 3)]
      exact e2.symm.trans e3

/-- The quarter-turn of the frame `g^{v²}` is the quarter-turn of `g`. -/
theorem square_quarter (F : Shell.Frame p κ g) (hm : m = 4 * κ) {v v' : Shell m} (hv : v * v' = 1) :
    Shell.Frame.quarterTurn (g ^ (v * v).val) κ = Shell.Frame.quarterTurn g κ := by
  unfold Shell.Frame.quarterTurn
  congr 1
  match FRC.Nat.mod_spec 4 (Nat.zero_lt_succ 3) (v * v).val with
  | ⟨j, hj⟩ =>
    rw [square_mod_four hm hv] at hj
    rw [← Shell.pow_mul, Nat.mul_comm (v * v).val κ, Shell.pow_mul, hj, Shell.pow_add, Shell.pow_mul,
      F.quarter_turn_order.2, Shell.one_pow, Shell.one_mul, Shell.pow_one]

/-- The square classes of the frame law: if `S(g) = ε(1 + i)` and `S(g^{v²}) = ε'(1 + i(g^{v²}))`, then `ε' = ε`. -/
theorem square_sign (F : Shell.Frame p κ g) (hm : m = 4 * κ) {v v' : Shell m} (hv : v * v' = 1) {ε ε' : Shell p}
    (h1 : gsum g (1 : Shell m) = ε * (1 + Shell.Frame.quarterTurn g κ))
    (h2 : gsum (g ^ (v * v).val) (1 : Shell m) = ε' * (1 + Shell.Frame.quarterTurn (g ^ (v * v).val) κ)) :
    ε' = ε := by
  have hz : rpow g m = 1 := by rw [rpow_eq, hm, ← F.n_eq]; exact F.prim.1
  rw [← rpow_eq, square_sum hz hv, h1, rpow_eq, square_quarter F hm hv] at h2
  have hne : 1 + Shell.Frame.quarterTurn g κ ≠ 0 := fun h0 => by
    have hi : Shell.Frame.quarterTurn g κ = -1 := Shell.neg_unique (a := (1 : Shell p)) h0 (Shell.add_neg 1)
    have hsq := F.quarter_turn_sq
    rw [hi, Shell.neg_mul_neg, Shell.one_mul] at hsq
    have h2' : (1 : Shell p) + 1 = 0 := (congrArg (fun x : Shell p => x + 1) hsq).trans (Shell.neg_add 1)
    exact F.two_ne_zero (by rw [Shell.Frame.two_eq_one_add_one]; exact h2')
  rw [Shell.mul_comm ε, Shell.mul_comm ε'] at h2
  exact (F.mul_left_cancel hne h2).symm

end squareframe

end FrameSign
end Cyclo
end FRC
