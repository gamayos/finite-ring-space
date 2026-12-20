import FrcCore.Theme.Count
import FrcCore.Transform

/-!
# FrcCore.Theme.Registered — the registered domains of a shell (20-rh, Mathematics round 1, proposed row G22)

Two frames `F_p(τ; 0, 1, g)` and `F_p(τ; 0, 1, g')` of one shell share the origin, the unit and the field operations, and
differ in the drive multiplier. Their quarter-turns `i = g^(−κ)` and `i' = g'^(−κ)` are equal or opposite. The frequency
`γ_k = −i(k + ½)` changes sign with the quarter-turn, while `iγ_k = k + ½` and the zero `½ + iγ_k = k + 1` are the same in
both frames. The time domain needs the drive: two distinct primitive roots give the vector supported on `g` different values at
the place `1`. If the zeros are `ρ_k = a + i·(−i(k + c))` with the conjugate mode at the negated frequency, the residue `a`
is the centre: `a = c = ½`. No axioms.
-/

namespace FRC.Horizon

open FRC.Shell FRC.Shell.Frame

variable {p : Nat} [Pos p] {κ : Nat} {g g' : Shell p}

section registered20261215

/-- 20:G22 — the quarter-turn is nonzero. -/
theorem quarter_turn_ne_zero (F : Frame p κ g) : quarterTurn g κ ≠ 0 := fun h => by
  have e := F.quarter_turn_sq
  rw [h, mul_zero] at e
  apply F.one_ne_zero
  rw [← neg_neg (1 : Shell p), ← e, neg_zero]

/-- 20:G22 (iii) — the quarter-turns of two frames of one shell are equal or opposite. -/
theorem quarter_turn_pm (F : Frame p κ g) (F' : Frame p κ g') :
    quarterTurn g' κ = quarterTurn g κ ∨ quarterTurn g' κ = -quarterTurn g κ := by
  have hj := F'.quarter_turn_sq
  have hi := F.quarter_turn_sq
  have h : (quarterTurn g' κ + -quarterTurn g κ) * (quarterTurn g' κ + quarterTurn g κ) = 0 := by
    rw [right_distrib, left_distrib, left_distrib, hj, ← neg_mul, ← neg_mul, hi, neg_neg,
      mul_comm (quarterTurn g' κ) (quarterTurn g κ), add_assoc, ← add_assoc (quarterTurn g κ * quarterTurn g' κ),
      add_neg, zero_add, neg_add]
  match F.mul_eq_zero h with
  | .inl e => exact .inl ((eq_neg_of_add_eq_zero e).trans (neg_neg _))
  | .inr e => exact .inr (eq_neg_of_add_eq_zero e)

/-- 20:G22 (iii) — the residue `g⁻¹ = g^(4κ − 1)` has the opposite quarter-turn. That it is a primitive root, the inverse of a
generator, is the standard fact that a cyclic group's generators are closed under inversion; it is not proved here. -/
theorem quarter_turn_inverse (F : Frame p κ g) : quarterTurn (g ^ (4 * κ - 1)) κ = -quarterTurn g κ := by
  have h4 : 0 < 4 * κ := Nat.mul_pos (Nat.succ_pos 3) F.cap_pos
  have hXy : (g ^ (4 * κ - 1)) ^ κ * g ^ κ = 1 := by
    rw [← mul_pow, ← pow_succ, FRC.Nat.sub_add_cancel h4, ← F.n_eq, F.pow_n, one_pow]
  have hyy : g ^ κ * g ^ κ = -1 := by
    have e := F.quarter_turn_sq
    unfold quarterTurn at e
    rw [neg_mul_neg] at e
    exact e
  have hX : (g ^ (4 * κ - 1)) ^ κ = -(g ^ κ) := by
    calc (g ^ (4 * κ - 1)) ^ κ = (g ^ (4 * κ - 1)) ^ κ * -(g ^ κ * g ^ κ) := by rw [hyy, neg_neg, mul_one]
      _ = -((g ^ (4 * κ - 1)) ^ κ * g ^ κ * g ^ κ) := by rw [← mul_neg, mul_assoc]
      _ = -(g ^ κ) := by rw [hXy, one_mul]
  unfold quarterTurn
  rw [hX]

/-- 20:G22 (iii) — the two roots of `−1` are distinct: opposite quarter-turns give the momentum meridian different values. -/
theorem quarter_turns_distinct (F : Frame p κ g) : -quarterTurn g κ ≠ quarterTurn g κ := fun h =>
  quarter_turn_ne_zero F (F.eq_zero_of_eq_neg h.symm)

/-- 20:G22 (iv) — with opposite quarter-turns the frequencies are opposite. -/
theorem frequency_flip (h : quarterTurn g' κ = -quarterTurn g κ) (k : Nat) :
    frequency g' κ k = -frequency g κ k := by
  unfold frequency
  rw [h, ← neg_mul]

/-- 20:G22 (iv) — with equal quarter-turns the frequencies are equal. -/
theorem frequency_same (h : quarterTurn g' κ = quarterTurn g κ) (k : Nat) :
    frequency g' κ k = frequency g κ k := by
  unfold frequency
  rw [h]

/-- 20:G22 (iv) — `iγ_k` and the zero `½ + iγ_k` are the same in every frame of the shell. -/
theorem zero_registered (F : Frame p κ g) (F' : Frame p κ g') (k : Nat) :
    quarterTurn g' κ * frequency g' κ k = quarterTurn g κ * frequency g κ k ∧
      (ofNat (2 * κ + 1) : Shell p) + quarterTurn g' κ * frequency g' κ k = ofNat (k + 1) := by
  have h1 := zero_count F k
  have h2 := zero_count F' k
  refine ⟨?_, h2⟩
  have e := h2.trans h1.symm
  rw [add_comm (ofNat (2 * κ + 1) : Shell p), add_comm (ofNat (2 * κ + 1) : Shell p)] at e
  exact add_right_cancel e

/-- 20:G22 (i) — the energy domain of a vector, its dual `v̂(k) = Σ_{x ≠ 0} v(x) x^k` written through the time domain of a frame,
is the same for every primitive root. -/
theorem energy_reading_registered (F : Frame p κ g) (F' : Frame p κ g') (v : Shell p → Shell p) (k : Nat) :
    sumRange (fun m => v (g ^ m) * (g ^ m) ^ k) (p - 1) = sumRange (fun m => v (g' ^ m) * (g' ^ m) ^ k) (p - 1) := by
  rw [← sum_units_eq_sum_pow F (fun x => v x * x ^ k), ← sum_units_eq_sum_pow F' (fun x => v x * x ^ k)]

/-- 20:G22 (ii) — the time domain needs the drive: the vector supported on `g` has the value `1` at the place `1` in the frame of `g`
and `0` there in the frame of a distinct primitive root `g'`. -/
theorem time_reading_differs (F : Frame p κ g) (h : g ≠ g') :
    (if g ^ 1 = g then (1 : Shell p) else 0) ≠ (if g' ^ 1 = g then (1 : Shell p) else 0) := by
  rw [pow_one, pow_one, ite_eq_left rfl, ite_eq_right (fun e => h e.symm)]
  exact F.one_ne_zero

/-- 20:G22 (iii) — the momentum meridian needs the quarter-turn: with opposite quarter-turns the vector supported on `i` has the value
`1` at the position `1` in the frame of `g` and `0` there in the frame of `g'`. -/
theorem momentum_reading_differs (F : Frame p κ g) (h : quarterTurn g' κ = -quarterTurn g κ) :
    (if quarterTurn g κ * 1 = quarterTurn g κ then (1 : Shell p) else 0) ≠
      (if quarterTurn g' κ * 1 = quarterTurn g κ then (1 : Shell p) else 0) := by
  rw [mul_one, mul_one, ite_eq_left rfl, h, ite_eq_right (quarter_turns_distinct F)]
  exact F.one_ne_zero

/-- 20:G22 (v) — the centre is forced: if the zero of the count `1` is `a + i·(−i(1 + c))` and the conjugate mode has the
negated frequency at every nonconstant count, then the residue `a` is the centre, `a = c = ½`. -/
theorem centre_forced (F : Frame p κ g) (h3 : 2 < p) (a c : Shell p)
    (hz : a + quarterTurn g κ * -(quarterTurn g κ * (ofNat 1 + c)) = ofNat (1 + 1))
    (hc : ∀ k, 0 < k → k < p - 1 →
      -(quarterTurn g κ * (ofNat (p - 1 - k) + c)) = -(-(quarterTurn g κ * (ofNat k + c)))) :
    a = ofNat (2 * κ + 1) ∧ c = ofNat (2 * κ + 1) := by
  have hc2 : (2 : Shell p) * c = 1 := by
    refine (half_forced h3 c).1 (fun k hk0 hk => ?_)
    have e := hc k hk0 hk
    rw [neg_neg (quarterTurn g κ * (ofNat k + c))] at e
    have e2 : quarterTurn g κ * (ofNat k + c) + quarterTurn g κ * (ofNat (p - 1 - k) + c) = 0 := by
      rw [← e]; exact neg_add (quarterTurn g κ * (ofNat (p - 1 - k) + c))
    rw [← left_distrib] at e2
    match F.mul_eq_zero e2 with
    | .inl e3 => exact absurd e3 (quarter_turn_ne_zero F)
    | .inr e3 => exact e3
  have hch : c = ofNat (2 * κ + 1) := (half_unique F c).1 hc2
  refine ⟨?_, hch⟩
  rw [← mul_neg, ← mul_assoc, F.quarter_turn_sq, neg_one_mul, neg_neg, count_succ 1,
    add_comm (ofNat 1 : Shell p) c, ← add_assoc, add_comm (ofNat 1 : Shell p) 1] at hz
  have hac : a + c = 1 := add_right_cancel hz
  rw [hch] at hac
  exact add_right_cancel (hac.trans (half_add_half F).symm)


/-! ## Where the unregistered domains agree (20:G22 (vii); patch r7) -/

/-- 20:G22 (vii) — the value at a position of the momentum meridian is the same for opposite quarter-turns only at the origin:
`i·n = (−i)·n` forces `n = 0`. -/
theorem momentum_place_fixed (F : Frame p κ g) {n : Shell p}
    (h : quarterTurn g κ * n = -quarterTurn g κ * n) : n = 0 := by
  rw [← neg_mul] at h
  match F.mul_eq_zero (F.eq_zero_of_eq_neg h) with
  | .inl e => exact absurd e (quarter_turn_ne_zero F)
  | .inr e => exact e

/-- 20:G22 (vii) — the value at the place `m` of the time domain is the same in the frames of `g` and of its inverse
`g^(4κ − 1)` only at `m = 0` and `m = 2κ`: equal residues `g^m = (g^(4κ−1))^m` with `m < 4κ` force one of the two. -/
theorem time_place_fixed (F : Frame p κ g) {m : Nat} (hm : m < 4 * κ)
    (h : g ^ m = (g ^ (4 * κ - 1)) ^ m) : m = 0 ∨ m = 2 * κ := by
  have hp1 : p - 1 = 4 * κ := by rw [F.cap]; exact FRC.Nat.add_sub_cancel (4 * κ) 1
  have h4 : 1 ≤ 4 * κ := Nat.le_trans F.cap_pos (Nat.le_mul_of_pos_left κ (by decide))
  have hfull : g ^ (4 * κ) = 1 := by rw [← hp1]; exact F.prim.1
  have hsum : (4 * κ - 1) * m + m = 4 * κ * m := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h4]
  have h2 : g ^ (m + m) = 1 :=
    calc g ^ (m + m) = g ^ m * g ^ m := pow_add g m m
      _ = (g ^ (4 * κ - 1)) ^ m * g ^ m := congrArg (· * g ^ m) h
      _ = g ^ ((4 * κ - 1) * m) * g ^ m := by rw [← pow_mul]
      _ = g ^ ((4 * κ - 1) * m + m) := (pow_add g _ m).symm
      _ = g ^ (4 * κ * m) := by rw [hsum]
      _ = (g ^ (4 * κ)) ^ m := pow_mul g _ m
      _ = 1 := by rw [hfull]; exact one_pow m
  have hmod : (m + m) % (4 * κ) = 0 := by rw [← hp1]; exact F.mod_eq_zero_of_pow_eq_one h2
  have hpos : 0 < 4 * κ := Nat.lt_of_lt_of_le (by decide) h4
  if hs : m + m < 4 * κ then
    rw [FRC.Nat.mod_eq_of_lt hs] at hmod
    exact .inl (Nat.eq_zero_of_add_eq_zero_left hmod)
  else
    have hle : 4 * κ ≤ m + m := Nat.le_of_not_lt hs
    have hsub : m + m - 4 * κ < 4 * κ := FRC.Nat.sub_lt_of_lt_add (Nat.add_lt_add hm hm) hle
    rw [FRC.Nat.mod_eq_sub_mod hpos hle, FRC.Nat.mod_eq_of_lt hsub] at hmod
    have he : m + m = 4 * κ := by
      have := FRC.Nat.sub_add_cancel hle
      rw [hmod, Nat.zero_add] at this
      exact this.symm
    refine .inr (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) ?_)
    rw [Nat.mul_two, he, Nat.mul_assoc, Nat.mul_comm κ 2, ← Nat.mul_assoc]

/-- 20:G17 (vi) — a power of a nonzero residue is nonzero. -/
theorem pow_ne_zero_of_ne_zero (F : Frame p κ g) {x : Shell p} (hx : x ≠ 0) : ∀ k : Nat, x ^ k ≠ 0
  | 0 => F.one_ne_zero
  | k + 1 => fun h => by
    rw [pow_succ] at h
    match F.mul_eq_zero h with
    | .inl e => exact pow_ne_zero_of_ne_zero F hx k e
    | .inr e => exact hx e

/-- 20:G17 (vi) — two modes have one value at a nonzero label `n` exactly when `n` to the difference of their counts is
`1`: `n^k = n^(k + d)` holds exactly when `n^d = 1`. So two modes have the same observed values exactly when they are
observed at the same labels and the difference of their counts is a multiple of the order of every such label. -/
theorem observed_values_agree (F : Frame p κ g) {n : Shell p} (hn : n ≠ 0) (k d : Nat) :
    n ^ k = n ^ (k + d) ↔ n ^ d = 1 := by
  rw [pow_add]
  constructor
  · intro h
    exact (F.mul_left_cancel (pow_ne_zero_of_ne_zero F hn k) (h.symm.trans (mul_one (n ^ k)).symm))
  · intro h
    rw [h, mul_one]

/-- 20:G22 (viii) — a point `(a, m)` of the orbital sphere, standing for the residue `a·g^m`, stands for the same residue in
the frames of `g` and of its inverse `g^(4κ − 1)` only on the prime meridian: `a = 0`, `m = 0` or `m = 2κ`. -/
theorem sphere_point_fixed (F : Frame p κ g) {a : Shell p} {m : Nat} (hm : m < 4 * κ)
    (h : a * g ^ m = a * (g ^ (4 * κ - 1)) ^ m) : a = 0 ∨ m = 0 ∨ m = 2 * κ :=
  if ha : a = 0 then .inl ha else
    match time_place_fixed F hm (F.mul_left_cancel ha h) with
    | .inl e => .inr (.inl e)
    | .inr e => .inr (.inr e)

/-! ## A mode and its conjugate on the window (20:G17 (vii); patch r9) -/

/-- 20:G17 (vii) — a mode and its conjugate have one value at a nonzero label `n` exactly when that value is `1` or `−1`:
the conjugate's value `n^(p − 1 − k)` is the inverse of `n^k`, and the two are equal exactly when `n^k · n^k = 1`. -/
theorem conjugate_values_agree (F : Frame p κ g) {n : Shell p} (hn : n ≠ 0) {k : Nat} (hk : k ≤ p - 1) :
    n ^ (p - 1 - k) = n ^ k ↔ n ^ k = 1 ∨ n ^ k = -1 := by
  have hprod : n ^ (p - 1 - k) * n ^ k = 1 := by
    rw [← pow_add, FRC.Nat.sub_add_cancel hk]; exact unit_pow_card F hn
  constructor
  · intro h
    rw [h] at hprod
    exact F.sq_eq_one hprod
  · intro h
    have hsq : n ^ k * n ^ k = 1 := by
      match h with
      | .inl e => rw [e, mul_one]
      | .inr e => rw [e, neg_mul_neg, mul_one]
    calc n ^ (p - 1 - k) = n ^ (p - 1 - k) * (n ^ k * n ^ k) := by rw [hsq, mul_one]
      _ = n ^ (p - 1 - k) * n ^ k * n ^ k := (mul_assoc _ _ _).symm
      _ = n ^ k := by rw [hprod, one_mul]

/-- 20:G17 (vii) — the cardinal modes of counts `κ` and `3κ` at a label `n`: `n^(3κ) = n^(2κ) · n^κ`. If `n^(2κ) = −1`, the
two values are opposite, and `n^κ` is a root of `−1`. -/
theorem cardinal_pair_values {n : Shell p} (h : n ^ (2 * κ) = -1) :
    n ^ (3 * κ) = -(n ^ κ) ∧ n ^ κ * n ^ κ = -1 := by
  constructor
  · rw [Nat.succ_mul 2 κ, pow_add, h, neg_one_mul]
  · rw [← pow_add, ← Nat.two_mul, h]

/-- 20:G17 (vii) — the two values of the cardinal pair are distinct when `n^(2κ) = −1`: a root of `−1` is not its own
negative. -/
theorem cardinal_pair_distinct (F : Frame p κ g) {n : Shell p} (hn : n ≠ 0) (h : n ^ (2 * κ) = -1) :
    n ^ (3 * κ) ≠ n ^ κ := fun e => by
  rw [(cardinal_pair_values h).1] at e
  exact pow_ne_zero_of_ne_zero F hn κ (F.eq_zero_of_eq_neg e.symm)

/-! ## How far the observed values leave a mode undetermined (20:G23) -/

/-- 20:G23 — the value of the conjugate mode is the inverse: `n^k · n^(p − 1 − k) = 1` for a nonzero label `n`. So a count
`k ≥ p − 1 − M` has the value `n^k`, the inverse of the small power `n^(p − 1 − k)`. -/
theorem pow_conjugate_mul (F : Frame p κ g) {n : Shell p} (hn : n ≠ 0) {k : Nat} (hk : k ≤ p - 1) :
    n ^ k * n ^ (p - 1 - k) = 1 := by
  rw [← pow_add, FRC.Nat.add_sub_of_le hk]; exact unit_pow_card F hn

/-- 20:G23 — the centre mode has the value `1` or `−1` at every nonzero label: `(n^(2κ))² = n^(4κ) = 1`. -/
theorem centre_value (F : Frame p κ g) {n : Shell p} (hn : n ≠ 0) : n ^ (2 * κ) = 1 ∨ n ^ (2 * κ) = -1 := by
  apply F.sq_eq_one
  rw [← pow_add, ← Nat.two_mul, ← Nat.mul_assoc]
  have h4 : 2 * 2 * κ = p - 1 := by rw [F.cap]; exact (FRC.Nat.add_sub_cancel (4 * κ) 1).symm
  rw [h4]; exact unit_pow_card F hn

/-- 20:G23 — the counts near the centre: `n^(2κ + t) = n^(2κ) · n^t` and `n^(2κ − t) · n^t = n^(2κ)` for `t ≤ 2κ`. With
`n^(2κ) = ±1` the values are `±n^t` and `±n^(−t)`. -/
theorem centre_band (n : Shell p) {t : Nat} (ht : t ≤ 2 * κ) :
    n ^ (2 * κ + t) = n ^ (2 * κ) * n ^ t ∧ n ^ (2 * κ - t) * n ^ t = n ^ (2 * κ) := by
  constructor
  · exact pow_add _ _ _
  · rw [← pow_add, FRC.Nat.sub_add_cancel ht]

/-- 20:G23 — the values repeat with the period of the labels: if `n^L = 1`, the modes of counts `k` and `k + L` have the
same value at `n`. -/
theorem pow_period (n : Shell p) {L : Nat} (hL : n ^ L = 1) (k : Nat) : n ^ (k + L) = n ^ k := by
  rw [pow_add, hL, mul_one]

/-! ## The horizon, the centre and the equator (20:G22 (vi), 20:G10 (iii); patch r5) -/

/-- `q·q < n·n` gives `q < n`. -/
theorem lt_of_mul_self_lt {q n : Nat} (h : q * q < n * n) : q < n :=
  match Nat.lt_or_ge q n with
  | .inl hl => hl
  | .inr hge => absurd h (Nat.not_lt_of_le (Nat.mul_le_mul hge hge))

/-- 20:G22 (vi) — the centre `2⁻¹ = 2κ + 1` lies beyond the horizon: a label `q` with `q·q < p = 4κ + 1` is below `2κ + 1`. -/
theorem centre_beyond_horizon {q κ p : Nat} (hp : p = 4 * κ + 1) (hq : q * q < p) : q < 2 * κ + 1 := by
  apply lt_of_mul_self_lt
  have h1 : 2 * κ ≤ (2 * κ + 1) * (2 * κ) := Nat.le_mul_of_pos_left (2 * κ) (Nat.succ_pos _)
  have h2 : p ≤ (2 * κ + 1) * (2 * κ + 1) := by
    calc p = 2 * κ + 2 * κ + 1 := by rw [hp]; show (2 + 2) * κ + 1 = _; rw [Nat.add_mul]
      _ ≤ (2 * κ + 1) * (2 * κ) + 2 * κ + 1 := Nat.add_le_add_right (Nat.add_le_add_right h1 _) _
      _ = (2 * κ + 1) * (2 * κ + 1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc ((2 * κ + 1) * (2 * κ)) (2 * κ) 1]
  exact Nat.lt_of_lt_of_le hq h2

/-- 20:G10 (iii) — the energy latitude's base `κ + 1` lies beyond the horizon for `κ ≥ 2`. -/
theorem energy_base_beyond_horizon {q κ p : Nat} (hp : p = 4 * κ + 1) (hq : q * q < p) (hk : 2 ≤ κ) : q < κ + 1 := by
  apply lt_of_mul_self_lt
  have h2 : p ≤ (κ + 1) * (κ + 1) := by
    calc p = 2 * κ + κ + κ + 1 := by rw [hp]; show (2 + 1 + 1) * κ + 1 = _; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      _ ≤ κ * κ + κ + κ + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right κ hk) κ) κ) 1
      _ = (κ + 1) * (κ + 1) := by
        rw [Nat.add_assoc (κ * κ + κ) κ 1, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
  exact Nat.lt_of_lt_of_le hq h2

/-- 20:G10 (iii) — the integer content of the equator: `p = 4κ + 1` is not divisible by `4`, and the positions `κ + 1`,
`2κ + 1 = 2⁻¹` and `3κ + 1 = 4⁻¹` satisfy `4(κ + 1) = p + 3`,
`2(2κ + 1) = p + 1`, `4(3κ + 1) = 3p + 1`, and `p % 4 = 1`, so `4` does not divide `p`. The angles of a drawing are
chart; these integer identities are the exact content. No generator. -/
theorem equator_offsets {κ p : Nat} (hp : p = 4 * κ + 1) :
    4 * (κ + 1) = p + 3 ∧ 2 * (2 * κ + 1) = p + 1 ∧ 4 * (3 * κ + 1) = 3 * p + 1 ∧ p % 4 = 1 := by
  subst hp
  refine ⟨?_, ?_, ?_, FRC.Nat.add_mul_mod_self_left 1 κ 4 (Nat.zero_lt_succ 3)⟩
  · rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
  · rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_one, Nat.add_assoc]
  · rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_one, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_one, Nat.add_assoc]

end registered20261215

end FRC.Horizon
