import FrcCore.Theme.Field
import FrcCore.Theme.Foundation

/-!
# FrcCore.Theme.Carrier — the Carrier on its chart, without a generator (the carrier theme, task LM22)

Master block B on the Carrier's chart `Ω = 4S + 1`, `Ω` prime (`FRC.Nat.isPrime`), and no drive assumed. Every
residue below is found by the prime shell's arithmetic (`Theme/Field.lean`): Fermat's little theorem, the root
bound, the quarter-turn criterion.

* **B5, the substrate residue.** `4 ∣ Ω − 1` and `3 ∣ Ω + 1` jointly hold iff `Ω ≡ 5 (mod 12)`; on a prime
  `Ω > 3` the same as structure: a quarter-turn `ħ² = −1` and no triality root `ω² + ω + 1 = 0` iff `Ω ≡ 5 (mod 12)`.
* **B7, the register in `S` alone.** `c² := 2S + 1 = 2⁻¹`; `G := 2S = −c²`, `2G = −1`, `G` the only solution;
  `ħ² = −1` solvable; `c` exists iff `S` is even; `k_B c = −ħ` forces `k_B² = −2`; each defining square fixes its
  root up to sign; `h := −ħ` the distinct partner of `ħ`.
* **B8, the window ladder.** A nested Subject `p² < Ω` has its horizon below the Carrier's quarter-root and its
  shell below the coherence horizon; the saturating Subject `p² < Ω ≤ (p + 1)²` locks both; one square root per
  embedding; the laboratory nesting `37 → 1373 → 2 408 561`.
* **B10, one gauge bit.** `−1` a square; the square class blind to the pair `x ↔ −x`; integer parity flipped by it;
  the faces `x²` pair-invariant and `{ħ, −ħ}` two distinct roots of `−1`.
* **B14, the octant sector.** An element of order eight exists iff `S` is even.
* **B15, the two-power tower.** The marks of level `j`, the roots of `x^(2^j) = −1`: existence, order, bound, squaring.
* **B16, the register's product.** `ħ c k_B = 1`, `(ħc)² = G`, `G k_B² = 1`.
* **B20, the scale tour.** Squaring fixes the unit alone, returns to the unit at the count `Ω − 1` alone, and is exact on the
  counts of an Object and of a nested Subject (`tour_fixed_point`, `tour_closure`, `tour_chain`, `tour_labs`).
* **B17, the octant assignment.** `ħ = ζ²`, `c = (ζ + ζ⁷)/2`, `k_B = −(ζ + ζ³)` for `ζ⁴ = −1`, and back by `ζ = c(1 + ħ)`.
* **B18, the Planck monomials.** Their squares are `k_B`, `2k_B`, `k_B/4`; `c⁴ = G²`; the fourth powers are powers of `G`.
* **B19, the character of `c`.** `ħ`, `G`, `S` squares; `c` a square iff `k_B` iff `ħc` iff `2` is a fourth power.

Since task LM24 the chart's generic lemmas (`chart_gt_two`, the octant sector, the Tsirelson square, the half-square
behind `c_exists_iff`, the parity flip) are `Shell.Prime`'s in `Theme/Field.lean`; the old names here are aliases.
No axioms.
-/

namespace FRC
namespace Carrier

open Shell Shell.Prime

/-! ## B5: the substrate residue -/

theorem mod_of_eq {n d k t : Nat} (hd : 0 < d) (h : n = d * k + t) : n % d = t % d := by
  rw [h]; exact FRC.Nat.add_mul_mod_self_left t k d hd

/-- The residues mod `12` of `Ω − 1 ≡ 0 (mod 4)` and `Ω + 1 ≡ 0 (mod 3)`, written for `Ω = n + 1`. -/
theorem mod12_table : ∀ r, r < 12 → ((r % 4 = 0 ∧ (r + 2) % 3 = 0) ↔ (r + 1) % 12 = 5)
  | 0, _ => by decide | 1, _ => by decide | 2, _ => by decide | 3, _ => by decide
  | 4, _ => by decide | 5, _ => by decide | 6, _ => by decide | 7, _ => by decide
  | 8, _ => by decide | 9, _ => by decide | 10, _ => by decide | 11, _ => by decide
  | k + 12, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 12 k))

/-- B5, the congruence: `4 ∣ Ω − 1` and `3 ∣ Ω + 1` jointly hold iff `Ω ≡ 5 (mod 12)`. -/
theorem substrate_arith (Ω : Nat) : (4 ∣ Ω - 1 ∧ 3 ∣ Ω + 1) ↔ Ω % 12 = 5 := by
  match Ω with
  | 0 => exact ⟨fun h => absurd ((FRC.Nat.dvd_iff_mod (by decide)).1 h.2) (by decide), fun h => absurd h (by decide)⟩
  | n + 1 =>
    rw [FRC.Nat.add_sub_cancel]
    obtain ⟨q, hq⟩ := FRC.Nat.mod_spec 12 (by decide) n
    have hr := Nat.mod_lt n (by decide : 0 < 12)
    generalize n % 12 = r at hq hr
    subst hq
    have e4 : (12 * q + r) % 4 = r % 4 := mod_of_eq (k := 3 * q) (by decide) (by rw [← FRC.Nat.mul_assoc])
    have e3 : (12 * q + r + 1 + 1) % 3 = (r + 2) % 3 :=
      mod_of_eq (k := 4 * q) (by decide) (by rw [← FRC.Nat.mul_assoc, Nat.add_assoc, Nat.add_assoc])
    have e12 : (12 * q + r + 1) % 12 = (r + 1) % 12 := mod_of_eq (k := q) (by decide) (by rw [Nat.add_assoc])
    have key := mod12_table r hr
    constructor
    · intro ⟨h4, h3⟩
      exact e12.trans (key.1 ⟨e4.symm.trans ((FRC.Nat.dvd_iff_mod (by decide)).1 h4),
        e3.symm.trans ((FRC.Nat.dvd_iff_mod (by decide)).1 h3)⟩)
    · intro h
      have k := key.2 (e12.symm.trans h)
      exact ⟨(FRC.Nat.dvd_iff_mod (by decide)).2 (e4.trans k.1), (FRC.Nat.dvd_iff_mod (by decide)).2 (e3.trans k.2)⟩

theorem mod12_table' : ∀ r, r < 12 → ((r % 4 = 1 ∧ r % 3 = 2) ↔ r = 5)
  | 0, _ => by decide | 1, _ => by decide | 2, _ => by decide | 3, _ => by decide
  | 4, _ => by decide | 5, _ => by decide | 6, _ => by decide | 7, _ => by decide
  | 8, _ => by decide | 9, _ => by decide | 10, _ => by decide | 11, _ => by decide
  | k + 12, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 12 k))

/-- `Ω ≡ 1 (mod 4)` and `Ω ≡ 2 (mod 3)` iff `Ω ≡ 5 (mod 12)`. -/
theorem mod12_iff (n : Nat) : (n % 4 = 1 ∧ n % 3 = 2) ↔ n % 12 = 5 := by
  obtain ⟨q, hq⟩ := FRC.Nat.mod_spec 12 (by decide) n
  have hr := Nat.mod_lt n (by decide : 0 < 12)
  have e4 : n % 4 = n % 12 % 4 := mod_of_eq (k := 3 * q) (by decide) (by rw [← FRC.Nat.mul_assoc]; exact hq)
  have e3 : n % 3 = n % 12 % 3 := mod_of_eq (k := 4 * q) (by decide) (by rw [← FRC.Nat.mul_assoc]; exact hq)
  have key := mod12_table' (n % 12) hr
  exact ⟨fun ⟨h4, h3⟩ => key.1 ⟨e4.symm.trans h4, e3.symm.trans h3⟩,
    fun h => have k := key.2 h; ⟨e4.trans k.1, e3.trans k.2⟩⟩

variable {Ω : Nat} [Pos Ω]

/-- `(x² + x + 1)(x − 1) = x³ − 1`. -/
theorem cube_identity (x : Shell Ω) : (x * x + x + 1) * (x + -1) = x ^ 3 + -1 := by
  have h := geom_sum_mul x 3
  rw [show sumRange (fun l => x ^ l) 3 = x * x + x + 1 by
    show 0 + x ^ 0 + x ^ 1 + x ^ 2 = x * x + x + 1
    rw [zero_add, pow_zero, pow_one, pow_two, add_comm 1 x, add_comm (x + 1) (x * x), ← add_assoc]] at h
  exact h

theorem three_ne_zero (h3 : 3 < Ω) : (1 : Shell Ω) + 1 + 1 ≠ 0 := fun h => by
  have v := val_injective h
  change ((1 % Ω + 1 % Ω) % Ω + 1 % Ω) % Ω = 0 at v
  rw [FRC.Nat.mod_eq_of_lt (Nat.lt_trans (by decide : 1 < 3) h3)] at v
  change (2 % Ω + 1) % Ω = 0 at v
  rw [FRC.Nat.mod_eq_of_lt (Nat.lt_trans (by decide : 2 < 3) h3)] at v
  change 3 % Ω = 0 at v
  rw [FRC.Nat.mod_eq_of_lt h3] at v
  exact absurd v (by decide)

/-- B4's criterion, the triality root: on a prime `Ω > 3`, `ω² + ω + 1 = 0` is solvable iff `Ω ≡ 1 (mod 3)`.
Forward, `ω³ = 1` with `ω ≠ 1`, so `ω^{(Ω−1) mod 3} = 1` leaves only `3 ∣ Ω − 1`; backward, `ω = a^{(Ω−1)/3}` for a
residue `a` that `X^{(Ω−1)/3} − 1` misses. -/
theorem triality_iff (hp : FRC.Nat.isPrime Ω) (h3 : 3 < Ω) :
    (∃ ω : Shell Ω, ω * ω + ω + 1 = 0) ↔ Ω % 3 = 1 := by
  have h1Ω : 1 ≤ Ω := Nat.le_of_lt (Nat.lt_trans (by decide : 1 < 3) h3)
  constructor
  · intro ⟨ω, hω⟩
    have hc : ω ^ 3 = 1 := by
      have e := cube_identity ω
      rw [hω, zero_mul] at e
      exact eq_of_sub_eq_zero e.symm
    have h0 : ω ≠ 0 := fun e => by
      rw [e, mul_zero, zero_add, zero_add] at hω; exact one_ne_zero hp hω
    have h1 : ω ≠ 1 := fun e => by rw [e, mul_one] at hω; exact three_ne_zero h3 hω
    have hcase : (Ω - 1) % 3 = 0 := by
      have hr := pow_mod_eq_one hp h0 (by decide : 0 < 3) hc
      have hlt := Nat.mod_lt (Ω - 1) (by decide : 0 < 3)
      generalize (Ω - 1) % 3 = r at hr hlt
      match r, hr, hlt with
      | 0, _, _ => rfl
      | 1, hr, _ => rw [pow_one] at hr; exact absurd hr h1
      | 2, hr, _ =>
        rw [show (3 : Nat) = 2 + 1 from rfl, pow_succ, hr, one_mul] at hc; exact absurd hc h1
      | k + 3, _, hlt => exact absurd hlt (Nat.not_lt_of_le (Nat.le_add_left 3 k))
    obtain ⟨q, hq⟩ := FRC.Nat.mod_spec 3 (by decide) (Ω - 1)
    rw [hcase, Nat.add_zero] at hq
    exact FRC.Nat.mod_unique (by decide) (by rw [← hq, FRC.Nat.sub_add_cancel h1Ω])
  · intro h
    obtain ⟨m, hm⟩ := FRC.Nat.mod_spec 3 (by decide) Ω
    rw [h] at hm
    have hm0 : 0 < m := by
      match m, hm with
      | 0, hm => rw [hm] at h3; exact absurd h3 (by decide)
      | k + 1, _ => exact Nat.zero_lt_succ k
    have hΩ1 : Ω - 1 = 3 * m := by rw [hm, FRC.Nat.add_sub_cancel]
    have hlt : m < Ω - 1 := by
      rw [hΩ1]
      have := FRC.Nat.mul_lt_mul_of_lt_of_pos (by decide : 1 < 3) hm0
      rw [Nat.one_mul] at this; exact this
    obtain ⟨a, ha, ham⟩ := exists_pow_ne_one hp hm0 hlt
    have hc : (a ^ m) ^ 3 = 1 := by rw [← pow_mul, Nat.mul_comm m 3, ← hΩ1, fermat hp ha]
    have e := cube_identity (a ^ m)
    rw [hc, add_neg] at e
    refine ⟨a ^ m, ?_⟩
    match mul_eq_zero hp e with
    | .inl e1 => exact e1
    | .inr e2 => exact absurd (eq_of_sub_eq_zero e2) ham

/-- B5 as structure: on a prime `Ω > 3`, the quarter-turn (`ħ² = −1` solvable, B3) and the triality centre (no root
of `ω² + ω + 1`, B4) jointly hold iff `Ω ≡ 5 (mod 12)`. -/
theorem substrate_shell (hp : FRC.Nat.isPrime Ω) (h3 : 3 < Ω) :
    ((∃ ħ : Shell Ω, ħ * ħ = -1) ∧ ¬ ∃ ω : Shell Ω, ω * ω + ω + 1 = 0) ↔ Ω % 12 = 5 := by
  have h2 : 2 < Ω := Nat.lt_trans (by decide) h3
  have hq := quarter_turn_iff hp h2
  have ht := triality_iff hp h3
  have h30 : Ω % 3 ≠ 0 := hp.2 3 h3 (by decide)
  have hlt := Nat.mod_lt Ω (by decide : 0 < 3)
  constructor
  · intro ⟨hħ, hω⟩
    refine (mod12_iff Ω).1 ⟨hq.1 hħ, ?_⟩
    have h31 : Ω % 3 ≠ 1 := fun e => hω (ht.2 e)
    generalize Ω % 3 = r at h30 h31 hlt
    match r, h30, h31, hlt with
    | 0, h, _, _ => exact absurd rfl h
    | 1, _, h, _ => exact absurd rfl h
    | 2, _, _, _ => rfl
    | k + 3, _, _, hlt => exact absurd hlt (Nat.not_lt_of_le (Nat.le_add_left 3 k))
  · intro h
    have k := (mod12_iff Ω).2 h
    exact ⟨hq.2 k.1, fun hω => absurd ((ht.1 hω).symm.trans k.2) (by decide)⟩

/-- **B5 (p00015), the substrate residue.** The congruences: `4 ∣ Ω − 1` and `3 ∣ Ω + 1` jointly hold iff
`Ω ≡ 5 (mod 12)`. The structure: on every prime `Ω > 3`, a quarter-turn exists and the triality polynomial has no
root iff `Ω ≡ 5 (mod 12)`. -/
theorem substrate_residue :
    (∀ Ω : Nat, (4 ∣ Ω - 1 ∧ 3 ∣ Ω + 1) ↔ Ω % 12 = 5) ∧
    ∀ {Ω : Nat} [Pos Ω], FRC.Nat.isPrime Ω → 3 < Ω →
      (((∃ ħ : Shell Ω, ħ * ħ = -1) ∧ ¬ ∃ ω : Shell Ω, ω * ω + ω + 1 = 0) ↔ Ω % 12 = 5) :=
  ⟨substrate_arith, fun hp h3 => substrate_shell hp h3⟩

/-! ## B7: the register in `S` alone -/

/-- `G := 2S`, the Carrier's half-period, as a residue of the chart `Ω = 4S + 1`. -/
def grav (Ω : Nat) [Pos Ω] (S : Nat) : Shell Ω := ofNat (2 * S)

/-- `c² := 2S + 1`, the residue the register names `c²` (B7: `c² = 2⁻¹`). -/
def csq (Ω : Nat) [Pos Ω] (S : Nat) : Shell Ω := ofNat (2 * S + 1)

/-- `c² := 2S + 1` is `2⁻¹` on the chart. -/
theorem two_mul_half {S : Nat} (hS : Ω = 4 * S + 1) : (2 : Shell Ω) * csq Ω S = 1 := ext (by
  show (2 % Ω * ((2 * S + 1) % Ω)) % Ω = 1 % Ω
  rw [← FRC.Nat.mul_mod _ _ _ Pos.pos,
    show 2 * (2 * S + 1) = Ω * 1 + 1 by rw [hS, Nat.mul_one, Nat.left_distrib, ← FRC.Nat.mul_assoc],
    FRC.Nat.add_mul_mod_self_left 1 1 Ω Pos.pos])

/-- `G := 2S` is `−c²`. -/
theorem grav_eq {S : Nat} (hS : Ω = 4 * S + 1) : grav Ω S = -csq Ω S := by
  have e : csq Ω S + grav Ω S = 0 := ext (by
    show ((2 * S + 1) % Ω + (2 * S) % Ω) % Ω = 0
    rw [← FRC.Nat.add_mod _ _ _ Pos.pos,
      show 2 * S + 1 + 2 * S = Ω by rw [hS, Nat.add_right_comm, ← Nat.two_mul, ← FRC.Nat.mul_assoc],
      FRC.Nat.mod_self Ω Pos.pos])
  exact (neg_eq_of_add_eq_zero e).symm

theorem two_ne_zero {S : Nat} (hS : Ω = 4 * S + 1) (hp : FRC.Nat.isPrime Ω) : (2 : Shell Ω) ≠ 0 := fun e => by
  have h := two_mul_half hS
  rw [e, zero_mul] at h; exact one_ne_zero hp h.symm

/-- `k_B c = −ħ` (`k_B := −ħ/c`, B13) with `c² = 2⁻¹` and `ħ² = −1` forces `k_B² = −2`. -/
theorem kB_sq {S : Nat} (hS : Ω = 4 * S + 1) {c ħ k : Shell Ω} (hc : c * c = csq Ω S)
    (hħ : ħ * ħ = -1) (hk : k * c = -ħ) : k * k = -2 :=
  calc k * k = k * k * 1 := (mul_one _).symm
    _ = k * k * ((2 : Shell Ω) * csq Ω S) := by rw [two_mul_half hS]
    _ = 2 * (k * k * (c * c)) := by rw [hc, mul_left_comm]
    _ = 2 * (ħ * ħ) := by rw [mul_mul_mul_comm, hk, neg_mul_neg]
    _ = -2 := by rw [hħ, ← mul_neg, mul_one]

/-- The root-pair partner: `h := −ħ` is a second, distinct root of `−1`. -/
theorem partner (hp : FRC.Nat.isPrime Ω) (h2 : 2 < Ω) {ħ : Shell Ω} (hh : ħ * ħ = -1) :
    (-ħ) * (-ħ) = -1 ∧ -ħ ≠ ħ := by
  refine ⟨by rw [neg_mul_neg]; exact hh, fun e => ?_⟩
  have h0 := ne_zero_of_mul_self (neg_one_ne_zero hp) hh
  have hs : (1 + 1) * ħ = 0 := by
    rw [right_distrib, one_mul]
    calc ħ + ħ = -ħ + ħ := by rw [e]
      _ = 0 := neg_add ħ
  match mul_eq_zero hp hs with
  | .inl e1 => exact neg_one_ne_one h2 (neg_eq_of_add_eq_zero e1)
  | .inr e2 => exact h0 e2

/-- `c` exists iff `S` is even (`Shell.Prime.half_square_iff`, task LM24): a root `c` of `c² = 2⁻¹` gives `ζ = c (1 + i)`
with `ζ² = i`, an element of order eight; conversely the octant's `ζ` gives `(ζ + ζ⁷)² = 2` and `c = (ζ + ζ⁷)/2`. -/
theorem c_exists_iff (hp : FRC.Nat.isPrime Ω) {S : Nat} (hS : Ω = 4 * S + 1) :
    (∃ c : Shell Ω, c * c = csq Ω S) ↔ S % 2 = 0 :=
  half_square_iff hp hS

/-- 00:B7 (p00165), 7:A33 — **the register in `S` alone**, on the chart `Ω = 4S + 1`, `Ω` prime, without a generator:
`c² := 2S + 1` (`csq`) is `2⁻¹`; `G := 2S` (`grav`) is `−c²`, `2G = −1`, and `G` is the only solution (exact);
`ħ² = −1` has a solution; `c` exists iff `S` is even; `k_B c = −ħ` forces `k_B² = −2`; a square fixes its root up to
sign; `h := −ħ` is a second, distinct root of `−1`. -/
theorem register {Ω : Nat} [Pos Ω] (S : Nat) (hp : FRC.Nat.isPrime Ω) (hS : Ω = 4 * S + 1) :
    (2 : Shell Ω) * csq Ω S = 1 ∧
    grav Ω S = -csq Ω S ∧
    (2 : Shell Ω) * grav Ω S = -1 ∧ (∀ x : Shell Ω, 2 * x = -1 → x = grav Ω S) ∧
    (∃ ħ : Shell Ω, ħ * ħ = -1) ∧
    ((∃ c : Shell Ω, c * c = csq Ω S) ↔ S % 2 = 0) ∧
    (∀ c ħ k : Shell Ω, c * c = csq Ω S → ħ * ħ = -1 → k * c = -ħ → k * k = -2) ∧
    (∀ x y : Shell Ω, x * x = y * y → x = y ∨ x = -y) ∧
    (∀ ħ : Shell Ω, ħ * ħ = -1 → (-ħ) * (-ħ) = -1 ∧ -ħ ≠ ħ) := by
  have hG2 : (2 : Shell Ω) * grav Ω S = -1 := by rw [grav_eq hS, ← mul_neg, two_mul_half hS]
  exact ⟨two_mul_half hS, grav_eq hS, hG2,
    fun x hx => mul_left_cancel hp (two_ne_zero hS hp) (hx.trans hG2.symm),
    exists_quarter_turn hp hS, c_exists_iff hp hS,
    fun _ _ _ hc hħ hk => kB_sq hS hc hħ hk,
    fun _ _ h => sq_eq_sq hp h,
    fun _ hh => partner hp (chart_gt_two hp hS) hh⟩

/-! ## B8: the window ladder -/

theorem lt_of_mul_self_lt {a b : Nat} (h : a * a < b * b) : a < b :=
  match Nat.lt_or_ge a b with
  | .inl hl => hl
  | .inr hge => absurd h (Nat.not_lt_of_le (Nat.mul_le_mul hge hge))

/-- A nested Subject `p² < Ω`: its horizon `√p` lies below the Carrier's quarter-root (`x² ≤ p ⇒ x⁴ < Ω`) and its
shell below the coherence horizon (`x ≤ p ⇒ x² < Ω`). -/
theorem nested_windows {p Ω : Nat} (h : p * p < Ω) :
    (∀ x, x * x ≤ p → x * x * (x * x) < Ω) ∧ (∀ x, x ≤ p → x * x < Ω) :=
  ⟨fun _ hx => Nat.lt_of_le_of_lt (Nat.mul_le_mul hx hx) h,
   fun _ hx => Nat.lt_of_le_of_lt (Nat.mul_le_mul hx hx) h⟩

/-- The saturating Subject `p² < Ω ≤ (p + 1)²` locks the ladder: its horizon is the Carrier's quarter-root window
and its shell the coherence window, exactly. -/
theorem saturated_windows {p Ω : Nat} (h : p * p < Ω) (hs : Ω ≤ (p + 1) * (p + 1)) :
    (∀ x, x * x ≤ p ↔ x * x * (x * x) < Ω) ∧ (∀ x, x ≤ p ↔ x * x < Ω) :=
  ⟨fun x => ⟨(nested_windows h).1 x, fun hx => Nat.le_of_lt_succ (lt_of_mul_self_lt (Nat.lt_of_lt_of_le hx hs))⟩,
   fun x => ⟨(nested_windows h).2 x, fun hx => Nat.le_of_lt_succ (lt_of_mul_self_lt (Nat.lt_of_lt_of_le hx hs))⟩⟩

/-- One square-root horizon per embedding: `q² < p` and `p² < Ω` give `q⁴ < Ω`. -/
theorem nesting {q p Ω : Nat} (hq : q * q < p) (hp : p * p < Ω) : q * q * (q * q) < Ω :=
  (nested_windows hp).1 q (Nat.le_of_lt hq)

/-- The laboratory ladder: `37 → 1373 → 2 408 561`, each prime, `37² < 1373`, `1373² < 2 408 561`. -/
theorem lab_ladder :
    FRC.Nat.isPrime 37 ∧ FRC.Nat.isPrime 1373 ∧ FRC.Nat.isPrime 2408561 ∧ 37 * 37 < 1373 ∧
    1373 * 1373 < 2408561 :=
  ⟨by decide, FRC.Nat.isPrime_of_bounded 1373 37 (by decide) (by decide) (by decide +kernel),
    FRC.Nat.isPrime_of_bounded 2408561 1552 (by decide) (by decide) (by decide +kernel), by decide, by decide⟩

/-- **B8 (p00166), the window ladder.** A nested Subject `p² < Ω` has its horizon below the Carrier's quarter-root
and its shell below the coherence horizon; the saturating Subject `p² < Ω ≤ (p + 1)²` locks both windows; one
square-root horizon per embedding; laboratory-verified on `Ω = 2 408 561` with the nesting `37 → 1373`. -/
theorem window_ladder :
    (∀ p Ω : Nat, p * p < Ω → (∀ x, x * x ≤ p → x * x * (x * x) < Ω) ∧ (∀ x, x ≤ p → x * x < Ω)) ∧
    (∀ p Ω : Nat, p * p < Ω → Ω ≤ (p + 1) * (p + 1) →
      (∀ x, x * x ≤ p ↔ x * x * (x * x) < Ω) ∧ (∀ x, x ≤ p ↔ x * x < Ω)) ∧
    (∀ q p Ω : Nat, q * q < p → p * p < Ω → q * q * (q * q) < Ω) ∧
    (FRC.Nat.isPrime 37 ∧ FRC.Nat.isPrime 1373 ∧ FRC.Nat.isPrime 2408561 ∧ 37 * 37 < 1373 ∧
      1373 * 1373 < 2408561) :=
  ⟨fun _ _ h => nested_windows h, fun _ _ h hs => saturated_windows h hs, fun _ _ _ hq hp => nesting hq hp,
    lab_ladder⟩

/-! ## B10: one gauge bit closes the sign sector -/

/-- The square class is pair-blind: `x` is a square iff `−x` is (`(ħy)² = −y²`). -/
theorem square_pair_blind (hp : FRC.Nat.isPrime Ω) {S : Nat} (hS : Ω = 4 * S + 1) (x : Shell Ω) :
    (∃ y : Shell Ω, y * y = x) ↔ (∃ y : Shell Ω, y * y = -x) := by
  obtain ⟨h, hh⟩ := exists_quarter_turn hp hS
  exact ⟨fun ⟨y, hy⟩ => ⟨h * y, by rw [mul_mul_mul_comm, hh, hy, neg_one_mul]⟩,
    fun ⟨y, hy⟩ => ⟨h * y, by rw [mul_mul_mul_comm, hh, hy, neg_one_mul, neg_neg]⟩⟩

/-- **B10 (p00168), one gauge bit closes the sign sector**, on the chart `Ω = 4S + 1`, `Ω` prime: `−1` is a
square; the square class is blind to the pair `x ↔ −x`; integer parity is flipped by it, so it is frame data; the
registered faces are pair-invariant, `(−x)² = x²`, and `{ħ, −ħ}` are two distinct roots of `−1`. -/
theorem sign_sector {Ω : Nat} [Pos Ω] (S : Nat) (hp : FRC.Nat.isPrime Ω) (hS : Ω = 4 * S + 1) :
    (∃ ħ : Shell Ω, ħ * ħ = -1) ∧
    (∀ x : Shell Ω, (∃ y : Shell Ω, y * y = x) ↔ (∃ y : Shell Ω, y * y = -x)) ∧
    (∀ x : Shell Ω, x ≠ 0 → (x.val % 2 = 0 ↔ ¬ (-x).val % 2 = 0)) ∧
    (∀ x : Shell Ω, (-x) * (-x) = x * x) ∧
    (∀ ħ : Shell Ω, ħ * ħ = -1 → (-ħ) * (-ħ) = -1 ∧ -ħ ≠ ħ) :=
  ⟨exists_quarter_turn hp hS, square_pair_blind hp hS, fun _ hx => parity_flips hS hx, fun x => neg_mul_neg x x,
    fun _ hh => partner hp (chart_gt_two hp hS) hh⟩

/-- **B14 (p00170)**, as a key: on the chart, `C₈ ⊂ C_{4S}` exists exactly when `S` is even. -/
theorem octant {Ω : Nat} [Pos Ω] (S : Nat) (hp : FRC.Nat.isPrime Ω) (hS : Ω = 4 * S + 1) :
    (∃ ζ : Shell Ω, ζ ^ 8 = 1 ∧ ζ ^ 4 ≠ 1) ↔ S % 2 = 0 :=
  octant_sector hp hS

/-! ## B15: the two-power tower -/

/-- The count of a power is the power of the count. -/
theorem count_pow (a : Nat) : ∀ m, (ofNat (a ^ m) : Shell Ω) = ofNat a ^ m
  | 0 => rfl
  | m + 1 => by rw [Nat.pow_succ, ← ofNat_mul, count_pow a m, pow_succ]

/-- `(−1)^m = 1` only for an even `m`, on a shell of more than two residues. -/
theorem even_of_neg_one_pow (h2 : 2 < Ω) {m : Nat} (e : (-1 : Shell Ω) ^ m = 1) : m % 2 = 0 :=
  match Nat.decEq (m % 2) 0 with
  | .isTrue h => h
  | .isFalse h => by rw [neg_one_pow, ite_eq_right h] at e; exact absurd e (neg_one_ne_one h2)

/-- Squaring takes a mark of level `j + 1`, a root of `x^(2^(j+1)) = −1`, to a mark of level `j`. -/
theorem sq_mark {j : Nat} {x : Shell Ω} (h : x ^ 2 ^ (j + 1) = -1) : (x * x) ^ 2 ^ j = -1 := by
  rw [FRC.Nat.pow_succ', Nat.mul_comm, Nat.two_mul, pow_add, ← mul_pow] at h; exact h

/-- The order of a mark of level `j` is `2^(j+1)`: an exponent that returns `1` is a multiple of it. -/
theorem mark_order (h2 : 2 < Ω) : ∀ (j : Nat) (x : Shell Ω), x ^ 2 ^ j = -1 → ∀ m : Nat, x ^ m = 1 → 2 ^ (j + 1) ∣ m
  | 0, x, h, m, hm => by
    rw [show x = -1 by rw [← pow_one x]; exact h] at hm
    exact (FRC.Nat.dvd_iff_mod (by decide : 0 < 2)).2 (even_of_neg_one_pow h2 hm)
  | j + 1, x, h, m, hm => by
    obtain ⟨c, hc⟩ := mark_order h2 j (x * x) (sq_mark h) m (by rw [mul_pow, hm, one_mul])
    have hc2 : (-1 : Shell Ω) ^ c = 1 := by rw [← h, ← pow_mul, ← hc]; exact hm
    obtain ⟨d, hd⟩ := (FRC.Nat.dvd_iff_mod (by decide : 0 < 2)).2 (even_of_neg_one_pow h2 hc2)
    exact ⟨d, by rw [hc, hd, ← FRC.Nat.mul_assoc, ← FRC.Nat.pow_succ']⟩

/-- **B15 (p00204), the two-power tower**, on the chart `Ω = 4S + 1`, `Ω` prime, without a generator; a shell is the
chart with `κ` for `S`. The count `Ω − 1` is `−1` and its square is `1`. A mark of level `j` is a root of `x^(2^j) = −1`:
one exists iff `2^(j+1) ∣ 4S` (Fermat forward, `a^k` with `a^(2S) = −1` backward); its order is `2^(j+1)`; no count `y`
with `y^(2^j) < Ω − 1` is one, since that power does not wrap; squaring takes level `j + 1` to level `j`. -/
theorem two_power_tower {Ω : Nat} [Pos Ω] (S : Nat) (hp : FRC.Nat.isPrime Ω) (hS : Ω = 4 * S + 1) :
    (ofNat (Ω - 1) : Shell Ω) = -1 ∧ (ofNat (Ω - 1) : Shell Ω) * ofNat (Ω - 1) = 1 ∧
    (∀ j : Nat, (∃ x : Shell Ω, x ^ 2 ^ j = -1) ↔ 2 ^ (j + 1) ∣ 4 * S) ∧
    (∀ (j : Nat) (x : Shell Ω), x ^ 2 ^ j = -1 → x ^ 2 ^ (j + 1) = 1 ∧ ∀ m : Nat, x ^ m = 1 → 2 ^ (j + 1) ∣ m) ∧
    (∀ j y : Nat, y ^ 2 ^ j < Ω - 1 → (ofNat y : Shell Ω) ^ 2 ^ j ≠ -1) ∧
    (∀ (j : Nat) (x : Shell Ω), x ^ 2 ^ (j + 1) = -1 → (x * x) ^ 2 ^ j = -1) := by
  have h2 := chart_gt_two hp hS
  have h1 : 1 < Ω := Nat.lt_trans (by decide) h2
  have hlt : Ω - 1 < Ω := Nat.sub_lt (Nat.lt_trans (by decide) h1) (by decide)
  have hc : (ofNat (Ω - 1) : Shell Ω) = -1 :=
    ext (by show (Ω - 1) % Ω = (Ω - 1 % Ω) % Ω; rw [FRC.Nat.mod_eq_of_lt h1])
  refine ⟨hc, by rw [hc, neg_mul_neg, one_mul], fun j => ⟨fun ⟨x, hx⟩ => ?_, fun ⟨k, hk⟩ => ?_⟩,
    fun j x h => ⟨by rw [FRC.Nat.pow_succ', pow_mul, h, pow_two, neg_mul_neg, one_mul], mark_order h2 j x h⟩,
    fun j y h e => ?_, fun _ _ h => sq_mark h⟩
  · have h0 : x ≠ 0 := fun e => neg_one_ne_zero hp (by
      rw [← hx, e, ← FRC.Nat.sub_add_cancel (FRC.Nat.pos_pow_of_pos j (by decide : 0 < 2)), pow_succ, mul_zero])
    have h := mark_order h2 j x hx (Ω - 1) (fermat hp h0)
    rw [hS, FRC.Nat.add_sub_cancel] at h; exact h
  · obtain ⟨a, ha⟩ := exists_pow_half hp (n := 2 * S) (by rw [hS, ← FRC.Nat.mul_assoc])
    have e : 2 * S = 2 ^ j * k := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by
      rw [← FRC.Nat.mul_assoc, ← FRC.Nat.mul_assoc, Nat.mul_comm 2 (2 ^ j)]; exact hk)
    exact ⟨a ^ k, by rw [← pow_mul, Nat.mul_comm, ← e]; exact ha⟩
  · rw [← count_pow, ← hc] at e
    have v : y ^ 2 ^ j % Ω = (Ω - 1) % Ω := val_injective e
    rw [FRC.Nat.mod_eq_of_lt (Nat.lt_trans h hlt), FRC.Nat.mod_eq_of_lt hlt] at v
    exact absurd v (Nat.ne_of_lt h)

/-! ## B16–B19: the register's corollaries (ticket T59, decision D8 (b), 2 December 2026) -/

/-- 00:B16 (p00210) — **the register's product**, on the chart `Ω = 4S + 1`, without a generator: with `k_B := −ħ/c`
(B13), so `k_B c = −ħ`, the product `ħ c k_B` is `1`; its square reads `(ħc)² = G`, and `G k_B² = 1`. No sign choice of
`ħ` or `c` enters: `ħc` is the inverse of `k_B` on every assignment. -/
theorem register_product {Ω : Nat} [Pos Ω] {S : Nat} (hS : Ω = 4 * S + 1) {c ħ k : Shell Ω} (hc : c * c = csq Ω S)
    (hħ : ħ * ħ = -1) (hk : k * c = -ħ) :
    ħ * c * k = 1 ∧ (ħ * c) * (ħ * c) = grav Ω S ∧ grav Ω S * (k * k) = 1 := by
  have h1 : ħ * c * k = 1 := by
    rw [mul_assoc, mul_comm c k, hk, ← mul_neg, hħ, neg_neg]
  have h2 : (ħ * c) * (ħ * c) = grav Ω S := by
    rw [mul_mul_mul_comm, hħ, hc, grav_eq hS, ← neg_mul, one_mul]
  have h3 : grav Ω S * (k * k) = 1 := by
    rw [grav_eq hS, ← hc, ← neg_mul, mul_mul_mul_comm, mul_comm c k, hk, neg_mul_neg, hħ, neg_neg]
  exact ⟨h1, h2, h3⟩

/-- `(1 + u)² = 2u` for a quarter-turn `u² = −1`. -/
theorem one_add_sq {u : Shell Ω} (hu : u * u = -1) : (1 + u) * (1 + u) = (1 + 1) * u := by
  rw [left_distrib, right_distrib, right_distrib, one_mul, one_mul, mul_one, hu, right_distrib, one_mul,
    add_comm u (-1), add_add_add_comm, add_neg, zero_add]

/-- `(1 + u)(1 − u) = 2` for a quarter-turn `u² = −1`. -/
theorem one_add_mul_one_sub {u : Shell Ω} (hu : u * u = -1) : (1 + u) * (1 + -u) = 1 + 1 := by
  rw [left_distrib, right_distrib, right_distrib, one_mul, one_mul, mul_one, ← mul_neg, hu, neg_neg,
    add_assoc, ← add_assoc u (-u) 1, add_neg, zero_add]

/-- 00:B17 (p00211) — **the octant assignment**, on the chart `Ω = 4S + 1`, `Ω` prime, without a generator. A `ζ` with
`ζ⁴ = −1` (B14) and `2c = ζ + ζ⁷` gives the register: `ħ := ζ²` has `ħ² = −1`, `c² = 2⁻¹`, `k_B := −(ζ + ζ³)` has
`k_B c = −ħ`, and `2cζ = 1 + ħ`; on the way `(ζ + ζ⁷)² = 2` and `(ζ + ζ³)² = −2`. Back, any assignment `c² = 2⁻¹`,
`ħ² = −1` is one: `ζ := c(1 + ħ)` has `ζ⁴ = −1`, `ζ² = ħ` and `ζ + ζ⁷ = 2c`. -/
theorem octant_assignment {Ω : Nat} [Pos Ω] (S : Nat) (hp : FRC.Nat.isPrime Ω) (hS : Ω = 4 * S + 1) :
    (∀ ζ c : Shell Ω, ζ ^ 4 = -1 → 2 * c = ζ + ζ ^ 7 →
      ζ ^ 2 * ζ ^ 2 = -1 ∧ c * c = csq Ω S ∧ (-(ζ + ζ ^ 3)) * c = -(ζ ^ 2) ∧ 2 * (c * ζ) = 1 + ζ ^ 2 ∧
      (ζ + ζ ^ 7) * (ζ + ζ ^ 7) = 2 ∧ (ζ + ζ ^ 3) * (ζ + ζ ^ 3) = -2) ∧
    (∀ c ħ : Shell Ω, c * c = csq Ω S → ħ * ħ = -1 →
      (c * (1 + ħ)) ^ 4 = -1 ∧ (c * (1 + ħ)) ^ 2 = ħ ∧ c * (1 + ħ) + (c * (1 + ħ)) ^ 7 = 2 * c) := by
  have h2 := two_ne_zero hS hp
  have hh' : csq Ω S * (1 + 1) = 1 := by rw [mul_comm, ← two_eq]; exact two_mul_half hS
  refine ⟨fun ζ c h4 hc => ?_, fun c ħ hc hħ => ?_⟩
  · have hu : ζ ^ 2 * ζ ^ 2 = -1 := by rw [← pow_add]; exact h4
    have p3 : ζ ^ 3 = ζ ^ 2 * ζ := pow_succ ζ 2
    have p7 : ζ ^ 7 = -(ζ ^ 2) * ζ := by
      rw [show (7 : Nat) = 4 + 3 from rfl, pow_add, h4, p3, neg_one_mul, neg_mul]
    have hA : ζ + ζ ^ 7 = (1 + -ζ ^ 2) * ζ := by rw [p7, right_distrib, one_mul]
    have hB : ζ + ζ ^ 3 = (1 + ζ ^ 2) * ζ := by rw [p3, right_distrib, one_mul]
    have ts := tsirelson h4
    have hzz : ζ * ζ = ζ ^ 2 := (pow_two ζ).symm
    -- (ζ + ζ³)² = (1 + ħ)² ħ = 2ħ · ħ = −2
    have eB : (ζ + ζ ^ 3) * (ζ + ζ ^ 3) = -2 := by
      rw [hB, mul_mul_mul_comm, one_add_sq hu, hzz, mul_assoc, hu, ← mul_neg, mul_one, ← two_eq]
    -- 2 (k_B c) = −(1 + ħ)(1 − ħ) ħ = −2ħ
    have eK : (-(ζ + ζ ^ 3)) * c = -(ζ ^ 2) := by
      apply mul_left_cancel hp h2
      rw [mul_left_comm, hc, hA, hB, ← neg_mul, mul_mul_mul_comm, one_add_mul_one_sub hu, hzz, ← two_eq, ← mul_neg]
    -- 2 (c ζ) = (1 − ħ) ζ² = 1 + ħ
    have eZ : 2 * (c * ζ) = 1 + ζ ^ 2 := by
      rw [← mul_assoc, hc, hA, mul_assoc, hzz, right_distrib, one_mul, ← neg_mul, hu, neg_neg, add_comm]
    -- 2 · 2c² = (2c)² = 2, so 2c² = 1 = 2 · 2⁻¹
    have eC : c * c = csq Ω S := by
      apply mul_left_cancel hp h2
      rw [two_mul_half hS]
      apply mul_left_cancel hp h2
      rw [mul_one, ← mul_assoc, mul_mul_mul_comm, hc, ts]
    exact ⟨hu, eC, eK, eZ, ts, eB⟩
  · have hw : (c * (1 + ħ)) * (c * (1 + ħ)) = ħ := by
      rw [mul_mul_mul_comm, hc, one_add_sq hħ, ← mul_assoc, hh', one_mul]
    have hw2 : (c * (1 + ħ)) ^ 2 = ħ := by rw [pow_two]; exact hw
    have hw4 : (c * (1 + ħ)) ^ 4 = -1 := by
      rw [show (4 : Nat) = 2 + 2 from rfl, pow_add, hw2, hħ]
    have hw7 : (c * (1 + ħ)) ^ 7 = c * (1 + -ħ) := by
      rw [show (7 : Nat) = (4 + 2) + 1 from rfl, pow_succ, pow_add, hw4, hw2, neg_one_mul, mul_left_comm,
        left_distrib, mul_one, ← neg_mul, hħ, neg_neg, add_comm]
    refine ⟨hw4, hw2, ?_⟩
    rw [hw7, ← left_distrib, add_add_add_comm, add_neg, add_zero, mul_comm, ← two_eq]

/-- 00:B18 (p00212) — **the Planck monomials**, on the chart `Ω = 4S + 1`, without a generator. With `k_B c = −ħ`, the
monomials of 10:E1 read: `l_P² = ħG/c³` is `k_B` (`k_B c³ = ħG`), `t_P² = ħG/c⁵` is `2k_B` (`2k_B c⁵ = ħG`),
`m_P² = ħc/G` is `k_B` (`k_B G = ħc`), `E_P² = ħc⁵/G` is `k_B/4` (`k_B G = 4ħc⁵`), and the Planck force `c⁴/G` is `G`
(`c⁴ = G²`). The fourth powers `l_P⁴ = m_P⁴ = G⁻¹` (`G k_B² = 1`) and `t_P⁴ = G⁻³` (`G³ (2k_B)² = 1`) are free of
every sign choice. -/
theorem planck_squares {Ω : Nat} [Pos Ω] {S : Nat} (hS : Ω = 4 * S + 1) {c ħ k : Shell Ω} (hc : c * c = csq Ω S)
    (hħ : ħ * ħ = -1) (hk : k * c = -ħ) :
    k * (c * c * c) = ħ * grav Ω S ∧ (2 * k) * (c * c * (c * c) * c) = ħ * grav Ω S ∧ k * grav Ω S = ħ * c ∧
    k * grav Ω S = (2 * 2) * (ħ * (c * c * (c * c) * c)) ∧ c * c * (c * c) = grav Ω S * grav Ω S ∧
    grav Ω S * (k * k) = 1 ∧ (grav Ω S * grav Ω S * grav Ω S) * ((2 * k) * (2 * k)) = 1 := by
  have h2 := two_mul_half (Ω := Ω) hS
  have hG : grav Ω S = -(c * c) := by rw [grav_eq hS, hc]
  have e1 : k * (c * c * c) = ħ * grav Ω S := by
    rw [hG, mul_comm (c * c) c, ← mul_assoc, hk, ← mul_neg, ← neg_mul]
  have h4 : (2 * 2) * (c * c * (c * c)) = 1 := by
    rw [mul_mul_mul_comm, hc, h2, one_mul]
  have e2 : (2 * k) * (c * c * (c * c) * c) = ħ * grav Ω S := by
    rw [mul_assoc (c * c) (c * c) c, mul_mul_mul_comm 2 k (c * c) (c * c * c), mul_left_comm k (c * c) c, hc, h2,
      one_mul, hk, hG, ← hc, mul_comm ħ, ← mul_neg, ← neg_mul]
  have e3 : k * grav Ω S = ħ * c := by
    rw [hG, ← mul_neg, ← mul_assoc, hk, ← neg_mul, neg_neg]
  have e4 : k * grav Ω S = (2 * 2) * (ħ * (c * c * (c * c) * c)) := by
    rw [e3, mul_left_comm (2 * 2) ħ, ← mul_assoc (2 * 2) (c * c * (c * c)) c, h4, one_mul]
  have e5 : c * c * (c * c) = grav Ω S * grav Ω S := by rw [hG, neg_mul_neg]
  have e6 : grav Ω S * (k * k) = 1 := (register_product hS hc hħ hk).2.2
  have e7 : (grav Ω S * grav Ω S * grav Ω S) * ((2 * k) * (2 * k)) = 1 := by
    rw [mul_mul_mul_comm 2 k 2 k, mul_mul_mul_comm (grav Ω S * grav Ω S) (grav Ω S) (2 * 2) (k * k), e6, mul_one,
      mul_comm, ← e5, h4]
  exact ⟨e1, e2, e3, e4, e5, e6, e7⟩

/-- Euler's obstruction: on the chart `Ω = 4S + 1`, `Ω` prime, a residue with `x^(2S) = −1` is no square. -/
theorem not_square_of_euler (hp : FRC.Nat.isPrime Ω) {S : Nat} (hS : Ω = 4 * S + 1) {x : Shell Ω}
    (h : x ^ (2 * S) = -1) : ¬ ∃ y : Shell Ω, y * y = x := fun ⟨y, hy⟩ => by
  have h2 := chart_gt_two hp hS
  match decEq y 0 with
  | .isTrue e =>
    rw [e, zero_mul] at hy
    rw [← hy] at h
    match S, hS with
    | 0, hS0 => exact absurd (hS0 ▸ h2) (by decide)
    | m + 1, _ =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 from rfl, pow_succ, mul_zero] at h
      exact neg_one_ne_zero hp h.symm
  | .isFalse h0 =>
    have hf := fermat hp h0
    have e : Ω - 1 = 2 * (2 * S) := by rw [hS, FRC.Nat.add_sub_cancel, ← FRC.Nat.mul_assoc]
    rw [e, pow_mul, pow_two, hy, h] at hf
    exact neg_one_ne_one h2 hf

/-- 00:B19 (p00213) — **the character of `c`**, on the chart `Ω = 4S + 1`, `Ω` prime, without a generator, given the
register (`c² = 2⁻¹`, `ħ² = −1`, `k_B c = −ħ`; `S` even). `ħ = (c(1 + ħ))²`, `G = (ħc)²` and `S = (ħc²)²` are squares;
`k_B = (1 − ħ)² c` and `c = ((1 + ħ)c²)² k_B`. So `c` is a square iff `k_B` is, iff `ħc` is, iff `2` is a fourth power. -/
theorem character_of_c {Ω : Nat} [Pos Ω] {S : Nat} (hp : FRC.Nat.isPrime Ω) (hS : Ω = 4 * S + 1) {c ħ k : Shell Ω}
    (hc : c * c = csq Ω S) (hħ : ħ * ħ = -1) (hk : k * c = -ħ) :
    (c * (1 + ħ)) * (c * (1 + ħ)) = ħ ∧ (ħ * c) * (ħ * c) = grav Ω S ∧
    (ħ * (c * c)) * (ħ * (c * c)) = ofNat S ∧
    k = (1 + -ħ) * (1 + -ħ) * c ∧ c = ((1 + ħ) * (c * c)) * ((1 + ħ) * (c * c)) * k ∧
    ((∃ y : Shell Ω, y * y = c) ↔ (∃ y : Shell Ω, y * y = k)) ∧
    ((∃ y : Shell Ω, y * y = c) ↔ (∃ y : Shell Ω, y * y = ħ * c)) ∧
    ((∃ y : Shell Ω, y * y = c) ↔ (∃ z : Shell Ω, z * z * (z * z) = 2)) := by
  have h2 := two_ne_zero hS hp
  have h2c : 2 * (c * c) = 1 := by rw [hc]; exact two_mul_half hS
  have hh' : csq Ω S * (1 + 1) = 1 := by rw [mul_comm, ← two_eq]; exact two_mul_half hS
  have hG : grav Ω S = -(c * c) := by rw [grav_eq hS, hc]
  have hu' : (-ħ) * (-ħ) = -1 := by rw [neg_mul_neg]; exact hħ
  -- the witnesses: ħ = (c(1 + ħ))², −ħ = (c(1 − ħ))²
  have hw : (c * (1 + ħ)) * (c * (1 + ħ)) = ħ := by
    rw [mul_mul_mul_comm, hc, one_add_sq hħ, ← mul_assoc, hh', one_mul]
  have hv : (c * (1 + -ħ)) * (c * (1 + -ħ)) = -ħ := by
    rw [mul_mul_mul_comm, hc, one_add_sq hu', ← mul_assoc, hh', one_mul]
  have hhc : (ħ * c) * (ħ * c) = grav Ω S := by
    rw [mul_mul_mul_comm, hħ, hG, neg_one_mul]
  -- S = −c⁴ = (ħc²)², from 2S = G = −c² and 2c² = 1
  have hSq : (ħ * (c * c)) * (ħ * (c * c)) = ofNat S := by
    apply mul_left_cancel hp h2
    rw [show (2 : Shell Ω) * ofNat S = grav Ω S from ofNat_mul 2 S, hG, mul_mul_mul_comm, hħ, neg_one_mul,
      ← mul_neg, ← mul_assoc, h2c, one_mul]
  -- k_B = k_B · 2c² = 2c (k_B c) = −2ħ c = (1 − ħ)² c
  have hkt : k = (1 + -ħ) * (1 + -ħ) * c := by
    calc k = k * (2 * (c * c)) := by rw [h2c, mul_one]
      _ = 2 * c * (k * c) := by rw [← mul_assoc 2 c c, mul_comm k, mul_assoc (2 * c) c k, mul_comm c k]
      _ = 2 * (-ħ * c) := by rw [hk, mul_assoc, mul_comm c]
      _ = (1 + -ħ) * (1 + -ħ) * c := by rw [one_add_sq hu', ← two_eq, mul_assoc]
  have hst : ((1 + ħ) * (c * c)) * (1 + -ħ) = 1 := by
    rw [mul_comm (1 + ħ) (c * c), mul_assoc, one_add_mul_one_sub hħ, ← two_eq, mul_comm, h2c]
  have hcs : c = ((1 + ħ) * (c * c)) * ((1 + ħ) * (c * c)) * k := by
    rw [hkt, ← mul_assoc, mul_mul_mul_comm ((1 + ħ) * (c * c)) ((1 + ħ) * (c * c)) (1 + -ħ) (1 + -ħ), hst, one_mul,
      one_mul]
  refine ⟨hw, hhc, hSq, hkt, hcs, ⟨fun ⟨y, hy⟩ => ⟨(1 + -ħ) * y, ?_⟩, fun ⟨y, hy⟩ => ⟨((1 + ħ) * (c * c)) * y, ?_⟩⟩,
    ⟨fun ⟨y, hy⟩ => ⟨(c * (1 + ħ)) * y, ?_⟩, fun ⟨y, hy⟩ => ⟨(c * (1 + -ħ)) * y, ?_⟩⟩,
    ⟨fun ⟨y, hy⟩ => ⟨2 * c * y, ?_⟩, fun ⟨z, hz⟩ => ?_⟩⟩
  · rw [hkt, mul_mul_mul_comm, hy]
  · exact (by rw [mul_mul_mul_comm, hy] : _ = ((1 + ħ) * (c * c)) * ((1 + ħ) * (c * c)) * k).trans hcs.symm
  · rw [mul_mul_mul_comm, hw, hy]
  · rw [mul_mul_mul_comm, hv, hy, ← mul_assoc, ← neg_mul, hħ, neg_neg, one_mul]
  · have e2 : (2 * c) * (2 * c) = 2 := by rw [mul_mul_mul_comm, mul_assoc, h2c, mul_one]
    have ez : (2 * c * y) * (2 * c * y) = 2 * c := by rw [mul_mul_mul_comm, e2, hy]
    rw [ez, e2]
  · have hq : (c * (z * z)) * (c * (z * z)) = 1 := by rw [mul_mul_mul_comm, hz, hc, mul_comm, two_mul_half hS]
    match sq_eq_one hp hq with
    | .inl e => exact ⟨c * z, by rw [mul_mul_mul_comm, mul_assoc, e, mul_one]⟩
    | .inr e => exact ⟨ħ * (c * z), by
        rw [mul_mul_mul_comm, hħ, mul_mul_mul_comm, mul_assoc, e, ← mul_neg, mul_one, neg_one_mul, neg_neg]⟩

/-- 00:B19 (p00213) — **the character of `c` is a value**, decided on five charts with `S` even. On the Carriers
233, 30 089 and 2 408 561 the register's `c` (159, 27 765, 2 237 455; `c² = 2S + 1`) is a square, of 25, 3 940 and
1 461 494. On 41 and 137, which satisfy the same congruences, `c` (12, 53) has `c^(2S) = −1` and is no square. -/
theorem character_labs :
    ((159 : Shell 233) * 159 = csq 233 58 ∧ (25 : Shell 233) * 25 = 159) ∧
    ((27765 : Shell 30089) * 27765 = csq 30089 7522 ∧ (3940 : Shell 30089) * 3940 = 27765) ∧
    ((2237455 : Shell 2408561) * 2237455 = csq 2408561 602140 ∧ (1461494 : Shell 2408561) * 1461494 = 2237455) ∧
    ((12 : Shell 41) * 12 = csq 41 10 ∧ ¬ ∃ y : Shell 41, y * y = 12) ∧
    ((53 : Shell 137) * 53 = csq 137 34 ∧ ¬ ∃ y : Shell 137, y * y = 53) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ⟨by decide +kernel, ?_⟩, ⟨by decide +kernel, ?_⟩⟩
  · exact not_square_of_euler (S := 10) (by decide +kernel) rfl (by decide +kernel)
  · exact not_square_of_euler (S := 34) (by decide +kernel) rfl (by decide +kernel)

/-! ## The scale tour (00:B20; 3 December 2026) -/

/-- **B20 (p00205), the scale tour: the fixed point.** On a prime Carrier a state that is its own square is `0` or the unit:
`y² = y` gives `y(y − 1) = 0`, and a prime shell has no zero divisors. -/
theorem tour_fixed_point (hp : FRC.Nat.isPrime Ω) (y : Shell Ω) (h : y * y = y) : y = 0 ∨ y = 1 := by
  have e : y * (y + -1) = 0 := by rw [left_distrib, h, ← mul_neg, mul_one, add_neg]
  cases Prime.mul_eq_zero hp e with
  | inl h0 => exact Or.inl h0
  | inr h1 => exact Or.inr (by rw [eq_neg_of_add_eq_zero h1, neg_neg])

/-- **B20 (p00205), the scale tour: the closure.** On a prime Carrier a state whose square is the unit is the unit or `−1`,
the count `Ω − 1` (`two_power_tower`): `y² = 1` gives `(y − 1)(y + 1) = 0`. Squaring returns to the unit at the Carrier's
count and at no other count. -/
theorem tour_closure (hp : FRC.Nat.isPrime Ω) (y : Shell Ω) (h : y * y = 1) : y = 1 ∨ y = -1 := by
  have e : (y + -1) * (y + 1) = 0 := by
    rw [right_distrib, left_distrib, left_distrib, h, mul_one, neg_one_mul, neg_one_mul, add_assoc,
      ← add_assoc y (-y) (-1), add_neg, zero_add, add_neg]
  cases Prime.mul_eq_zero hp e with
  | inl h1 => exact Or.inl (by rw [eq_neg_of_add_eq_zero h1, neg_neg])
  | inr h2 => exact Or.inr (eq_neg_of_add_eq_zero h2)

/-- **B20 (p00205), the scale tour: the chain of exact squares.** For a count `q ≥ 2` of the window of a Subject `p`,
`q² < p`, nested in the Carrier `Ω = 4S + 1`, `p² < Ω`: `1 < q < q² < p < p² < Ω − 1` and `q⁴ < Ω − 1`. Every square below
the Carrier's count is exact, and none is the unit or the count (`p²` is odd and `4S` is even). -/
theorem tour_chain (q p S : Nat) (hq : 2 ≤ q) (hp : p % 2 = 1) (h1 : q * q < p) (h2 : p * p < 4 * S + 1) :
    1 < q ∧ q < q * q ∧ q * q < p ∧ p < p * p ∧ p * p < 4 * S + 1 - 1 ∧ (q * q) * (q * q) < 4 * S + 1 - 1 := by
  have sq : ∀ n : Nat, 2 ≤ n → n < n * n := fun n hn =>
    have h1' : 1 ≤ n := Nat.le_trans (by decide) hn
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) ((Nat.two_mul n) ▸ Nat.add_le_add_left h1' n))
      (Nat.mul_le_mul_right n hn)
  have hqq : q < q * q := sq q hq
  have hp2 : 2 ≤ p := Nat.le_trans hq (Nat.le_of_lt (Nat.lt_trans hqq h1))
  have p0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp2
  have e1 : p * p ≤ 4 * S := Nat.le_of_lt_succ h2
  have e2 : p * p % 2 = 1 := by rw [FRC.Nat.mul_mod p p 2 (by decide), hp]
  have e3 : 4 * S % 2 = 0 := by rw [FRC.Nat.mul_mod 4 S 2 (by decide)]; show 0 * (S % 2) % 2 = 0; rw [Nat.zero_mul]
  have e4 : p * p ≠ 4 * S := fun e => by rw [e] at e2; rw [e3] at e2; exact Nat.zero_ne_one e2
  have hn : p * p < 4 * S + 1 - 1 := by rw [Nat.add_sub_cancel]; exact Nat.lt_of_le_of_ne e1 e4
  have hb : (q * q) * p + p ≤ p * p := by
    have := Nat.mul_le_mul_right p h1
    rwa [Nat.succ_mul] at this
  have h4 : (q * q) * (q * q) < p * p :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (q * q) (Nat.le_of_lt h1))
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right p0) hb)
  exact ⟨hq, hqq, h1, sq p hp2, hn, Nat.lt_trans h4 hn⟩

/-- **B20 (p00205), the scale tour: the three laboratory pairs** with the largest count of each window, `(3, 13, 233)`,
`(13, 173, 30089)` and `(39, 1549, 2408561)`. -/
theorem tour_labs : 3 * 3 < 13 ∧ 13 * 13 < 233 - 1 ∧ (3 * 3) * (3 * 3) < 233 - 1 ∧
    13 * 13 < 173 ∧ 173 * 173 < 30089 - 1 ∧ (13 * 13) * (13 * 13) < 30089 - 1 ∧
    39 * 39 < 1549 ∧ 1549 * 1549 < 2408561 - 1 ∧ (39 * 39) * (39 * 39) < 2408561 - 1 := by decide

/-! ## Old names (task LM24): the chart's lemmas are `Shell.Prime`'s, in `Theme/Field.lean` -/

omit [Pos Ω] in
theorem chart_gt_two (hp : FRC.Nat.isPrime Ω) {S : Nat} (hS : Ω = 4 * S + 1) : 2 < Ω := Prime.chart_gt_two hp hS
theorem two_eq : (2 : Shell Ω) = 1 + 1 := Prime.two_eq
theorem add_one_add_one_neg (a : Shell Ω) : a + 1 + (1 + -a) = 1 + 1 := Prime.add_one_add_one_neg a
theorem octant_sector (hp : FRC.Nat.isPrime Ω) {S : Nat} (hS : Ω = 4 * S + 1) :
    (∃ ζ : Shell Ω, ζ ^ 8 = 1 ∧ ζ ^ 4 ≠ 1) ↔ S % 2 = 0 := Prime.octant_sector hp hS
theorem tsirelson {ζ : Shell Ω} (h4 : ζ ^ 4 = -1) : (ζ + ζ ^ 7) * (ζ + ζ ^ 7) = 2 := Prime.tsirelson h4
theorem parity_flips {S : Nat} (hS : Ω = 4 * S + 1) {x : Shell Ω} (hx : x ≠ 0) :
    x.val % 2 = 0 ↔ ¬ (-x).val % 2 = 0 := Prime.parity_flips hS hx

end Carrier
end FRC
