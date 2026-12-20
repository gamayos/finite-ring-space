import FrcCore.Theme.Observed
import FrcCore.Theme.Thue

/-!
# FrcCore.Theme.Determine — what the observed values determine (20-rh, 19 December 2026)

The value of a mode at one label (row D19 (i)): every nonzero residue is `ℓ^k·g^r` with `r < (p−1)/d`, through the gcd of
the place of `ℓ`, and `g^(f−1)` needs `r = f − 1`. The composed statements of rows G17 (vi) and (vii) and G23 on the
observed values of `Theme/Observed.lean`: the counts of one class agree modulo the orders of its labels, the decision of the
cardinal pair by a search over the labels and the exponents of the window, the errors of the zero label and of the energy.
The labels of the window generate the cycle (row G23 (ii)). No axioms.
-/

namespace FRC.Horizon

open FRC.Shell FRC.Shell.Frame

variable {p : Nat} [Pos p] {κ : Nat} {g : Shell p}

section determine20261219

/-! ## The value of a mode at one label (20:D19 (i)) -/

/-- 20:D19 (i) — the places `m` at which the drive gives a power of the label `ℓ`: `g^m = ℓ^k` for a count `k`. -/
def PowPlace (g ℓ : Shell p) (m : Nat) : Prop := ∃ k : Nat, g ^ m = ℓ ^ k

/-- 20:D19 (i) — the places of the powers of `ℓ` are closed under multiples. -/
theorem powPlace_mul {ℓ : Shell p} {a : Nat} (h : PowPlace g ℓ a) (u : Nat) : PowPlace g ℓ (a * u) :=
  match h with
  | ⟨k, hk⟩ => ⟨k * u, by rw [pow_mul, hk, ← pow_mul]⟩

/-- 20:D19 (i) — the places of the powers of `ℓ` are closed under the remainder: from `b = a·u + r`, `g^r = g^b · (ℓ^k)⁻¹`. -/
theorem powPlace_sub (F : Frame p κ g) {ℓ : Shell p} (hℓ : ℓ ≠ 0) {a r : Nat} (ha : PowPlace g ℓ a)
    (hb : PowPlace g ℓ (a + r)) : PowPlace g ℓ r :=
  match ha, hb with
  | ⟨k1, h1⟩, ⟨k2, h2⟩ => by
    refine ⟨k2 + k1 * (p - 1 - 1), ?_⟩
    have hp1 : 1 ≤ p - 1 := by
      rw [F.n_eq]; exact Nat.le_trans (Nat.succ_le_of_lt (by decide : 0 < 4)) (Nat.le_mul_of_pos_right 4 F.cap_pos)
    have hinv : ℓ ^ k1 * ℓ ^ (k1 * (p - 1 - 1)) = 1 := by
      have e : k1 + k1 * (p - 1 - 1) = (p - 1) * k1 := by
        calc k1 + k1 * (p - 1 - 1) = k1 * (1 + (p - 1 - 1)) := by rw [Nat.mul_add, Nat.mul_one]
          _ = k1 * (p - 1) := by rw [FRC.Nat.add_sub_of_le hp1]
          _ = (p - 1) * k1 := Nat.mul_comm _ _
      rw [← pow_add, e, pow_mul, unit_pow_card F hℓ, one_pow]
    rw [pow_add, ← h2, pow_add, h1, mul_comm (ℓ ^ k1), mul_assoc, hinv, mul_one]

/-- 20:D19 (i) — the Euclidean algorithm on the places of the powers of `ℓ`: from two such places `a` and `b` it gives a place
that divides both, their gcd. -/
theorem powPlace_gcd (F : Frame p κ g) {ℓ : Shell p} (hℓ : ℓ ≠ 0) :
    ∀ fuel a b : Nat, a ≤ fuel → PowPlace g ℓ a → PowPlace g ℓ b →
      ∃ m, PowPlace g ℓ m ∧ (∃ u, a = m * u) ∧ (∃ v, b = m * v)
  | fuel, 0, b, _, _, hb => ⟨b, hb, ⟨0, (Nat.mul_zero b).symm⟩, ⟨1, (Nat.mul_one b).symm⟩⟩
  | 0, a + 1, _, h, _, _ => absurd h (Nat.not_succ_le_zero a)
  | fuel + 1, a + 1, b, h, ha, hb =>
    match FRC.Nat.mod_spec (a + 1) (Nat.succ_pos a) b with
    | ⟨q, hq⟩ =>
      have hr : b % (a + 1) ≤ fuel := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.mod_lt b (Nat.succ_pos a)) h)
      have hbr : PowPlace g ℓ ((a + 1) * q + b % (a + 1)) := by rw [← hq]; exact hb
      have hpr : PowPlace g ℓ (b % (a + 1)) := powPlace_sub F hℓ (powPlace_mul ha q) hbr
      match powPlace_gcd F hℓ fuel (b % (a + 1)) (a + 1) hr hpr ha with
      | ⟨m, hm, ⟨u, hu⟩, ⟨v, hv⟩⟩ =>
        ⟨m, hm, ⟨v, hv⟩, ⟨v * q + u, by
          rw [hq, Nat.mul_add, ← FRC.Nat.mul_assoc, ← hv, ← hu]⟩⟩

/-- 20:D19 (i) — a label of order `d` divides the cycle: `d·f = p − 1` for an integer `f`. -/
theorem order_dvd_cycle (F : Frame p κ g) {ℓ : Shell p} (hℓ : ℓ ≠ 0) {d : Nat} (hd0 : 0 < d) (hd : IsPrimitive ℓ d) :
    ∃ f, d * f = p - 1 :=
  match FRC.Nat.mod_spec d hd0 (p - 1) with
  | ⟨f, hf⟩ => by
    refine ⟨f, ?_⟩
    have h1 : ℓ ^ ((p - 1) % d) = 1 := by
      have h0 : ℓ ^ (p - 1) = 1 := unit_pow_card F hℓ
      rw [hf, pow_add, pow_mul, hd.1, one_pow, one_mul] at h0
      exact h0
    match Nat.decEq ((p - 1) % d) 0 with
    | .isTrue h0 => rw [h0, Nat.add_zero] at hf; exact hf.symm
    | .isFalse h0 => exact absurd h1 (hd.2 _ (Nat.mod_lt _ hd0) (Nat.pos_of_ne_zero h0))

/-- 20:D19 (i) — the value of a mode at one label. Let `ℓ` be a nonzero residue of order `d`, and `d·f = p − 1`. Then
`g^f` is a power of `ℓ`; every nonzero residue `y` is `ℓ^k·g^r` with `r < f`; and the residue `g^(f − 1)` needs `r = f − 1`, so
no smaller bound holds for every `y`. The proof runs the Euclidean algorithm on the place `c` of `ℓ = g^c` and on `p − 1`: their
gcd `gcd(c, p − 1)` is a place of a power of `ℓ`, `ℓ^((p − 1)/gcd(c, p − 1)) = 1` gives `gcd(c, p − 1) ≤ f`, and no place `0 < m < f` gives a power of `ℓ`. -/
theorem label_place_steps (F : Frame p κ g) {ℓ : Shell p} (hℓ : ℓ ≠ 0) {d f : Nat} (hd0 : 0 < d) (hd : IsPrimitive ℓ d)
    (hdf : d * f = p - 1) :
    (∃ k : Nat, g ^ f = ℓ ^ k) ∧ (∀ y : Shell p, y ≠ 0 → ∃ k r : Nat, r < f ∧ y = ℓ ^ k * g ^ r) ∧
      (∀ k r : Nat, r < f → g ^ (f - 1) = ℓ ^ k * g ^ r → r = f - 1) := by
  have hn0 : 0 < p - 1 := F.n_pos
  have hf0 : 0 < f := Nat.pos_of_ne_zero (fun e => by rw [e, Nat.mul_zero] at hdf; exact absurd hdf.symm (Nat.ne_of_gt hn0))
  -- no place `0 < m < f` gives a power of `ℓ`
  have hnone : ∀ m, 0 < m → m < f → ¬ PowPlace g ℓ m := by
    intro m hm hmf hP
    match hP with
    | ⟨k, hk⟩ =>
      have h1 : g ^ (m * d) = 1 := by rw [pow_mul, hk, ← pow_mul, Nat.mul_comm, pow_mul, hd.1, one_pow]
      have h2 := F.mod_eq_zero_of_pow_eq_one h1
      have h3 : m * d < p - 1 := by
        rw [← hdf, Nat.mul_comm d f]; exact FRC.Nat.mul_lt_mul_of_lt_of_pos hmf hd0
      rw [FRC.Nat.mod_eq_of_lt h3] at h2
      exact absurd h2 (Nat.ne_of_gt (Nat.mul_pos hm hd0))
  -- the place `f` gives a power of `ℓ`
  have hplace : PowPlace g ℓ f := by
    match F.eq_pow_of_ne_zero hℓ with
    | ⟨c, _, hc⟩ =>
      have hPc : PowPlace g ℓ c := ⟨1, by rw [pow_succ, pow_zero, one_mul]; exact hc⟩
      have hPn : PowPlace g ℓ (p - 1) := ⟨0, by rw [F.pow_n, pow_zero]⟩
      match powPlace_gcd F hℓ c c (p - 1) (Nat.le_refl c) hPc hPn with
      | ⟨m, hm, ⟨u, hu⟩, ⟨v, hv⟩⟩ =>
        have hv0 : 0 < v := Nat.pos_of_ne_zero (fun e => by
          rw [e, Nat.mul_zero] at hv; exact absurd hv (Nat.ne_of_gt hn0))
        have hm0 : 0 < m := Nat.pos_of_ne_zero (fun e => by
          rw [e, Nat.zero_mul] at hv; exact absurd hv (Nat.ne_of_gt hn0))
        have hlv : ℓ ^ v = 1 := by
          rw [← hc, ← pow_mul, hu, FRC.Nat.mul_assoc, Nat.mul_comm u v, ← FRC.Nat.mul_assoc, ← hv, pow_mul,
            F.pow_n, one_pow]
        have hdv : d ≤ v := match Nat.lt_or_ge v d with
          | .inl h => absurd hlv (hd.2 v h hv0)
          | .inr h => h
        have hmf : m ≤ f := match Nat.lt_or_ge f m with
          | .inl h => by
            have h1 : f * d < m * d := FRC.Nat.mul_lt_mul_of_lt_of_pos h hd0
            have h2 : m * d ≤ m * v := Nat.mul_le_mul_left m hdv
            rw [← hv, ← hdf, Nat.mul_comm f d] at *
            exact absurd (Nat.lt_of_lt_of_le h1 h2) (Nat.lt_irrefl _)
          | .inr h => h
        have hfm : f ≤ m := match Nat.lt_or_ge m f with
          | .inl h => absurd hm (hnone m hm0 h)
          | .inr h => h
        rw [Nat.le_antisymm hfm hmf]; exact hm
  refine ⟨hplace, ?_, ?_⟩
  · intro y hy
    match F.eq_pow_of_ne_zero hy, hplace with
    | ⟨m, _, hm⟩, ⟨k, hk⟩ =>
      match FRC.Nat.mod_spec f hf0 m with
      | ⟨q, hq⟩ =>
        refine ⟨k * q, m % f, Nat.mod_lt m hf0, ?_⟩
        have e : g ^ m = g ^ (f * q + m % f) := by rw [← hq]
        rw [← hm, e, pow_add, pow_mul, hk, ← pow_mul]
  · intro k r hr h
    have hrf : r ≤ f - 1 := FRC.Nat.le_sub_of_add_le (Nat.succ_le_of_lt hr)
    match Nat.lt_or_ge r (f - 1) with
    | .inr h1 => exact Nat.le_antisymm hrf h1
    | .inl h1 =>
      have hm0 : 0 < f - 1 - r := Nat.pos_of_ne_zero (fun e => by
        have h2 := FRC.Nat.add_sub_of_le hrf
        rw [e, Nat.add_zero] at h2
        rw [h2] at h1
        exact Nat.lt_irrefl _ h1)
      have hmf : f - 1 - r < f := Nat.lt_of_le_of_lt (Nat.sub_le (f - 1) r) (Nat.sub_lt hf0 (by decide))
      have e1 : g ^ (f - 1 - r) * g ^ r = ℓ ^ k * g ^ r := by
        rw [← pow_add, FRC.Nat.sub_add_cancel hrf]; exact h
      have hgr : g ^ r ≠ 0 := F.pow_ne_zero r
      have e2 : g ^ (f - 1 - r) = ℓ ^ k := by
        rw [mul_comm, mul_comm (ℓ ^ k)] at e1; exact F.mul_left_cancel hgr e1
      exact absurd ⟨k, e2⟩ (hnone _ hm0 hmf)

/-! ## The composed statements (20:G17 (vi), 20:G23) -/

/-- 20:G17 (vi) — the counts agree modulo the order of every observed label: if the modes of counts `k ≤ k'` have the same
observed values and the observed label `n` has order `d`, then `d` divides `k' − k`. -/
theorem same_observed_mod (F : Frame p κ g) {q : Nat} (hq : q < p) {k k' : Nat} (hkk : k ≤ k')
    (hs : SameObserved p q k k') {n d : Nat} (h2 : 2 ≤ n) (hnq : n ≤ q) (hd0 : 0 < d)
    (hd : IsPrimitive (ofNat n : Shell p) d) (ho : Observed n ((ofNat n : Shell p) ^ k)) : (k' - k) % d = 0 :=
  (pow_eq_one_iff_mod hd0 hd (k' - k)).1 (((same_observed_iff F hq hkk).1 hs n h2 hnq).2 ho)

/-- 20:G17 (vii) — the witness of the cardinal pair, in a form with bounded searches. -/
def CardinalWitness (p q κ : Nat) [Pos p] : Prop :=
  ∃ n, n < q + 1 ∧ (2 ≤ n ∧ ((ofNat n : Shell p) ^ (2 * κ) = -1 ∧
    ∃ j, j < q + 1 ∧ (0 < j ∧ n ^ j < p ∧ (ofNat (n ^ j) : Shell p) * ofNat (n ^ j) = -1)))

/-- One step of a power capped at `p`: below `p` the value is multiplied by `n`, at or above `p` it stays. -/
def capStep (n p a : Nat) : Nat :=
  match Nat.decLt a p with
  | .isTrue _ => n * a
  | .isFalse _ => a

/-- The power `n^j` capped at `p`: it equals `n^j` while `n^j < p` and stops at the first value at or above `p`, so it is never
more than `n·p`. -/
def capPow (n p : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => capStep n p (capPow n p j)

omit [Pos p] in
theorem capStep_of_lt {n a : Nat} (h : a < p) : capStep n p a = n * a := by
  unfold capStep
  match Nat.decLt a p with
  | .isTrue _ => rfl
  | .isFalse h' => exact absurd h h'

omit [Pos p] in
theorem capStep_of_not_lt {n a : Nat} (h : ¬ a < p) : capStep n p a = a := by
  unfold capStep
  match Nat.decLt a p with
  | .isTrue h' => exact absurd h' h
  | .isFalse _ => rfl

omit [Pos p] in
/-- The capped power is `n^j` below `p`, and at or above `p` when `n^j` is. -/
theorem capPow_spec {n : Nat} (hn : 1 ≤ n) :
    ∀ j, (n ^ j < p ∧ capPow n p j = n ^ j) ∨ (p ≤ n ^ j ∧ p ≤ capPow n p j)
  | 0 => by
    have e : capPow n p 0 = 1 := rfl
    rw [e, Nat.pow_zero]
    match Nat.decLt 1 p with
    | .isTrue h => exact Or.inl ⟨h, rfl⟩
    | .isFalse h => exact Or.inr ⟨Nat.le_of_not_lt h, Nat.le_of_not_lt h⟩
  | j + 1 => by
    have e : capPow n p (j + 1) = capStep n p (capPow n p j) := rfl
    match capPow_spec hn j with
    | .inl ⟨hlt, he⟩ =>
      rw [e, he, capStep_of_lt hlt, Nat.pow_succ, Nat.mul_comm (n ^ j) n]
      match Nat.decLt (n * n ^ j) p with
      | .isTrue h => exact Or.inl ⟨h, rfl⟩
      | .isFalse h => exact Or.inr ⟨Nat.le_of_not_lt h, Nat.le_of_not_lt h⟩
    | .inr ⟨hle, hc⟩ =>
      rw [e, capStep_of_not_lt (Nat.not_lt_of_le hc)]
      exact Or.inr ⟨Nat.le_trans hle (by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right (n ^ j) hn), hc⟩

omit [Pos p] in
theorem capPow_lt_iff {n : Nat} (hn : 1 ≤ n) (j : Nat) : capPow n p j < p ↔ n ^ j < p :=
  match capPow_spec (p := p) hn j with
  | .inl ⟨hlt, he⟩ => ⟨fun _ => hlt, fun _ => he ▸ hlt⟩
  | .inr ⟨hle, hc⟩ => ⟨fun h => absurd h (Nat.not_lt_of_le hc), fun h => absurd h (Nat.not_lt_of_le hle)⟩

omit [Pos p] in
theorem capPow_eq {n j : Nat} (hn : 1 ≤ n) (h : n ^ j < p) : capPow n p j = n ^ j :=
  match capPow_spec (p := p) hn j with
  | .inl ⟨_, he⟩ => he
  | .inr ⟨hle, _⟩ => absurd h (Nat.not_lt_of_le hle)

/-- 20:G17 (vii) — the witness with the powers capped at `p`. -/
def CardinalWitnessCap (p q κ : Nat) [Pos p] : Prop :=
  ∃ n, n < q + 1 ∧ (2 ≤ n ∧ ((ofNat n : Shell p) ^ (2 * κ) = -1 ∧
    ∃ j, j < q + 1 ∧ (0 < j ∧ capPow n p j < p ∧ (ofNat (capPow n p j) : Shell p) * ofNat (capPow n p j) = -1)))

theorem cardinalWitness_cap_iff {q : Nat} : CardinalWitnessCap p q κ ↔ CardinalWitness p q κ :=
  ⟨fun ⟨n, hn, h2, hc, j, hj, hj0, hl, ha⟩ =>
    have hn1 : 1 ≤ n := Nat.le_trans (by decide) h2
    have hl' := (capPow_lt_iff hn1 j).1 hl
    ⟨n, hn, h2, hc, j, hj, hj0, hl', by rw [← capPow_eq hn1 hl']; exact ha⟩,
   fun ⟨n, hn, h2, hc, j, hj, hj0, hl, ha⟩ =>
    have hn1 : 1 ≤ n := Nat.le_trans (by decide) h2
    ⟨n, hn, h2, hc, j, hj, hj0, (capPow_lt_iff hn1 j).2 hl, by rw [capPow_eq hn1 hl]; exact ha⟩⟩

/-- 20:G17 (vii) — the witness is decided by a finite search over the labels `n ≤ q` of the window and the exponents `j ≤ q`, as
in Definition 7.5, with the powers capped at `p` (`capPow`): the capped powers stay below `q·p` and the products of two residues below `p²`,
which is below `Ω` for every Subject. -/
def cardinalWitnessDec (p q κ : Nat) [Pos p] : Decidable (CardinalWitness p q κ) :=
  @decidable_of_iff (CardinalWitness p q κ) (CardinalWitnessCap p q κ) cardinalWitness_cap_iff (@decExistsLT _ (fun n => @instDecidableAnd _ _
    (Nat.decLe 2 n) (@instDecidableAnd _ _ (inferInstance) (@decExistsLT _ (fun _ => inferInstance) (q + 1)))) (q + 1))

omit [Pos p] in
/-- `m² ≤ 2^m` for `m ≥ 4`. -/
theorem sq_le_two_pow : ∀ t, (t + 4) * (t + 4) ≤ 2 ^ (t + 4)
  | 0 => Nat.le_refl _
  | t + 1 => by
    have ih := sq_le_two_pow t
    have h1 : (t + 4) + (t + 4) + 1 ≤ (t + 4) * (t + 4) := by
      have h3 : (t + 4) + (t + 4) + 1 ≤ (t + 4) * 3 := by
        rw [Nat.mul_succ, Nat.mul_two]; exact Nat.add_le_add_left (Nat.le_add_left 1 (t + 3)) _
      exact Nat.le_trans h3 (Nat.mul_le_mul_left _ (Nat.le_trans (by decide : 3 ≤ 4) (Nat.le_add_left 4 t)))
    have e : (t + 1 + 4) * (t + 1 + 4) = (t + 4) * (t + 4) + ((t + 4) + (t + 4) + 1) := by
      rw [Nat.add_right_comm t 1 4, Nat.succ_mul, Nat.mul_succ, Nat.add_assoc ((t + 4) * (t + 4)) (t + 4) (t + 4 + 1),
        ← Nat.add_assoc (t + 4) (t + 4) 1]
    rw [e, Nat.add_right_comm t 1 4, Nat.pow_succ, Nat.mul_two]
    exact Nat.add_le_add ih (Nat.le_trans h1 ih)

omit [Pos p] in
/-- 20:G16 — the exponent of an observed value lies in the window: `n ≥ 2` and `n^j < p < (q + 1)²` give `j ≤ q`. -/
theorem exp_le_horizon {n j q : Nat} (h2 : 2 ≤ n) (h : n ^ j < p) (hq2 : p < (q + 1) * (q + 1)) : j ≤ q :=
  match Nat.lt_or_ge q j with
  | .inr hle => hle
  | .inl hlt => by
    have h2j : 2 ^ (q + 1) ≤ n ^ j :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) hlt) (Nat.pow_le_pow_left h2 j)
    have hp : 2 ^ (q + 1) < (q + 1) * (q + 1) := Nat.lt_trans (Nat.lt_of_le_of_lt h2j h) hq2
    match q, hp with
    | 0, hp => exact absurd hp (by decide)
    | 1, hp => exact absurd hp (by decide)
    | 2, hp =>
      -- `2^3 = 8 ≤ n^j < p < 9`
      have h8 : 8 < p := Nat.lt_of_le_of_lt h2j h
      exact absurd (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h8) hq2) (by decide)
    | t + 3, hp => exact absurd (sq_le_two_pow t) (Nat.not_le_of_lt hp)

/-- 20:G16 (Definition 7.5) — the Subject observes a value at the label `n` through two labels of its window: `n` and the
exponent `j ≤ q`. -/
theorem observed_window {n q : Nat} (h2 : 2 ≤ n) (_hq1 : q * q < p) (hq2 : p < (q + 1) * (q + 1)) {v : Shell p} (h : Observed n v) :
    ∃ j, j ≤ q ∧ n ^ j < p ∧
      (v = ofNat (n ^ j) ∨ v = -ofNat (n ^ j) ∨ v * ofNat (n ^ j) = 1 ∨ v * ofNat (n ^ j) = -1) :=
  match h with
  | ⟨j, hj, hv⟩ => ⟨j, exp_le_horizon h2 hj hq2, hj, hv⟩

/-- 20:G17 (vii) — the cardinal modes of counts `κ` and `3κ` have different observed values exactly when a label `n` of the
window has `n^(2κ) = −1` and a power `a = n^j < p` with `j > 0` has `a² = −1`. The step from "not the same" to the label is the
finite search `cardinalWitnessDec`. -/
theorem cardinal_differ_iff (F : Frame p κ g) {q : Nat} (hq : q < p) (hq2 : p < (q + 1) * (q + 1)) :
    ¬ SameObserved p q κ (3 * κ) ↔ ∃ n, 2 ≤ n ∧ n ≤ q ∧ (ofNat n : Shell p) ^ (2 * κ) = -1 ∧
      ∃ j, 0 < j ∧ n ^ j < p ∧ (ofNat (n ^ j) : Shell p) * ofNat (n ^ j) = -1 := by
  constructor
  · intro hns
    match cardinalWitnessDec p q κ with
    | .isTrue ⟨n, hn, h2, hc, j, _, hj0, hj, ha⟩ => exact ⟨n, h2, Nat.le_of_lt_succ hn, hc, j, hj0, hj, ha⟩
    | .isFalse hw =>
      refine absurd ((cardinal_same_iff F hq).2 (fun n h2 hnq hc hex => ?_)) hns
      match hex with
      | ⟨j, hj0, hj, ha⟩ => exact hw ⟨n, Nat.lt_succ_of_le hnq, h2, hc, j, Nat.lt_succ_of_le (exp_le_horizon h2 hj hq2), hj0, hj, ha⟩
  · intro ⟨n, h2, hnq, hc, hex⟩ hs
    exact (cardinal_same_iff F hq).1 hs n h2 hnq hc hex

/-- 20:D19 (i) — the count in the step form is a count: every nonzero residue is `ℓ^k·g^r` with `k < p − 1` and `r < f`. -/
theorem label_place_steps_count (F : Frame p κ g) {ℓ : Shell p} (hℓ : ℓ ≠ 0) {d f : Nat} (hd0 : 0 < d)
    (hd : IsPrimitive ℓ d) (hdf : d * f = p - 1) (y : Shell p) (hy : y ≠ 0) :
    ∃ k r : Nat, k < p - 1 ∧ r < f ∧ y = ℓ ^ k * g ^ r :=
  match (label_place_steps F hℓ hd0 hd hdf).2.1 y hy with
  | ⟨k, r, hr, e⟩ => ⟨k % (p - 1), r, Nat.mod_lt k F.n_pos, hr, by
      rw [← pow_mod_of_pow_eq_one F.n_pos (unit_pow_card F hℓ) k]; exact e⟩

/-- 20:G23 (i) — the least common multiple `L` of the orders of the labels at which the mode of count `k` is observed, by its
defining property: every such label has `n^L = 1`, and every `m` with `n^m = 1` at all of them is a multiple of `L`. -/
def ObservedPeriod (p q k L : Nat) [Pos p] : Prop :=
  (∀ n, 2 ≤ n → n ≤ q → Observed n ((ofNat n : Shell p) ^ k) → (ofNat n : Shell p) ^ L = 1) ∧
    ∀ m, (∀ n, 2 ≤ n → n ≤ q → Observed n ((ofNat n : Shell p) ^ k) → (ofNat n : Shell p) ^ m = 1) →
      ∃ t, m = L * t

/-- 20:G23 (i) — the counts of one class agree modulo `L_S`: a mode of count `k' ≥ k` with the same observed values has
`k' = k + L_S·t`. -/
theorem class_agree_period (F : Frame p κ g) {q k k' L : Nat} (hq : q < p) (hkk : k ≤ k')
    (hs : SameObserved p q k k') (hL : ObservedPeriod p q k L) : ∃ t, k' = k + L * t :=
  match hL.2 (k' - k) (fun n h2 hnq ho => ((same_observed_iff F hq hkk).1 hs n h2 hnq).2 ho) with
  | ⟨t, ht⟩ => ⟨t, by rw [← ht, FRC.Nat.add_sub_of_le hkk]⟩

/-- 20:G23 (i) — the class lies within `L_S·⌊(p − 3)/L_S⌋` of its least count `a`: with `p − 3 = L·Q + R`, `R < L`, every count
`a ≤ k' ≤ p − 2` with the same observed values as `a ≥ 1` has `k' ≤ a + L·Q`. -/
theorem class_span (F : Frame p κ g) {q a k' L Q R : Nat} (hq : q < p) (hR : R < L) (hdiv : p - 3 = L * Q + R)
    (ha : 1 ≤ a) (hak : a ≤ k') (hk' : k' ≤ p - 2) (hs : SameObserved p q a k') (hL : ObservedPeriod p q a L) :
    k' ≤ a + L * Q :=
  match class_agree_period F hq hak hs hL with
  | ⟨t, ht⟩ => by
    rw [ht] at hk' ⊢
    exact Nat.add_le_add_left (progression_span hR hdiv ha hk') a

/-- 20:G23 (i) — the error of the zero label is at most `δ = ⌈L_S·⌊(p − 3)/L_S⌋/2⌉`: the estimate `a + δ` lies within `δ` of
every count of the class of its least count `a`. -/
theorem class_error (F : Frame p κ g) {q a L Q R e : Nat} (hq : q < p) (hR : R < L) (hdiv : p - 3 = L * Q + R)
    (he : L * Q ≤ e + e) (ha : 1 ≤ a) (hL : ObservedPeriod p q a L) :
    ∀ k', a ≤ k' → k' ≤ p - 2 → SameObserved p q a k' → Within (a + e) k' e := fun k' hak hk' hs =>
  ⟨by rw [Nat.add_assoc]; exact Nat.le_trans (class_span F hq hR hdiv ha hak hk' hs hL) (Nat.add_le_add_left he a),
    Nat.add_le_add_right hak e⟩

/-- 20:G23 (i) — the class is one mode when `L_S = p − 1`. -/
theorem class_single (F : Frame p κ g) {q a k' : Nat} (hq : q < p) (ha : 1 ≤ a) (hak : a ≤ k') (hk' : k' ≤ p - 2)
    (hs : SameObserved p q a k') (hL : ObservedPeriod p q a (p - 1)) : k' = a :=
  match class_agree_period F hq hak hs hL with
  | ⟨t, ht⟩ => by
    have h0 : t = 0 := progression_single ha (ht ▸ hk')
    rw [ht, h0, Nat.mul_zero, Nat.add_zero]

omit [Pos p] in
/-- 20:G23 (i) — two counts within `r` of each other have energies within `r` of each other. -/
theorem energy_within {U k k' r : Nat} (hk : k ≤ U) (hk' : k' ≤ U) (h : Within k k' r) :
    Within (energy U k) (energy U k') r := by
  match Nat.le_total k k' with
  | .inl hle =>
    have e : k' = k + (k' - k) := (FRC.Nat.add_sub_of_le hle).symm
    have ht : k' - k ≤ r := FRC.Nat.sub_le_of_le_add (by rw [Nat.add_comm]; exact h.1)
    have hl := energy_lipschitz (U := U) (k := k) (k' - k) (by rw [← e]; exact hk')
    rw [← e] at hl
    exact ⟨Nat.le_trans hl.1 (Nat.add_le_add_left ht _), Nat.le_trans hl.2 (Nat.add_le_add_left ht _)⟩
  | .inr hle =>
    have e : k = k' + (k - k') := (FRC.Nat.add_sub_of_le hle).symm
    have ht : k - k' ≤ r := FRC.Nat.sub_le_of_le_add (by rw [Nat.add_comm]; exact h.2)
    have hl := energy_lipschitz (U := U) (k := k') (k - k') (by rw [← e]; exact hk)
    rw [← e] at hl
    exact ⟨Nat.le_trans hl.2 (Nat.add_le_add_left ht _), Nat.le_trans hl.1 (Nat.add_le_add_left ht _)⟩

/-- 20:G23 (i) — the error of the energy is at most that of the zero label: if `k₁` has the least energy in the class of its
least count `a`, the estimate `energy(k₁) + δ` lies within `δ` of the energy of every count of the class. -/
theorem class_energy_error (F : Frame p κ g) {q a k₁ L Q R e : Nat} (hq : q < p) (hR : R < L)
    (hdiv : p - 3 = L * Q + R) (he : L * Q ≤ e + e) (ha : 1 ≤ a) (hL : ObservedPeriod p q a L)
    (hk₁ : a ≤ k₁ ∧ k₁ ≤ p - 2 ∧ SameObserved p q a k₁)
    (hmin : ∀ k', a ≤ k' → k' ≤ p - 2 → SameObserved p q a k' → energy (p - 1) k₁ ≤ energy (p - 1) k') :
    ∀ k', a ≤ k' → k' ≤ p - 2 → SameObserved p q a k' →
      Within (energy (p - 1) k₁ + e) (energy (p - 1) k') e := fun k' hak hk' hs => by
  have hp2 : p - 2 ≤ p - 1 := (Nat.sub_le (p - 1) 1 : p - 1 - 1 ≤ p - 1)
  have w1 := class_span F hq hR hdiv ha hak hk' hs hL
  have w2 := class_span F hq hR hdiv ha hk₁.1 hk₁.2.1 hk₁.2.2 hL
  have hw : Within k₁ k' (L * Q) :=
    ⟨Nat.le_trans w1 (Nat.le_trans (Nat.add_le_add_right hk₁.1 _) (Nat.le_refl _)),
      Nat.le_trans w2 (Nat.add_le_add_right hak _)⟩
  have hE := energy_within (U := p - 1) (Nat.le_trans hk₁.2.1 hp2) (Nat.le_trans hk' hp2) hw
  exact ⟨by rw [Nat.add_assoc]; exact Nat.le_trans hE.1 (Nat.add_le_add_left he _),
    Nat.add_le_add_right (hmin k' hak hk' hs) e⟩

/-- 20:G23 (ii) — the lower bound: if every label of the window has `n^L = 1` and `p − 3 = L·Q + R`, the counts `1` and
`1 + L·Q ≤ p − 2` have the same observed values, and no estimate lies within less than `δ = ⌈L·Q/2⌉` of both. -/
theorem period_error_ge {q L Q R e : Nat} (hL : ∀ n, 2 ≤ n → n ≤ q → (ofNat n : Shell p) ^ L = 1) (h3 : 3 ≤ p)
    (hdiv : p - 3 = L * Q + R) (he : e + e ≤ L * Q + 1) :
    SameObserved p q 1 (1 + L * Q) ∧ 1 + L * Q ≤ p - 2 ∧
      ∀ z r, r < e → ¬ (Within z 1 r ∧ Within z (1 + L * Q) r) := by
  refine ⟨period_same hL 1 Q, progression_top h3 hdiv, fun z r hr hw => ?_⟩
  -- the lower half of `error_closed_form` uses only `e + e ≤ s + 1`
  have h3' : 1 + L * Q ≤ z + r := hw.2.1
  have h4 : z ≤ 1 + r := hw.1.2
  have h5 : 1 + L * Q ≤ 1 + (r + r) := by
    rw [← Nat.add_assoc]; exact Nat.le_trans h3' (Nat.add_le_add_right h4 r)
  have h6 : L * Q ≤ r + r := FRC.Nat.le_of_add_le_add_left h5
  have h7 : (r + 1) + (r + 1) ≤ (r + r) + 1 :=
    Nat.le_trans (Nat.add_le_add hr hr) (Nat.le_trans he (Nat.add_le_add_right h6 1))
  have h8 : (r + 1) + r ≤ r + r := Nat.le_of_succ_le_succ h7
  rw [Nat.succ_add] at h8
  exact Nat.not_succ_le_self (r + r) h8

omit [Pos p] in
/-- `X + X ≤ c + c + 1` gives `X ≤ c`. -/
theorem le_of_double_le {X c : Nat} (h : X + X ≤ c + c + 1) : X ≤ c :=
  match Nat.lt_or_ge c X with
  | .inl hlt => by
    have h1 : (c + 1) + (c + 1) ≤ X + X := Nat.add_le_add hlt hlt
    have h2 : (c + 1) + (c + 1) ≤ c + c + 1 := Nat.le_trans h1 h
    have h3 : (c + 1) + c ≤ c + c := Nat.le_of_succ_le_succ h2
    rw [Nat.succ_add] at h3
    exact absurd h3 (Nat.not_succ_le_self (c + c))
  | .inr hge => hge

/-- A mode with no observed value is not the centre mode, and its count lies on one side of `2κ`. -/
theorem unobserved_side (F : Frame p κ g) {q M k : Nat} (hq2 : 2 ≤ q) (hM : 2 ^ M < p) (hk : k ≤ p - 1)
    (hb : Unobserved p q k) : k < 2 * κ ∨ 2 * κ < k :=
  match (unobserved_confined F hq2 hM hk hb).2.2 with
  | .inl h => .inl (Nat.lt_of_le_of_lt (Nat.le_add_right k M) h)
  | .inr h => .inr (Nat.lt_of_le_of_lt (Nat.le_add_right (2 * κ) M) h)

/-- 20:G23 (iii) — the error of the zero label of the modes with no observed value. If `k₀` is their least count, `δ = 2κ − k₀`
has `k₀ + δ = 2κ`; the estimate `2κ` lies within `δ` of every such count; no estimate lies within less than `δ` of both `k₀`
and `p − 1 − k₀`, both such counts; and `δ ≤ 2κ − 1 − M`, with equality exactly when `k₀ = M + 1`. -/
theorem unobserved_zero_error (F : Frame p κ g) {q M k₀ : Nat} (hq2 : 2 ≤ q) (hq : q < p) (hM : 2 ^ M < p)
    (hk₀ : k₀ ≤ p - 1) (hb₀ : Unobserved p q k₀) (hmin : ∀ k, k ≤ p - 1 → Unobserved p q k → k₀ ≤ k) :
    k₀ + (2 * κ - k₀) = 2 * κ ∧
      (∀ k, k ≤ p - 1 → Unobserved p q k → Within (2 * κ) k (2 * κ - k₀)) ∧
      (∀ z r, r < 2 * κ - k₀ → ¬ (Within z k₀ r ∧ Within z (p - 1 - k₀) r)) ∧
      (2 * κ - k₀) + M + 1 ≤ 2 * κ ∧ ((2 * κ - k₀) + M + 1 = 2 * κ ↔ k₀ = M + 1) := by
  have h4 : p - 1 = 2 * κ + 2 * κ := by rw [F.n_eq, ← Nat.add_mul]
  have hspan := unobserved_span F hq hk₀ hb₀ hmin
  have hle0 : k₀ ≤ p - 1 - k₀ := hmin (p - 1 - k₀) (Nat.sub_le (p - 1) k₀) hspan.1
  have hk2 : k₀ ≤ 2 * κ := by
    have hkk : k₀ + k₀ ≤ 2 * κ + 2 * κ := by
      rw [← h4]; have := Nat.add_le_add_right hle0 k₀; rw [FRC.Nat.sub_add_cancel hk₀] at this; exact this
    exact le_of_double_le (Nat.le_trans hkk (Nat.le_succ _))
  have he : k₀ + (2 * κ - k₀) = 2 * κ := FRC.Nat.add_sub_of_le hk2
  have htop : p - 1 - k₀ = k₀ + ((2 * κ - k₀) + (2 * κ - k₀)) := by
    have e1 : p - 1 = k₀ + ((2 * κ - k₀) + (2 * κ - k₀)) + k₀ := by
      rw [h4]
      calc 2 * κ + 2 * κ = (k₀ + (2 * κ - k₀)) + (k₀ + (2 * κ - k₀)) := by rw [he]
        _ = k₀ + ((2 * κ - k₀) + (2 * κ - k₀)) + k₀ := by
          rw [Nat.add_assoc, Nat.add_comm k₀ (2 * κ - k₀), ← Nat.add_assoc (2 * κ - k₀), ← Nat.add_assoc]
    rw [e1, FRC.Nat.add_sub_cancel]
  have hM0 : M < k₀ := (unobserved_confined F hq2 hM hk₀ hb₀).1
  refine ⟨he, fun k hk hb => ⟨?_, ?_⟩, fun z r hr hw => ?_, ?_, ?_⟩
  · have h1 := hspan.2 k hk hb
    rw [htop] at h1
    have e2 : k₀ + ((2 * κ - k₀) + (2 * κ - k₀)) = 2 * κ + (2 * κ - k₀) := by rw [← Nat.add_assoc, he]
    exact e2 ▸ h1
  · calc 2 * κ = k₀ + (2 * κ - k₀) := he.symm
      _ ≤ k + (2 * κ - k₀) := Nat.add_le_add_right (hmin k hk hb) _
  · rw [htop] at hw
    exact (error_closed_form (a := k₀) (s := (2 * κ - k₀) + (2 * κ - k₀)) (e := 2 * κ - k₀)
      (Nat.le_refl _) (Nat.le_succ _)).2 z r hr hw
  · rw [Nat.add_assoc]
    calc (2 * κ - k₀) + (M + 1) ≤ (2 * κ - k₀) + k₀ := Nat.add_le_add_left hM0 _
      _ = 2 * κ := by rw [Nat.add_comm]; exact he
  · constructor
    · intro h
      have h' : (2 * κ - k₀) + (M + 1) = (2 * κ - k₀) + k₀ := by
        rw [← Nat.add_assoc, h, Nat.add_comm (2 * κ - k₀) k₀, he]
      exact (FRC.Nat.add_left_cancel h').symm
    · intro h
      rw [Nat.add_assoc, ← h, Nat.add_comm]; exact he

/-- 20:G23 (iii) — the error of the energy of the modes with no observed value. With `k₀` their least count and `k₁` their
largest count below `2κ`, every such mode has its energy in `k₀ … k₁`, both values attained; `M + 1 ≤ k₀` and
`k₁ + M + 1 ≤ 2κ`; so every `δ` with `δ + δ ≤ (k₁ − k₀) + 1`, the error `⌈(k₁ − k₀)/2⌉` included, has `δ + M + 1 ≤ κ`. -/
theorem unobserved_energy_error (F : Frame p κ g) {q M k₀ k₁ : Nat} (hq2 : 2 ≤ q) (hq : q < p) (hM : 2 ^ M < p)
    (hk₀ : k₀ ≤ p - 1) (hb₀ : Unobserved p q k₀) (hmin : ∀ k, k ≤ p - 1 → Unobserved p q k → k₀ ≤ k)
    (hk₁ : k₁ < 2 * κ) (hb₁ : Unobserved p q k₁) (hmax : ∀ k, k < 2 * κ → Unobserved p q k → k ≤ k₁) :
    (∀ k, k ≤ p - 1 → Unobserved p q k → k₀ ≤ energy (p - 1) k ∧ energy (p - 1) k ≤ k₁) ∧
      energy (p - 1) k₀ = k₀ ∧ energy (p - 1) k₁ = k₁ ∧ M + 1 ≤ k₀ ∧ k₁ + M + 1 ≤ 2 * κ ∧
      ∀ e, e + e ≤ (k₁ - k₀) + 1 → e + M + 1 ≤ κ := by
  have h4 : p - 1 = 2 * κ + 2 * κ := by rw [F.n_eq, ← Nat.add_mul]
  -- a count below `2κ` is its own energy
  have hlow : ∀ k, k < 2 * κ → energy (p - 1) k = k := fun k hk => by
    apply energy_of_le
    apply FRC.Nat.le_sub_of_add_le
    rw [h4]; exact Nat.add_le_add (Nat.le_of_lt hk) (Nat.le_of_lt hk)
  have hk₁p : k₁ ≤ p - 1 := by rw [h4]; exact Nat.le_trans (Nat.le_of_lt hk₁) (Nat.le_add_right _ _)
  have hM0 : M < k₀ := (unobserved_confined F hq2 hM hk₀ hb₀).1
  have hk₀2 : k₀ < 2 * κ := Nat.lt_of_le_of_lt (hmin k₁ hk₁p hb₁) hk₁
  have hM1 : k₁ + M < 2 * κ := match (unobserved_confined F hq2 hM hk₁p hb₁).2.2 with
    | .inl h => h
    | .inr h => absurd (Nat.lt_of_le_of_lt (Nat.le_add_right (2 * κ) M) h) (Nat.lt_asymm hk₁)
  refine ⟨fun k hk hb => ?_, hlow k₀ hk₀2, hlow k₁ hk₁, hM0, hM1, fun e he => ?_⟩
  · match unobserved_side F hq2 hM hk hb with
    | .inl hlt => rw [hlow k hlt]; exact ⟨hmin k hk hb, hmax k hlt hb⟩
    | .inr hgt =>
      have hc : p - 1 - k < 2 * κ := by
        match Nat.lt_or_ge (p - 1 - k) (2 * κ) with
        | .inl h => exact h
        | .inr h =>
          have h1 : 2 * κ + k ≤ p - 1 := by
            have := Nat.add_le_add_right h k; rw [FRC.Nat.sub_add_cancel hk] at this; exact this
          rw [h4] at h1
          exact absurd (FRC.Nat.le_of_add_le_add_left h1) (Nat.not_le_of_lt hgt)
      have hnot : ¬ k ≤ p - 1 - k := fun h => Nat.lt_asymm hgt (Nat.lt_of_le_of_lt h hc)
      have hbc := (unobserved_conjugate F hq hk).1 hb
      rw [energy_of_not_le hnot]
      exact ⟨hmin _ (Nat.sub_le _ _) hbc, hmax _ hc hbc⟩
  · have hs : k₁ - k₀ + (M + 1) + (M + 1) ≤ 2 * κ := by
      have h1 : k₁ - k₀ + k₀ = k₁ := FRC.Nat.sub_add_cancel (hmin k₁ hk₁p hb₁)
      have h2 : k₁ - k₀ + (M + 1) ≤ k₁ :=
        calc k₁ - k₀ + (M + 1) ≤ k₁ - k₀ + k₀ := Nat.add_le_add_left hM0 _
          _ = k₁ := h1
      have h3 : k₁ + (M + 1) ≤ 2 * κ := hM1
      exact Nat.le_trans (Nat.add_le_add_right h2 _) h3
    have h5 : (e + (M + 1)) + (e + (M + 1)) ≤ κ + κ + 1 := by
      have e2 : 2 * κ = κ + κ := Nat.two_mul κ
      calc (e + (M + 1)) + (e + (M + 1)) = (e + e) + (M + 1) + (M + 1) := by
            rw [FRC.Nat.add_add_add_comm, ← Nat.add_assoc]
        _ ≤ (k₁ - k₀ + 1) + (M + 1) + (M + 1) := Nat.add_le_add_right (Nat.add_le_add_right he _) _
        _ = (k₁ - k₀ + (M + 1) + (M + 1)) + 1 := by
            rw [Nat.add_right_comm (k₁ - k₀) 1 (M + 1), Nat.add_right_comm (k₁ - k₀ + (M + 1)) 1 (M + 1)]
        _ ≤ 2 * κ + 1 := Nat.add_le_add_right hs 1
        _ = κ + κ + 1 := by rw [e2]
    rw [Nat.add_assoc]; exact le_of_double_le h5

/-- 20:G23 (iv) — the modes within `M` of `0`, `2κ` or `p − 1`: their energy is at most `M` or at least `2κ − M`, and their
zero `k + 1` lies within `M` of the unit `1`, of the origin `p`, or of the centre `2κ + 1`. -/
theorem near_energy_zero (F : Frame p κ g) {M k : Nat} (hk : k ≤ p - 1) :
    (k ≤ M → energy (p - 1) k ≤ M ∧ Within (k + 1) 1 M) ∧
      (p - 1 - k ≤ M → energy (p - 1) k ≤ M ∧ Within (k + 1) p M) ∧
      (k ≤ 2 * κ + M → 2 * κ ≤ k + M → 2 * κ ≤ energy (p - 1) k + M ∧ Within (k + 1) (2 * κ + 1) M) := by
  have h4 : p - 1 = 2 * κ + 2 * κ := by rw [F.n_eq, ← Nat.add_mul]
  have hp : p - 1 + 1 = p := FRC.Nat.sub_add_cancel (Nat.le_of_lt F.one_lt_p)
  have hE : ∀ k, energy (p - 1) k ≤ k ∧ energy (p - 1) k ≤ p - 1 - k := fun k => by
    match Nat.decLe k (p - 1 - k) with
    | .isTrue h => rw [energy_of_le h]; exact ⟨Nat.le_refl _, h⟩
    | .isFalse h => rw [energy_of_not_le h]; exact ⟨Nat.le_of_lt (Nat.gt_of_not_le h), Nat.le_refl _⟩
  have hge : ∀ k, (∀ m, m ≤ k → m ≤ p - 1 - k → m ≤ energy (p - 1) k) := fun k m h1 h2 => by
    match Nat.decLe k (p - 1 - k) with
    | .isTrue h => rw [energy_of_le h]; exact h1
    | .isFalse h => rw [energy_of_not_le h]; exact h2
  refine ⟨fun h => ⟨Nat.le_trans (hE k).1 h, ⟨Nat.le_trans (Nat.le_add_left 1 k) (Nat.le_add_right _ M),
      by rw [Nat.add_comm 1 M]; exact Nat.add_le_add_right h 1⟩⟩,
    fun h => ⟨Nat.le_trans (hE k).2 h, ⟨?_, ?_⟩⟩, fun h1 h2 => ⟨?_, ⟨?_, ?_⟩⟩⟩
  · -- `p ≤ k + 1 + M`
    have : p - 1 ≤ k + M := by
      have := Nat.add_le_add_right h k; rw [FRC.Nat.sub_add_cancel hk, Nat.add_comm M k] at this; exact this
    rw [← hp, Nat.add_right_comm]; exact Nat.add_le_add_right this 1
  · rw [← hp]; exact Nat.le_trans (Nat.add_le_add_right hk 1) (Nat.le_add_right _ M)
  · -- the energy is at least `2κ − M`
    match Nat.lt_or_ge (2 * κ) M with
    | .inl hlt => exact Nat.le_trans (Nat.le_of_lt hlt) (Nat.le_add_left M _)
    | .inr hge' =>
      have hm : 2 * κ - M ≤ k := FRC.Nat.sub_le_of_le_add h2
      have hm' : 2 * κ - M ≤ p - 1 - k := by
        apply FRC.Nat.le_sub_of_add_le
        have h3 : 2 * κ - M + (2 * κ + M) = p - 1 := by
          rw [h4, Nat.add_comm (2 * κ) M, ← Nat.add_assoc, FRC.Nat.sub_add_cancel hge']
        rw [← h3]; exact Nat.add_le_add_left h1 _
      have := hge k (2 * κ - M) hm hm'
      have h5 := Nat.add_le_add_right this M
      rw [FRC.Nat.sub_add_cancel hge'] at h5; exact h5
  · rw [Nat.add_right_comm]; exact Nat.add_le_add_right h2 1
  · rw [Nat.add_right_comm]; exact Nat.add_le_add_right h1 1

omit [Pos p] in
/-- 20:G23 (i) — the error of the energy is at most the error of the zero label. Let a class `K` have its counts in `a … b`,
`b ≤ U`, and let `k₁ ∈ K` have the least energy. For every `δ` with `b − a ≤ 2δ`, the error `⌈(b − a)/2⌉` of the zero label
included, the estimate `energy(k₁) + δ` lies within `δ` of the energy of every count of `K`. -/
theorem energy_error_le_count_error {U a b k₁ e : Nat} (K : Nat → Prop) (hK : ∀ k, K k → a ≤ k ∧ k ≤ b) (hb : b ≤ U)
    (hk₁ : K k₁) (hmin : ∀ k, K k → energy U k₁ ≤ energy U k) (he : b - a ≤ e + e) :
    ∀ k, K k → Within (energy U k₁ + e) (energy U k) e := fun k hk => by
  have h1 := hK k₁ hk₁
  have h2 := hK k hk
  have hab : a ≤ b := Nat.le_trans h1.1 h1.2
  have hspan : b ≤ a + (b - a) := Nat.le_of_eq (FRC.Nat.add_sub_of_le hab).symm
  have hw : Within k₁ k (b - a) :=
    ⟨Nat.le_trans h2.2 (Nat.le_trans hspan (Nat.add_le_add_right h1.1 _)),
      Nat.le_trans h1.2 (Nat.le_trans hspan (Nat.add_le_add_right h2.1 _))⟩
  have hE := energy_within (U := U) (Nat.le_trans h1.2 hb) (Nat.le_trans h2.2 hb) hw
  exact ⟨by rw [Nat.add_assoc]; exact Nat.le_trans hE.1 (Nat.add_le_add_left he _),
    Nat.add_le_add_right (hmin k hk) e⟩

/-- 20:G23 (iii) — the exact error of the energy of the modes with no observed value. With `k₀` their least count and `k₁`
their largest count below `2κ`: `k₀ + k₁ = 2κ`; the estimate `κ` lies within `κ − k₀` of the energy of every such mode; no
estimate lies within less than `κ − k₀` of both `k₀` and `k₁`, both such energies; and `κ − k₀ ≤ κ − 1 − M`, with equality
exactly when `k₀ = M + 1`. -/
theorem unobserved_energy_exact (F : Frame p κ g) {q M k₀ k₁ : Nat} (hq2 : 2 ≤ q) (hq : q < p) (hM : 2 ^ M < p)
    (hk₀ : k₀ ≤ p - 1) (hb₀ : Unobserved p q k₀) (hmin : ∀ k, k ≤ p - 1 → Unobserved p q k → k₀ ≤ k)
    (hk₁ : k₁ < 2 * κ) (hb₁ : Unobserved p q k₁) (hmax : ∀ k, k < 2 * κ → Unobserved p q k → k ≤ k₁) :
    k₀ + k₁ = 2 * κ ∧
      (∀ k, k ≤ p - 1 → Unobserved p q k → Within κ (energy (p - 1) k) (κ - k₀)) ∧
      (∀ z r, r < κ - k₀ → ¬ (Within z k₀ r ∧ Within z k₁ r)) ∧
      (κ - k₀) + M + 1 ≤ κ ∧ ((κ - k₀) + M + 1 = κ ↔ k₀ = M + 1) := by
  have h4 : p - 1 = 2 * κ + 2 * κ := by rw [F.n_eq, ← Nat.add_mul]
  have hk₁p : k₁ ≤ p - 1 := by rw [h4]; exact Nat.le_trans (Nat.le_of_lt hk₁) (Nat.le_add_right _ _)
  have h01 : k₀ ≤ k₁ := hmin k₁ hk₁p hb₁
  have hM0 : M < k₀ := (unobserved_confined F hq2 hM hk₀ hb₀).1
  have hk₀2 : k₀ ≤ 2 * κ := Nat.le_of_lt (Nat.lt_of_le_of_lt h01 hk₁)
  -- the reflection of `k₀` is at most `k₁`, and the reflection of `k₁` at least `k₀`
  have hr0 : 2 * κ - k₀ ≤ k₁ := by
    apply hmax _ _ (unobserved_reflect F hq hk₀2 hb₀)
    have hpos : 0 < k₀ := Nat.lt_of_le_of_lt (Nat.zero_le M) hM0
    exact FRC.Nat.sub_lt_of_lt_add (Nat.lt_add_of_pos_left hpos) hk₀2
  have hr1 : k₀ ≤ 2 * κ - k₁ := by
    apply hmin _ _ (unobserved_reflect F hq (Nat.le_of_lt hk₁) hb₁)
    rw [h4]; exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)
  have hsum : k₀ + k₁ = 2 * κ := by
    apply Nat.le_antisymm
    · have := Nat.add_le_add_right hr1 k₁
      rw [FRC.Nat.sub_add_cancel (Nat.le_of_lt hk₁)] at this; exact this
    · have := Nat.add_le_add_left hr0 k₀
      rw [FRC.Nat.add_sub_of_le hk₀2] at this; exact this
  have e2 : 2 * κ = κ + κ := Nat.two_mul κ
  have hkk : k₀ ≤ κ := by
    have : k₀ + k₀ ≤ κ + κ := by rw [← e2, ← hsum]; exact Nat.add_le_add_left h01 k₀
    exact le_of_double_le (Nat.le_trans this (Nat.le_succ _))
  have he : k₀ + (κ - k₀) = κ := FRC.Nat.add_sub_of_le hkk
  have htop : k₁ = k₀ + ((κ - k₀) + (κ - k₀)) := by
    have e3 : k₀ + k₁ = k₀ + ((κ - k₀) + (κ - k₀)) + k₀ := by
      rw [hsum, e2]
      calc κ + κ = (k₀ + (κ - k₀)) + (k₀ + (κ - k₀)) := by rw [he]
        _ = k₀ + ((κ - k₀) + (κ - k₀)) + k₀ := by
          rw [Nat.add_assoc, Nat.add_comm k₀ (κ - k₀), ← Nat.add_assoc (κ - k₀), ← Nat.add_assoc]
    rw [Nat.add_comm k₀ k₁] at e3
    exact FRC.Nat.add_right_cancel e3
  have hrange := (unobserved_energy_error F hq2 hq hM hk₀ hb₀ hmin hk₁ hb₁ hmax).1
  refine ⟨hsum, fun k hk hb => ⟨?_, ?_⟩, fun z r hr hw => ?_, ?_, ?_⟩
  · have h1 := (hrange k hk hb).2
    rw [htop] at h1
    have e5 : k₀ + ((κ - k₀) + (κ - k₀)) = κ + (κ - k₀) := by rw [← Nat.add_assoc, he]
    exact e5 ▸ h1
  · calc κ = k₀ + (κ - k₀) := he.symm
      _ ≤ energy (p - 1) k + (κ - k₀) := Nat.add_le_add_right (hrange k hk hb).1 _
  · rw [htop] at hw
    exact (error_closed_form (a := k₀) (s := (κ - k₀) + (κ - k₀)) (e := κ - k₀)
      (Nat.le_refl _) (Nat.le_succ _)).2 z r hr hw
  · rw [Nat.add_assoc]
    calc (κ - k₀) + (M + 1) ≤ (κ - k₀) + k₀ := Nat.add_le_add_left hM0 _
      _ = κ := by rw [Nat.add_comm]; exact he
  · constructor
    · intro h
      have h' : (κ - k₀) + (M + 1) = (κ - k₀) + k₀ := by
        rw [← Nat.add_assoc, h, Nat.add_comm (κ - k₀) k₀, he]
      exact (FRC.Nat.add_left_cancel h').symm
    · intro h
      rw [Nat.add_assoc, ← h, Nat.add_comm]; exact he

/-! ## The labels of the window generate the cycle (20:G23 (ii)) -/

/-- 20:G23 (ii) — the labels of the window generate the cycle. With `q² < p < (q + 1)²`, a common period `L` of the labels
`2, …, q` is a multiple of `p − 1`. Every nonzero residue `r` is `a = r·b` or `a = −r·b` for two labels `0 < a, b ≤ q`
(Thue, 20:G17), so `r^L = 1` or `(−1)^L·r^L = 1`. For the quarter-turn `i`, `i² = −1` gives `(−1)^L = 1`, so `g^L = 1`
for the generator, and `p − 1`, the order of `g`, divides `L`. -/
theorem window_period_cycle (F : Frame p κ g) {q L : Nat} (hq1 : q * q < p) (hq2 : p < (q + 1) * (q + 1))
    (h : ∀ n, 2 ≤ n → n ≤ q → (ofNat n : Shell p) ^ L = 1) : ∃ t, L = (p - 1) * t := by
  have lab : ∀ a, 0 < a → a ≤ q → (ofNat a : Shell p) ^ L = 1 := fun a ha haq =>
    match Nat.lt_or_ge a 2 with
    | .inl h1 => by
      have e : a = 1 := Nat.le_antisymm (Nat.le_of_lt_succ h1) ha
      rw [e]; exact one_pow L
    | .inr h2 => h a h2 haq
  have step : ∀ r : Shell p, r ≠ 0 → r ^ L = 1 ∨ (-1 : Shell p) ^ L * r ^ L = 1 := fun r hr =>
    match thue_ne_zero F hq1 hq2 hr with
    | ⟨a, b, ha, haq, hb, hbq, e⟩ =>
      have hb1 := lab b hb hbq
      have ha1 := lab a ha haq
      match e with
      | .inl e1 => Or.inl (calc r ^ L = r ^ L * (ofNat b : Shell p) ^ L := by rw [hb1, mul_one]
          _ = (r * ofNat b) ^ L := (mul_pow r _ L).symm
          _ = (ofNat a : Shell p) ^ L := by rw [← e1]
          _ = 1 := ha1)
      | .inr e2 => Or.inr (calc (-1 : Shell p) ^ L * r ^ L = (-1 : Shell p) ^ L * r ^ L * (ofNat b : Shell p) ^ L := by rw [hb1, mul_one]
          _ = ((-1 : Shell p) * (r * ofNat b)) ^ L := by rw [mul_pow, mul_pow, mul_assoc]
          _ = (ofNat a : Shell p) ^ L := by rw [neg_one_mul, ← e2]
          _ = 1 := ha1)
  have sq : (-1 : Shell p) ^ L = quarterTurn g κ ^ L * quarterTurn g κ ^ L := by
    rw [← mul_pow, quarter_turn_sq F]
  have h2 : (-1 : Shell p) ^ L * (-1 : Shell p) ^ L = 1 := by rw [← mul_pow, neg_mul_neg, mul_one, one_pow]
  have hm1 : (-1 : Shell p) ^ L = 1 :=
    match step _ (quarter_turn_ne_zero F) with
    | .inl e => by rw [sq, e, mul_one]
    | .inr e =>
      have hiL : quarterTurn g κ ^ L = (-1 : Shell p) ^ L :=
        calc quarterTurn g κ ^ L = ((-1 : Shell p) ^ L * (-1 : Shell p) ^ L) * quarterTurn g κ ^ L := by rw [h2, one_mul]
          _ = (-1 : Shell p) ^ L * ((-1 : Shell p) ^ L * quarterTurn g κ ^ L) := by rw [mul_assoc]
          _ = (-1 : Shell p) ^ L := by rw [e, mul_one]
      by rw [sq, hiL, h2]
  have hg : g ^ L = 1 :=
    match step g (F.g_ne_zero) with
    | .inl e => e
    | .inr e => by rw [hm1, one_mul] at e; exact e
  have hp1 : 0 < p - 1 := F.n_pos
  have hmod := (pow_eq_one_iff_mod hp1 F.prim L).1 hg
  exact match FRC.Nat.mod_spec (p - 1) hp1 L with
    | ⟨t, ht⟩ => ⟨t, by rw [hmod, Nat.add_zero] at ht; exact ht⟩

/-- 20:G23 (ii) — `L_W = p − 1`: `p − 1` is a period of the labels `2, …, q` of the window, and every period of them is a
multiple of `p − 1`. -/
theorem window_lcm_cycle (F : Frame p κ g) {q : Nat} (hq1 : q * q < p) (hq2 : p < (q + 1) * (q + 1)) :
    (∀ n, 2 ≤ n → n ≤ q → (ofNat n : Shell p) ^ (p - 1) = 1) ∧
      ∀ L, (∀ n, 2 ≤ n → n ≤ q → (ofNat n : Shell p) ^ L = 1) → ∃ t, L = (p - 1) * t :=
  have hqq : q ≤ q * q := match q with
    | 0 => Nat.le_refl 0
    | m + 1 => Nat.le_mul_of_pos_left (m + 1) (Nat.succ_pos m)
  ⟨fun n h2 hnq => unit_pow_card F (label_ne_zero (Nat.lt_of_lt_of_le (by decide) h2)
      (Nat.lt_of_le_of_lt hnq (Nat.lt_of_le_of_lt hqq hq1))),
   fun _ hL => window_period_cycle F hq1 hq2 hL⟩

/-- 20:G23 (ii) — a second mode enters a class only through a label at which the Subject observes no value: if the mode of
count `k` has an observed value at every label `2, …, q` of the window, the only nonconstant mode of count `k' ≥ k` with the
same observed values is the mode itself. -/
theorem class_window_single (F : Frame p κ g) {q k k' : Nat} (hq1 : q * q < p) (hq2 : p < (q + 1) * (q + 1))
    (hkk : k ≤ k') (hk' : k' ≤ p - 2) (hs : SameObserved p q k k')
    (hall : ∀ n, 2 ≤ n → n ≤ q → Observed n ((ofNat n : Shell p) ^ k)) : k' = k := by
  have hqq : q ≤ q * q := match q with
    | 0 => Nat.le_refl 0
    | m + 1 => Nat.le_mul_of_pos_left (m + 1) (Nat.succ_pos m)
  have hq : q < p := Nat.lt_of_le_of_lt hqq hq1
  have hper : ∀ n, 2 ≤ n → n ≤ q → (ofNat n : Shell p) ^ (k' - k) = 1 := fun n h2 hnq =>
    (((same_observed_iff F hq hkk).1 hs n h2 hnq).2 (hall n h2 hnq))
  have hlt : k' - k < p - 1 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le k' k) hk')
      (by rw [← p_sub_two_succ F]; exact Nat.lt_succ_self _)
  match window_period_cycle F hq1 hq2 hper with
  | ⟨0, ht⟩ =>
    rw [Nat.mul_zero] at ht
    calc k' = k + (k' - k) := (FRC.Nat.add_sub_of_le hkk).symm
      _ = k := by rw [ht, Nat.add_zero]
  | ⟨t + 1, ht⟩ =>
    have hge : p - 1 ≤ k' - k := by rw [ht, Nat.mul_succ]; exact Nat.le_add_left _ _
    exact absurd hlt (Nat.not_lt_of_le hge)

end determine20261219

end FRC.Horizon
