import FrcCore.Theme.Determine
import FrcCore.Theme.Vectors
import FrcCore.Theme.Circle
import FrcCore.Theme.Primes

/-!
# FrcCore.Theme.Clauses — the remaining clauses of the theorem rows of 20-rh (19 December 2026)

The clauses that the clause-by-clause audit of the theorem rows found without a Lean statement: the zero slot at every multiple
of `p − 1` (B4); every operator with the modes as its eigenvectors is self-adjoint for `[v, w]` (G15); the constant mode's
frequency has no opposite (G5 (ii)); one zero for each nonconstant mode (G6 (ii), F7 (i)); the centre mode is the one
self-conjugate nonconstant mode (G7 (i)); the energies of the zeros at the labels of the window (G17 (v)); the reflected
pairing vanishes exactly below the centre (G20 (iv)); the order of a label exceeds the exponents of its powers below `p`
(D19 (ii)); the zero hypothesis alone gives `a + c = 1` (G22 (v)); the sums of the dilations on every vector (G21 (iii)). No
axioms.
-/

namespace FRC.Horizon

open FRC.Shell FRC.Shell.Frame

variable {p : Nat} [Pos p] {κ : Nat} {g : Shell p}

section clauses20261219

/-- 20:B4 — the zero slot at every multiple of `p − 1`: `Z_p(m(p − 1)) = Σ_{x≠0} x^(m(p−1)) = −1` for `m < p`, the count `0`
included. -/
theorem zero_slot_multiple (F : Frame p κ g) (m : Nat) (_hm : m < p) :
    sumRange (fun l => (ofNat (l + 1) : Shell p) ^ (m * (p - 1))) (p - 1) = -1 := by
  have e : ∀ l, l < p - 1 → (ofNat (l + 1) : Shell p) ^ (m * (p - 1)) = 1 := fun l hl => by
    have hl1 : l + 1 < p := Nat.lt_of_lt_of_le (Nat.succ_lt_succ hl) (Nat.le_of_eq (p_sub_one_succ F))
    rw [Nat.mul_comm, pow_mul, unit_pow_card F (label_ne_zero (Nat.succ_pos l) hl1), one_pow]
  rw [sum_congr (p - 1) e, sum_const, mul_one]
  exact eq_neg_of_add_eq_zero count_top

/-- 20:G15 — every operator with the modes as its eigenvectors is self-adjoint for `[v, w] = Σ_{x≠0} v(x)w(x⁻¹)`: with `Λ`
acting on the mode coefficients by `c_k ↦ λ_k·c_k`, `[Λv, w] = [v, Λw]`. The drive (`λ_k = g^k`), `N + c` and the generator are
among them. -/
theorem eigen_selfadjoint_vector (F : Frame p κ g) (lam c d : Nat → Shell p) :
    pairing (modeVector (fun k => lam k * c k)) (invVector d)
      = pairing (modeVector c) (invVector (fun m => lam m * d m)) := by
  rw [inv_pairing_modes, inv_pairing_modes]
  apply sum_congr; intro k hk
  apply sum_congr; intro m hm
  have hmm : m + (p - 1 - m) = p - 1 := FRC.Nat.add_sub_of_le (Nat.le_of_lt hm)
  have hm0 : 0 < p - 1 - m := Nat.pos_of_ne_zero (fun e => by
    rw [e, Nat.add_zero] at hmm; rw [hmm] at hm; exact Nat.lt_irrefl _ hm)
  match Nat.decEq k m with
  | .isTrue e =>
    subst e
    exact RE.sound (look [lam k, c k, d k, gram p k (p - 1 - k)])
      (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3))
      (.mul (.mul (.var 1) (.mul (.var 0) (.var 2))) (.var 3)) (by decide +kernel)
  | .isFalse hne => rw [gram_conj_ne F hk hmm hm0 hne, mul_zero, mul_zero]

/-- 20:G5 (ii) — the frequency of the constant mode has no opposite among the frequencies: `γ_k + γ_0 = −i(k + 1) ≠ 0` for every
count `k < p − 1`. -/
theorem constant_frequency_no_opposite (F : Frame p κ g) {k : Nat} (hk : k < p - 1) :
    frequency g κ k + frequency g κ 0 ≠ 0 := fun h => by
  have e : frequency g κ k + frequency g κ 0
      = -(quarterTurn g κ) * ((ofNat k : Shell p) + ofNat 0 + 1) := by
    unfold frequency
    rw [← half_add_half F]
    exact RE.sound (look [quarterTurn g κ, ofNat k, ofNat 0, ofNat (2 * κ + 1)])
      (.add (.neg (.mul (.var 0) (.add (.var 1) (.var 3)))) (.neg (.mul (.var 0) (.add (.var 2) (.var 3)))))
      (.mul (.neg (.var 0)) (.add (.add (.var 1) (.var 2)) (.add (.var 3) (.var 3)))) (by decide +kernel)
  rw [e] at h
  have hi : -(quarterTurn g κ) ≠ 0 := fun h0 => quarter_turn_ne_zero F (by
    rw [← neg_neg (quarterTurn g κ), h0, neg_zero])
  match F.mul_eq_zero h with
  | .inl h0 => exact hi h0
  | .inr h0 =>
    have hk1 : k + 1 < p := Nat.lt_of_lt_of_le (Nat.succ_lt_succ hk) (Nat.le_of_eq (p_sub_one_succ F))
    have e2 : (ofNat k : Shell p) + ofNat 0 + 1 = ofNat (k + 1) := by
      rw [ofNat_add, Nat.add_zero]
      show (ofNat k : Shell p) + ofNat 1 = ofNat (k + 1)
      exact ofNat_add k 1
    rw [e2] at h0
    exact label_ne_zero (Nat.succ_pos k) hk1 h0

/-- 20:G6 (ii), 20:F7 (i) — one zero for each nonconstant mode: the zeros `k + 1` of distinct counts `k, k' < p − 1` are distinct
residues. -/
theorem zero_injective {k k' : Nat} (hk : k + 1 < p) (hk' : k' + 1 < p)
    (h : (ofNat (k + 1) : Shell p) = ofNat (k' + 1)) : k = k' := by
  have e := congrArg Shell.val h
  rw [val_ofNat, val_ofNat, FRC.Nat.mod_eq_of_lt hk, FRC.Nat.mod_eq_of_lt hk'] at e
  exact Nat.succ.inj e

omit [Pos p] in
/-- 20:G7 (i) — the centre mode is the one self-conjugate count: `k + k = 2κ + 2κ` gives `k = 2κ`. -/
theorem self_conjugate_count {k : Nat} (h : k + k = 2 * κ + 2 * κ) : k = 2 * κ :=
  match Nat.lt_or_ge k (2 * κ) with
  | .inl hlt => absurd h (Nat.ne_of_lt (Nat.add_lt_add hlt hlt))
  | .inr hge => match Nat.lt_or_ge (2 * κ) k with
    | .inl hlt => absurd h (Nat.ne_of_gt (Nat.add_lt_add hlt hlt))
    | .inr hle => Nat.le_antisymm hle hge

/-- 20:G7 (i) — no nonconstant mode other than the centre mode is its own conjugate: `p − 1 − k = k` forces `k = 2κ`. -/
theorem self_conjugate_centre (F : Frame p κ g) {k : Nat} (hk : k ≤ p - 1) (h : p - 1 - k = k) : k = 2 * κ := by
  apply self_conjugate_count
  have e := FRC.Nat.sub_add_cancel hk
  rw [h, F.n_eq] at e
  rw [← Nat.add_mul]; exact e

/-- 20:G17 (v) — the zeros at the labels `2 ≤ n ≤ q` of the window and at their reflections have the energy `n − 1`, and
`q·(n − 1) < q² ≤ 2π`, with `q² < p`. -/
theorem window_zero_energy (F : Frame p κ g) {q n : Nat} (hq : q * q < p) (h2 : 2 ≤ n) (hnq : n ≤ q) :
    energy (p - 1) (n - 1) = n - 1 ∧ energy (p - 1) (p - 1 - (n - 1)) = n - 1 ∧
      q * (n - 1) < q * q ∧ q * q ≤ 2 * (2 * κ) := by
  have hqc : q < 2 * κ + 1 := centre_beyond_horizon F.cap hq
  have hn1 : n - 1 < 2 * κ := by
    have h1 : n - 1 < n := Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) h2) (by decide)
    exact Nat.lt_of_lt_of_le h1 (Nat.le_of_lt_succ (Nat.lt_of_le_of_lt hnq hqc))
  have h4 : p - 1 = 2 * κ + 2 * κ := by rw [F.n_eq, ← Nat.add_mul]
  have hE : energy (p - 1) (n - 1) = n - 1 := by
    apply energy_of_le
    apply FRC.Nat.le_sub_of_add_le
    rw [h4]; exact Nat.add_le_add (Nat.le_of_lt hn1) (Nat.le_of_lt hn1)
  have hnp : n - 1 ≤ p - 1 := by rw [h4]; exact Nat.le_trans (Nat.le_of_lt hn1) (Nat.le_add_right _ _)
  refine ⟨hE, by rw [energy_conjugate hnp, hE], ?_, ?_⟩
  · have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide) (Nat.le_trans h2 hnq)
    have h1 : n - 1 < q := Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) h2) (by decide)) hnq
    rw [Nat.mul_comm q (n - 1)]; exact FRC.Nat.mul_lt_mul_of_lt_of_pos h1 hq0
  · have h5 : q * q ≤ 4 * κ := by rw [F.cap] at hq; exact Nat.le_of_lt_succ hq
    rw [← Nat.mul_assoc]; exact h5

/-- 20:G20 (iv) — the reflected pairing of two nonconstant modes is `0` exactly when `ρ_k + ρ_m = k + m + 2` is below
`2(2κ + 1)`, the double of the centre: exactly when `k + m < p − 1`. -/
theorem reflected_zero_iff (F : Frame p κ g) {k m : Nat} (hk : 0 < k) (hk1 : k < p - 1) (hm : 0 < m)
    (hm1 : m < p - 1) : reflected p k m = 0 ↔ k + 1 + (m + 1) < 2 * (2 * κ + 1) := by
  have hc : 2 * (2 * κ + 1) = (p - 1) + 2 := by
    rw [F.n_eq, Nat.mul_add, ← Nat.mul_assoc]
  have hsum : k + 1 + (m + 1) = (k + m) + 2 := by
    rw [Nat.add_assoc, Nat.add_left_comm 1 m 1, ← Nat.add_assoc]
  rw [hc, hsum]
  constructor
  · intro h0
    match Nat.lt_or_ge (k + m) (p - 1) with
    | .inl hlt => exact Nat.add_lt_add_right hlt 2
    | .inr hge => exact absurd h0 (reflected_ne_zero F hk hk1 hm hm1 hge)
  · intro hlt
    exact reflected_zero F hk hm (Nat.lt_of_add_lt_add_right hlt)

/-- 20:D19 (ii) — the order of a label exceeds the exponents of its powers below `p`: if `ℓ ≥ 2`, `ℓ^J < p` and `ℓ` has order
`d`, then `J < d`. -/
theorem order_gt_exponent {ℓ J d : Nat} (hℓ : 2 ≤ ℓ) (hJ : ℓ ^ J < p) (hd0 : 0 < d)
    (hd : IsPrimitive (ofNat ℓ : Shell p) d) : J < d :=
  match Nat.lt_or_ge J d with
  | .inl h => h
  | .inr hge => by
    have hle : ℓ ^ d ≤ ℓ ^ J := Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) hℓ) hge
    have hlt : ℓ ^ d < p := Nat.lt_of_le_of_lt hle hJ
    have h1 : (ofNat (ℓ ^ d) : Shell p) = 1 := by rw [← label_pow]; exact hd.1
    have e := congrArg Shell.val h1
    rw [val_ofNat, FRC.Nat.mod_eq_of_lt hlt] at e
    have h2 : 2 ≤ ℓ ^ d := by
      match d, hd0 with
      | d + 1, _ =>
        rw [Nat.pow_succ]
        exact Nat.le_trans hℓ (Nat.le_mul_of_pos_left ℓ (Nat.pos_pow_of_pos d (Nat.lt_of_lt_of_le (by decide) hℓ)))
    have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_of_lt (Nat.lt_of_le_of_lt h2 hlt))
    have h3 : (1 : Shell p).val = 1 := by
      show 1 % p = 1
      exact FRC.Nat.mod_eq_of_lt hp1
    rw [h3] at e
    rw [e] at h2
    exact absurd h2 (by decide)

/-- 20:G22 (v) — the zero hypothesis alone gives the conjugate centre: if `a + i·γ^c_1 = 2` with `γ^c_k = −i(k + c)`, then
`a + c = 1`, that is `a = 1 − c`. -/
theorem zero_hypothesis_centre (F : Frame p κ g) (a c : Shell p)
    (hz : a + quarterTurn g κ * -(quarterTurn g κ * (ofNat 1 + c)) = ofNat (1 + 1)) : a + c = 1 := by
  have e1 : quarterTurn g κ * -(quarterTurn g κ * (ofNat 1 + c)) = (ofNat 1 : Shell p) + c := by
    rw [← mul_neg, ← mul_assoc, F.quarter_turn_sq, neg_one_mul, neg_neg]
  rw [e1] at hz
  have e2 : (ofNat (1 + 1) : Shell p) = ofNat 1 + 1 := ofNat_add 1 1 |>.symm
  rw [e2] at hz
  have h1 : (1 : Shell p) = ofNat 1 := rfl
  calc a + c = (a + (ofNat 1 + c)) + -(ofNat 1) := by
        rw [add_comm (ofNat 1 : Shell p) c, ← add_assoc, add_assoc, add_neg, add_zero]
    _ = (ofNat 1 + 1) + -(ofNat 1) := by rw [hz]
    _ = 1 := by rw [add_comm (ofNat 1 : Shell p) 1, add_assoc, add_neg, add_zero]

/-- 20:G12 (ii) — the reflection `ρ ↦ 1 − ρ` exchanges the zeros of conjugate counts on every shell, with no generator, the
Carrier's chart included: `(p − 1 − k) + 1 = 1 − (k + 1)`. -/
theorem zero_reflection (k : Nat) (hk : k ≤ p - 1) :
    (ofNat (p - 1 - k + 1) : Shell p) = 1 + -(ofNat (k + 1)) := by
  have hkk : k + (p - 1 - k) = p - 1 := FRC.Nat.add_sub_of_le hk
  have hK' : (ofNat (p - 1 - k) : Shell p) = -1 + -(ofNat k) := eq_add_neg_of_add_eq (count_pair_neg hkk)
  rw [count_succ, count_succ, hK']
  exact RE.sound (look [ofNat k])
    (.add (.add (.neg .one) (.neg (.var 0))) .one) (.add .one (.neg (.add (.var 0) .one))) (by decide +kernel)

/-- 20:G2 — on the modes the count operator is `x·d/dx`: `x·(k·x^(k−1)) = k·x^k` for `k ≥ 1`; and the function `x^(p−1)` is the
constant function `1` on the nonzero residues, of count `0`. -/
theorem count_is_x_ddx (F : Frame p κ g) {k : Nat} (hk : 0 < k) (x : Shell p) :
    x * (ofNat k * x ^ (k - 1)) = ofNat k * x ^ k ∧ (x ≠ 0 → x ^ (p - 1) = x ^ 0) := by
  refine ⟨?_, fun hx => by rw [unit_pow_card F hx, pow_zero]⟩
  have e : k = k - 1 + 1 := (FRC.Nat.sub_add_cancel hk).symm
  calc x * (ofNat k * x ^ (k - 1)) = ofNat k * (x ^ (k - 1) * x) := by rw [mul_left_comm, mul_comm x]
    _ = ofNat k * x ^ k := by rw [← pow_succ, ← e]

omit [Pos p] in
/-- `m ≤ m·m`. -/
theorem le_mul_self' : ∀ m : Nat, m ≤ m * m
  | 0 => Nat.le_refl 0
  | m + 1 => Nat.le_mul_of_pos_left (m + 1) (Nat.succ_pos m)

/-- A fourth root of unity is `±1` or `±i`. -/
theorem fourth_root (F : Frame p κ g) {y : Shell p} (h : y ^ 4 = 1) :
    y = 1 ∨ y = -1 ∨ y = quarterTurn g κ ∨ y = -(quarterTurn g κ) := by
  have h2 : (y * y) * (y * y) = 1 := by
    have e : y ^ 4 = (y * y) * (y * y) := by
      show ((((1 : Shell p) * y) * y) * y) * y = (y * y) * (y * y)
      rw [one_mul, mul_assoc (y * y) y y]
    rw [← e]; exact h
  match F.sq_eq_one h2 with
  | .inl e => match F.sq_eq_one e with
    | .inl e' => exact .inl e'
    | .inr e' => exact .inr (.inl e')
  | .inr e => match roots_neg_one F e F.quarter_turn_sq with
    | .inl e' => exact .inr (.inr (.inl e'))
    | .inr e' => exact .inr (.inr (.inr e'))

/-- 20:G17 (iii) — the values of a mode at the primes of the window are all fourth roots of unity exactly when the mode is
cardinal: `k = 0, κ, 2κ` or `3κ`. -/
theorem cardinal_at_primes (F : Frame p κ g) {q : Nat} (hq1 : q * q < p) (hq2 : p < (q + 1) * (q + 1)) {k : Nat}
    (hk : k < p - 1) :
    (∀ ℓ, Nat.isPrime ℓ → ℓ ≤ q → ((ofNat ℓ : Shell p) ^ k) ^ 4 = 1) ↔ (k = 0 ∨ k = κ ∨ k = 2 * κ ∨ k = 3 * κ) := by
  constructor
  · intro h
    have hm : (4 * k) % (p - 1) < p - 1 := Nat.mod_lt _ F.n_pos
    have hfix := mode_fixed F hq1 hq2 hm F.n_pos (fun ℓ hℓ hℓq => by
      have hℓp : ℓ < p := Nat.lt_of_le_of_lt hℓq (Nat.lt_of_le_of_lt (le_mul_self' q) hq1)
      have hx : (ofNat ℓ : Shell p) ≠ 0 := label_ne_zero (Nat.lt_of_lt_of_le (by decide) hℓ.1) hℓp
      rw [← pow_mod_of_pow_eq_one F.n_pos (unit_pow_card F hx), pow_zero, Nat.mul_comm, pow_mul]
      exact h ℓ hℓ hℓq)
    refine (cardinal_modes F hk).1 (fun x hx => fourth_root F ?_)
    rw [← pow_mul, Nat.mul_comm, pow_mod_of_pow_eq_one F.n_pos (unit_pow_card F hx), hfix, pow_zero]
  · intro hc ℓ hℓ hℓq
    have hℓp : ℓ < p := Nat.lt_of_le_of_lt hℓq (Nat.lt_of_le_of_lt (le_mul_self' q) hq1)
    have hx : (ofNat ℓ : Shell p) ≠ 0 := label_ne_zero (Nat.lt_of_lt_of_le (by decide) hℓ.1) hℓp
    have hi4 : (quarterTurn g κ) ^ 4 = 1 := by
      show ((((1 : Shell p) * quarterTurn g κ) * quarterTurn g κ) * quarterTurn g κ) * quarterTurn g κ = 1
      rw [one_mul, mul_assoc (quarterTurn g κ * quarterTurn g κ), F.quarter_turn_sq, neg_one_mul, neg_neg]
    have hn4 : ∀ y : Shell p, (-y) ^ 4 = y ^ 4 := fun y => by
      show ((((1 : Shell p) * -y) * -y) * -y) * -y = (((1 * y) * y) * y) * y
      rw [one_mul, one_mul, neg_mul_neg, mul_assoc (y * y), mul_assoc (y * y), neg_mul_neg]
    match (cardinal_modes F hk).2 hc _ hx with
    | .inl e => rw [e, one_pow]
    | .inr (.inl e) => rw [e, hn4, one_pow]
    | .inr (.inr (.inl e)) => rw [e, hi4]
    | .inr (.inr (.inr e)) => rw [e, hn4, hi4]

/-- The drive's index arithmetic: `((l + (n − 1)) mod n + 1) mod n = l` for `l < n`. -/
theorem drive_index_inverse {n l : Nat} (hn : 0 < n) (hl : l < n) : ((l + (n - 1)) % n + 1) % n = l := by
  have hn1 : n - 1 + 1 = n := FRC.Nat.sub_add_cancel hn
  match l with
  | 0 =>
    rw [Nat.zero_add, FRC.Nat.mod_eq_of_lt (Nat.sub_lt hn (by decide)), hn1]
    exact FRC.Nat.mod_self n hn
  | l + 1 =>
    have e : l + 1 + (n - 1) = n + l := by rw [Nat.add_right_comm, Nat.add_assoc, hn1, Nat.add_comm]
    rw [e, FRC.Nat.mod_eq_sub_mod hn (Nat.le_add_right n l), FRC.Nat.add_sub_cancel_left,
      FRC.Nat.mod_eq_of_lt (Nat.lt_of_succ_lt hl), FRC.Nat.mod_eq_of_lt hl]

/-- 20:E15 (i) — the drive preserves the pairing: `⟨Dv, Dw⟩ = ⟨v, w⟩`. -/
theorem drive_isometry (F : Frame p κ g) (v w : Nat → Shell p) :
    sumRange (fun l => v ((l + 1) % (p - 1)) * w ((l + 1) % (p - 1))) (p - 1)
      = sumRange (fun l => v l * w l) (p - 1) := by
  have h := drive_orthogonal F v (fun j => w ((j + 1) % (p - 1)))
  refine h.trans (sum_congr (p - 1) (fun l hl => ?_))
  show v l * w (((l + (p - 2)) % (p - 1) + 1) % (p - 1)) = v l * w l
  have e : p - 2 = p - 1 - 1 := rfl
  rw [e, drive_index_inverse F.n_pos hl]

/-- A residue `ofNat n` with `0 < n < p` is not `0`, and `ofNat n = ofNat n'` forces `n = n'` below `p`. -/
theorem ofNat_lt_inj {n n' : Nat} (hn : n < p) (hn' : n' < p) (h : (ofNat n : Shell p) = ofNat n') : n = n' := by
  have e := congrArg Shell.val h
  rw [val_ofNat, val_ofNat, FRC.Nat.mod_eq_of_lt hn, FRC.Nat.mod_eq_of_lt hn'] at e
  exact e

/-- 20:G13 (vi) — the map `x ↦ (x − 1)/(x + 1)` has order four on every shell with `κ > 1`: its square `x ↦ −1/x` moves the
residue `2`, since `2·2 = 4 ≠ −1` when `p > 5`. -/
theorem circle_order_four (F : Frame p κ g) (hκ : 1 < κ) :
    ∃ x z : Shell p, x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 ∧ z * x = -1 ∧ z ≠ x := by
  have hp : 9 ≤ p := by rw [F.cap]; exact Nat.succ_le_succ (Nat.mul_le_mul_left 4 hκ)
  have hlt : ∀ n, n ≤ 8 → n < p := fun n hn => Nat.lt_of_le_of_lt hn (Nat.lt_of_lt_of_le (by decide) hp)
  have h2 : (ofNat 2 : Shell p) ≠ 0 := label_ne_zero (by decide) (hlt 2 (by decide))
  match F.exists_inv h2 with
  | ⟨y, hy⟩ =>
    refine ⟨ofNat 2, -y, h2, fun e => ?_, fun e => ?_, ?_, fun e => ?_⟩
    · have := ofNat_lt_inj (hlt 2 (by decide)) (hlt 1 (by decide)) (e.trans rfl)
      exact absurd this (by decide)
    · have h3 : (ofNat 3 : Shell p) = 0 := by
        rw [show (3 : Nat) = 2 + 1 from rfl, ← ofNat_add, e]
        exact neg_add 1
      exact label_ne_zero (by decide) (hlt 3 (by decide)) h3
    · rw [← neg_mul, mul_comm]; rw [hy]
    · have hsq := ((circle_quarter_closes (p := p)).2 (ofNat 2) (-y) (by rw [← neg_mul, mul_comm, hy])).1 e
      have h4 : (ofNat 2 : Shell p) * ofNat 2 = ofNat 4 := ofNat_mul 2 2
      rw [h4] at hsq
      have h5 : (ofNat 5 : Shell p) = 0 := by
        rw [show (5 : Nat) = 4 + 1 from rfl, ← ofNat_add, hsq]
        exact neg_add 1
      exact label_ne_zero (by decide) (hlt 5 (by decide)) h5

/-- 20:G22 — replacing the primitive root `g` by `g^u` with `u` prime to `p − 1` (`a·u ≡ 1`) permutes the places of the time
domain by `m ↦ u·m`: `(g^u)^m = g^(u·m)`, and distinct places `m, m' < p − 1` stay distinct. -/
theorem drive_power_permutes (F : Frame p κ g) {u a : Nat} (hu : (a * u) % (p - 1) = 1) {m m' : Nat}
    (hm : m < p - 1) (hm' : m' < p - 1) (h : (g ^ u) ^ m = (g ^ u) ^ m') : m = m' := by
  have hga : (g ^ u) ^ a = g := by
    rw [← pow_mul, Nat.mul_comm, F.pow_mod, hu, pow_one]
  apply F.pow_inj hm hm'
  rw [← hga, pow_mul_comm, h, ← pow_mul_comm]

/-- 20:G3 (ii) — for `0 ≤ m < p`, in the run of `p − 1` consecutive counts that starts at `m(p − 1)`, and in the run one above it, `N + c` is skew
on the listed nonconstant counts exactly when `c = 2⁻¹ + m`. -/
theorem run_half_exact (F : Frame p κ g) (m : Nat) (_hm : m < p) {s : Nat} (hs : s = m * (p - 1) ∨ s = m * (p - 1) + 1)
    (c : Shell p) :
    (∀ a b, s ≤ a → a < s + (p - 1) → s ≤ b → b < s + (p - 1) → a % (p - 1) ≠ 0 → (a + b) % (p - 1) = 0 →
      ((ofNat a : Shell p) + c) + (ofNat b + c) = 0) ↔ c = ofNat (2 * κ + 1) + ofNat m := by
  have hn : 0 < p - 1 := F.n_pos
  have hn2 : 2 ≤ p - 1 := by rw [F.n_eq]; exact Nat.le_trans (by decide) (Nat.le_mul_of_pos_right 4 F.cap_pos)
  have hX : ((ofNat (2 * κ + 1) : Shell p) + ofNat m) + (ofNat (2 * κ + 1) + ofNat m) = ofNat (2 * m + 1) := by
    rw [add_add_add_comm, half_add_half F, ofNat_add m m, ← Nat.two_mul, add_comm, ← count_succ]
  have hs1 : m * (p - 1) ≤ s := match hs with
    | .inl e => Nat.le_of_eq e.symm
    | .inr e => by rw [e]; exact Nat.le_succ _
  have hs2 : s ≤ m * (p - 1) + 1 := match hs with
    | .inl e => by rw [e]; exact Nat.le_succ _
    | .inr e => Nat.le_of_eq e
  have hmod : ∀ k, (m * (p - 1) + k) % (p - 1) = k % (p - 1) := fun k => by
    rw [Nat.mul_comm]; exact FRC.Nat.add_mul_mod_self_left k m (p - 1) hn
  constructor
  · intro h
    have hb : 1 ≤ p - 1 - 1 := FRC.Nat.le_sub_of_add_le hn2
    have ha1 : s ≤ m * (p - 1) + 1 := hs2
    have ha2 : m * (p - 1) + 1 < s + (p - 1) :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide) hn2) _) (Nat.add_le_add_right hs1 _)
    have hb1 : s ≤ m * (p - 1) + (p - 1 - 1) := Nat.le_trans hs2 (Nat.add_le_add_left hb _)
    have hb2 : m * (p - 1) + (p - 1 - 1) < s + (p - 1) :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.sub_lt hn (by decide)) _) (Nat.add_le_add_right hs1 _)
    have hamod : (m * (p - 1) + 1) % (p - 1) ≠ 0 := by
      rw [hmod, FRC.Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) hn2)]; exact FRC.Nat.succ_ne_zero 0
    have hab : (m * (p - 1) + 1 + (m * (p - 1) + (p - 1 - 1))) % (p - 1) = 0 := by
      have e : m * (p - 1) + 1 + (m * (p - 1) + (p - 1 - 1)) = (p - 1) * (m + m + 1) + 0 := by
        rw [Nat.add_add_add_comm, FRC.Nat.add_sub_of_le (Nat.le_trans (by decide) hn2), Nat.add_zero, Nat.mul_add,
          Nat.mul_add, Nat.mul_one, Nat.mul_comm (p - 1) m]
      rw [e, FRC.Nat.add_mul_mod_self_left 0 _ _ hn]; rfl
    have h0 := h _ _ ha1 ha2 hb1 hb2 hamod hab
    have hrun := count_run (p := p) m (k := 1) (Nat.le_trans (by decide) hn2)
    have e1 : (ofNat (m * (p - 1) + 1) : Shell p) + ofNat (m * (p - 1) + (p - 1 - 1)) = -(ofNat (2 * m + 1)) :=
      eq_neg_of_add_eq_zero hrun
    rw [add_add_add_comm, e1] at h0
    have hcc : c + c = ofNat (2 * m + 1) := by
      have := neg_eq_of_add_eq_zero h0; rw [neg_neg] at this; exact this.symm
    rw [← hX, ← two_mul', ← two_mul'] at hcc
    exact F.mul_left_cancel F.two_ne_zero hcc
  · intro hc a b ha1 ha2 hb1 hb2 ham habm
    have hup : ∀ x, s ≤ x → x < s + (p - 1) → m * (p - 1) ≤ x ∧ x - m * (p - 1) ≤ p - 1 := fun x h1 h2 => by
      refine ⟨Nat.le_trans hs1 h1, FRC.Nat.sub_le_of_le_add ?_⟩
      have := Nat.lt_of_lt_of_le h2 (Nat.add_le_add_right hs2 (p - 1))
      rw [Nat.add_right_comm] at this
      rw [Nat.add_comm]; exact Nat.le_of_lt_succ this
    match hup a ha1 ha2, hup b hb1 hb2 with
    | ⟨haL, hak⟩, ⟨hbL, hbj⟩ =>
      have ea : a = m * (p - 1) + (a - m * (p - 1)) := (FRC.Nat.add_sub_of_le haL).symm
      have eb : b = m * (p - 1) + (b - m * (p - 1)) := (FRC.Nat.add_sub_of_le hbL).symm
      generalize hk : a - m * (p - 1) = k at ea hak
      generalize hj : b - m * (p - 1) = j at eb hbj
      subst ea; subst eb
      rw [hmod] at ham
      have hk0 : k ≠ 0 := fun e => ham (by rw [e]; rfl)
      have hkn : k < p - 1 := match Nat.lt_or_ge k (p - 1) with
        | .inl h => h
        | .inr h => absurd (by rw [Nat.le_antisymm hak h]; exact FRC.Nat.mod_self _ hn) ham
      have hkj : (k + j) % (p - 1) = 0 := by
        have e : m * (p - 1) + k + (m * (p - 1) + j) = (p - 1) * (m + m) + (k + j) := by
          rw [Nat.mul_add, Nat.mul_comm (p - 1) m, Nat.add_add_add_comm]
        rw [e, FRC.Nat.add_mul_mod_self_left _ _ _ hn] at habm; exact habm
      have hsum : k + j = p - 1 := match Nat.lt_or_ge (k + j) (p - 1) with
        | .inl hlt => by
          rw [FRC.Nat.mod_eq_of_lt hlt] at hkj
          exact absurd (Nat.eq_zero_of_add_eq_zero_right hkj) hk0
        | .inr hge => by
          have hlt2 : k + j - (p - 1) < p - 1 :=
            FRC.Nat.sub_lt_of_lt_add (Nat.add_lt_add_of_lt_of_le hkn hbj) hge
          rw [FRC.Nat.mod_eq_sub_mod hn hge, FRC.Nat.mod_eq_of_lt hlt2] at hkj
          have := FRC.Nat.sub_add_cancel hge
          rw [hkj, Nat.zero_add] at this; exact this.symm
      have hjk : j = p - 1 - k := by
        rw [← hsum, FRC.Nat.add_sub_cancel_left]
      rw [hjk]
      have hrun := count_run (p := p) m (Nat.le_of_lt hkn)
      rw [add_add_add_comm, eq_neg_of_add_eq_zero hrun, hc, hX]
      exact neg_add _

/-- Two sums agree when their terms agree under the reflection `t ↦ m − 1 − t` of the range. -/
theorem sum_reflect_range (A B : Nat → Shell p) : ∀ m, (∀ j t, j + t + 1 = m → A t = B j) →
    sumRange A m = sumRange B m
  | 0, _ => rfl
  | m + 1, h => by
    have e1 : sumRange A (m + 1) = A 0 + sumRange (fun t => A (t + 1)) m := sumRange_succ' A m
    have ih : sumRange (fun t => A (t + 1)) m = sumRange B m :=
      sum_reflect_range (fun t => A (t + 1)) B m (fun j t hjt => h j (t + 1) (congrArg Nat.succ hjt))
    have e0 : A 0 = B m := h m 0 rfl
    show sumRange A (m + 1) = sumRange B m + B m
    rw [e1, ih, e0, add_comm]

/-- 20:G20 (i) — the reflected pairing is symmetric: `R(k, m) = R(m, k)`, by the reflection `x ↦ 1 − x` of the residues other
than `0` and `1`. -/
theorem reflected_symm (h2 : 2 ≤ p) (k m : Nat) : reflected p k m = reflected p m k := by
  apply sum_reflect_range
  intro j t hjt
  have hsum : (ofNat (t + 2) : Shell p) + ofNat (j + 2) = 1 := by
    rw [ofNat_add]
    have e : t + 2 + (j + 2) = p + 1 := by
      have h3 : j + t + 1 + 3 = p - 2 + 3 := by rw [hjt]
      have h4 : p - 2 + 3 = p + 1 := by
        rw [show (3 : Nat) = 2 + 1 from rfl, ← Nat.add_assoc, FRC.Nat.sub_add_cancel h2]
      rw [h4] at h3
      rw [← h3, Nat.add_add_add_comm, Nat.add_comm t j, Nat.add_assoc (j + t) 1 3]
    rw [e, count_succ, ofNat_self, zero_add]
  have e1 : 1 + -(ofNat (t + 2) : Shell p) = ofNat (j + 2) := by
    rw [← hsum, add_comm (ofNat (t + 2) : Shell p), add_assoc, add_neg, add_zero]
  have e2 : 1 + -(ofNat (j + 2) : Shell p) = ofNat (t + 2) := by
    rw [← hsum, add_assoc, add_neg, add_zero]
  show (ofNat (t + 2) : Shell p) ^ k * (1 + -(ofNat (t + 2))) ^ m = (ofNat (j + 2) : Shell p) ^ m * (1 + -(ofNat (j + 2))) ^ k
  rw [e1, e2, mul_comm]

/-- 20:G20 (i) — the expansion of the pairing: `Σ_{x≠0} x^k(1 − x)^m = Σ_{j≤m} (−1)^j·C(m, j)·Z_p(k + j)`, with
`Z_p(k + j) = Σ_{x≠0} x^(k+j)`. For `m ≥ 1` the left side is `R(k, m)` (`reflected_eq_sum_pairing`). -/
theorem sum_pairing_expand : ∀ m k : Nat, sumPairing p k m =
    sumRange (fun j => (-1 : Shell p) ^ j * ofNat (FRC.Nat.choose m j) * sumPairing p (k + j) 0) (m + 1)
  | 0, k => by
    show sumPairing p k 0 = 0 + (-1 : Shell p) ^ 0 * ofNat (FRC.Nat.choose 0 0) * sumPairing p (k + 0) 0
    show sumPairing p k 0 = 0 + (1 : Shell p) * 1 * sumPairing p k 0
    rw [zero_add, one_mul, one_mul]
  | m + 1, k => by
    rw [sum_pairing_succ, sum_pairing_expand m k, sum_pairing_expand m (k + 1)]
    let a : Nat → Shell p := fun j => (-1 : Shell p) ^ j * ofNat (FRC.Nat.choose m j)
    let S : Nat → Shell p := fun j => sumPairing p j 0
    -- the right side, split at `j = 0`
    have hR : sumRange (fun j => (-1 : Shell p) ^ j * ofNat (FRC.Nat.choose (m + 1) j) * S (k + j)) (m + 1 + 1)
        = S k + (-(sumRange (fun j => a j * S (k + 1 + j)) (m + 1))
          + sumRange (fun j => (-1 : Shell p) ^ (j + 1) * ofNat (FRC.Nat.choose m (j + 1)) * S (k + (j + 1))) (m + 1)) := by
      rw [sumRange_succ', ← sum_neg, ← sum_add]
      congr 1
      · show (1 : Shell p) * ofNat (FRC.Nat.choose (m + 1) 0) * S (k + 0) = S k
        rw [FRC.Nat.choose_zero_right, one_mul]; exact one_mul _
      · apply sum_congr; intro j _
        show (-1 : Shell p) ^ (j + 1) * ofNat (FRC.Nat.choose (m + 1) (j + 1)) * S (k + (j + 1))
          = -((-1 : Shell p) ^ j * ofNat (FRC.Nat.choose m j) * S (k + 1 + j))
            + (-1 : Shell p) ^ (j + 1) * ofNat (FRC.Nat.choose m (j + 1)) * S (k + (j + 1))
        have ek : k + 1 + j = k + (j + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 j]
        rw [ek, FRC.Nat.choose_succ_succ, ← ofNat_add, pow_succ]
        exact RE.sound (look [(-1 : Shell p) ^ j, ofNat (FRC.Nat.choose m j), ofNat (FRC.Nat.choose m (j + 1)),
            S (k + (j + 1))])
          (.mul (.mul (.mul (.var 0) (.neg .one)) (.add (.var 1) (.var 2))) (.var 3))
          (.add (.neg (.mul (.mul (.var 0) (.var 1)) (.var 3))) (.mul (.mul (.mul (.var 0) (.neg .one)) (.var 2)) (.var 3)))
          (by decide +kernel)
    -- the first sum on the left, split at `j = 0`, and the last sum of the right, split at `j = m`
    have hL1 : sumRange (fun j => a j * S (k + j)) (m + 1)
        = S k + sumRange (fun j => (-1 : Shell p) ^ (j + 1) * ofNat (FRC.Nat.choose m (j + 1)) * S (k + (j + 1))) m := by
      rw [sumRange_succ']
      congr 1
      show (1 : Shell p) * ofNat (FRC.Nat.choose m 0) * S (k + 0) = S k
      rw [FRC.Nat.choose_zero_right, one_mul]; exact one_mul _
    have hL2 : sumRange (fun j => (-1 : Shell p) ^ (j + 1) * ofNat (FRC.Nat.choose m (j + 1)) * S (k + (j + 1))) (m + 1)
        = sumRange (fun j => (-1 : Shell p) ^ (j + 1) * ofNat (FRC.Nat.choose m (j + 1)) * S (k + (j + 1))) m := by
      rw [sumRange_succ, FRC.Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
      show _ + (-1 : Shell p) ^ (m + 1) * 0 * S (k + (m + 1)) = _
      rw [mul_zero, zero_mul, add_zero]
    show sumRange (fun j => a j * S (k + j)) (m + 1) + -(sumRange (fun j => a j * S (k + 1 + j)) (m + 1))
      = sumRange (fun j => (-1 : Shell p) ^ j * ofNat (FRC.Nat.choose (m + 1) j) * S (k + j)) (m + 1 + 1)
    rw [hR, hL1, hL2, add_assoc, add_comm (sumRange _ m)]

omit [Pos p] in
/-- The count of the `m < n` other than `κ` is `n` when `n ≤ κ`. -/
theorem natCount_ne_le {κ : Nat} : ∀ n, n ≤ κ → natCount (fun m => m ≠ κ) n = n
  | 0, _ => rfl
  | n + 1, h => by
    show natCount (fun m => m ≠ κ) n + (if n ≠ κ then 1 else 0) = n + 1
    rw [natCount_ne_le n (Nat.le_of_succ_le h), ite_eq_left (Nat.ne_of_lt h)]

omit [Pos p] in
/-- The count of the `m < n` other than `κ` is `n − 1` when `κ < n`. -/
theorem natCount_ne_gt {κ : Nat} : ∀ n, κ < n → natCount (fun m => m ≠ κ) n + 1 = n
  | 0, h => absurd h (Nat.not_lt_zero κ)
  | n + 1, h => by
    show natCount (fun m => m ≠ κ) n + (if n ≠ κ then 1 else 0) + 1 = n + 1
    match Nat.lt_or_ge κ n with
    | .inl hlt =>
      rw [ite_eq_left (Nat.ne_of_gt hlt), Nat.add_right_comm, natCount_ne_gt n hlt]
    | .inr hge =>
      have e : n = κ := Nat.le_antisymm hge (Nat.le_of_lt_succ h)
      rw [ite_eq_right (fun hne => hne e), Nat.add_zero, natCount_ne_le n (Nat.le_of_eq e)]

/-- 20:G13 (iv) — the critical circle has `π − 1` points: one at each phase `m < 2κ` with `g^m·g^m ≠ −1`, that is every phase
but `κ`, and these phases number `2κ − 1`. -/
theorem circle_point_count (F : Frame p κ g) :
    (∀ m, m < 2 * κ → ((∃ a : Shell p, a * g ^ m + a * g ^ (p - 1 - m) = 1) ↔ m ≠ κ)) ∧
      natCount (fun m => g ^ m * g ^ m ≠ -1) (2 * κ) + 1 = 2 * κ := by
  have hc := circle_count F
  have hph : ∀ m, m < 2 * κ → (g ^ m * g ^ m ≠ -1 ↔ m ≠ κ) := fun m hm =>
    ⟨fun h e => h ((hc.2.1 m hm).2 e), fun h e => h ((hc.2.1 m hm).1 e)⟩
  refine ⟨fun m hm => ?_, ?_⟩
  · have hmm : m + (p - 1 - m) = p - 1 := FRC.Nat.add_sub_of_le (Nat.le_of_lt (Nat.lt_of_lt_of_le hm
      (by rw [F.n_eq]; exact Nat.mul_le_mul_right κ (by decide))))
    exact (hc.1 m (p - 1 - m) hmm).trans (hph m hm)
  · have hκ : κ < 2 * κ := by
      rw [Nat.two_mul]; exact Nat.lt_add_of_pos_right F.cap_pos
    rw [natCount_congr _ (fun m => m ≠ κ) (2 * κ) hph]
    exact natCount_ne_gt (2 * κ) hκ

/-- 20:E12 (ii), 20:E13 — the Parseval identity on the residues: for every vector `V` on the nonzero residues, with
`V̂(k) = Σ_{x≠0} V(x)x^k`, `Σ_k V̂(k)·V̂(p − 1 − k) = −Σ_{x≠0} V(x)²`. The sums run over the residues `x = l + 1`; the proof passes
to the phases of a frame by `sum_units_eq_sum_pow` and applies `parseval_cycle`. -/
theorem parseval_residues (F : Frame p κ g) (V : Shell p → Shell p) :
    sumRange (fun k => sumRange (fun l => V (ofNat (l + 1)) * (ofNat (l + 1) : Shell p) ^ k) (p - 1) *
        sumRange (fun l => V (ofNat (l + 1)) * (ofNat (l + 1) : Shell p) ^ (p - 1 - k)) (p - 1)) (p - 1)
      = -(sumRange (fun l => V (ofNat (l + 1)) * V (ofNat (l + 1))) (p - 1)) := by
  let v : Nat → Shell p := fun l => V (g ^ l)
  have hk : ∀ k, sumRange (fun l => V (ofNat (l + 1)) * (ofNat (l + 1) : Shell p) ^ k) (p - 1) = dual g v k := by
    intro k
    exact sum_units_eq_sum_pow F (fun x => V x * x ^ k)
  have hcoef : ∀ k, k < p - 1 →
      sumRange (fun l => V (ofNat (l + 1)) * (ofNat (l + 1) : Shell p) ^ (p - 1 - k)) (p - 1) = -(modeCoeff g v k) := by
    intro k hk1
    rw [sum_units_eq_sum_pow F (fun x => V x * x ^ (p - 1 - k))]
    unfold modeCoeff
    rw [← sum_neg]
    apply sum_congr; intro l hl
    show V (g ^ l) * (g ^ l) ^ (p - 1 - k) = -(V (g ^ l) * -(g ^ ((p - 1 - l) * k)))
    rw [← mul_neg, neg_neg]
    congr 1
    -- both powers are the inverse of `g^(l·k)`
    have hA : (g ^ l) ^ (p - 1 - k) * g ^ (l * k) = 1 := by
      rw [← pow_mul, ← pow_add, ← Nat.mul_add, FRC.Nat.sub_add_cancel (Nat.le_of_lt hk1), Nat.mul_comm, pow_mul,
        F.pow_n, one_pow]
    have hB : g ^ ((p - 1 - l) * k) * g ^ (l * k) = 1 := by
      rw [← pow_add, ← Nat.add_mul, FRC.Nat.sub_add_cancel (Nat.le_of_lt hl), pow_mul, F.pow_n, one_pow]
    have hne : g ^ (l * k) ≠ 0 := F.pow_ne_zero _
    have e : g ^ (l * k) * (g ^ l) ^ (p - 1 - k) = g ^ (l * k) * g ^ ((p - 1 - l) * k) := by
      rw [mul_comm, hA, mul_comm, hB]
    exact F.mul_left_cancel hne e
  have hsq : sumRange (fun l => V (ofNat (l + 1)) * V (ofNat (l + 1))) (p - 1) = sumRange (fun l => v l * v l) (p - 1) :=
    sum_units_eq_sum_pow F (fun x => V x * V x)
  rw [sum_congr (p - 1) (fun k hk1 => by rw [hk k, hcoef k hk1]), hsq, ← parseval_cycle F v, ← sum_neg]
  apply sum_congr; intro k _
  rw [← mul_neg]

omit [Pos p] in
/-- 20:G22 (vii) — the momentum meridian meets the prime meridian only at the origin: a point `(a, m)` of the orbital sphere,
with `(a, m)` and `(−a, m + 2κ)` the same point, lies on the momentum meridian for `m ∈ {κ, 3κ}` and on the prime meridian for
`m ∈ {0, 2κ}`; no phase of the first set equals a phase of the second, directly or after the half-turn, so a common point has
`a = 0`. -/
theorem meridians_meet_origin {κ : Nat} (hκ : 0 < κ) {m m' : Nat} (hm : m = κ ∨ m = 3 * κ)
    (hm' : m' = 0 ∨ m' = 2 * κ) : m ≠ m' ∧ (m + 2 * κ) % (4 * κ) ≠ m' := by
  have h4 : 0 < 4 * κ := Nat.mul_pos (by decide) hκ
  have e1 : κ + 2 * κ = 3 * κ := by rw [Nat.add_comm, ← Nat.succ_mul]
  have e2 : 3 * κ + 2 * κ = 4 * κ + κ := by rw [← Nat.add_mul, ← Nat.succ_mul]
  have l1 : κ < 2 * κ := by rw [Nat.two_mul]; exact Nat.lt_add_of_pos_right hκ
  have l2 : 2 * κ < 3 * κ := Nat.mul_lt_mul_of_pos_right (by decide) hκ
  have l3 : 3 * κ < 4 * κ := Nat.mul_lt_mul_of_pos_right (by decide) hκ
  have l0 : 0 < 3 * κ := Nat.mul_pos (by decide) hκ
  have m3 : (κ + 2 * κ) % (4 * κ) = 3 * κ := by rw [e1, FRC.Nat.mod_eq_of_lt l3]
  have m1 : (3 * κ + 2 * κ) % (4 * κ) = κ := by
    rw [e2, FRC.Nat.mod_eq_sub_mod h4 (Nat.le_add_right _ _), FRC.Nat.add_sub_cancel_left,
      FRC.Nat.mod_eq_of_lt (Nat.lt_trans l1 (Nat.lt_trans l2 l3))]
  match hm, hm' with
  | .inl e, .inl e' => subst e; subst e'; rw [m3]; exact ⟨Nat.ne_of_gt hκ, Nat.ne_of_gt l0⟩
  | .inl e, .inr e' => subst e; subst e'; rw [m3]; exact ⟨Nat.ne_of_lt l1, Nat.ne_of_gt l2⟩
  | .inr e, .inl e' => subst e; subst e'; rw [m1]; exact ⟨Nat.ne_of_gt l0, Nat.ne_of_gt hκ⟩
  | .inr e, .inr e' => subst e; subst e'; rw [m1]; exact ⟨Nat.ne_of_gt l2, Nat.ne_of_lt l1⟩

/-- A product over a list of window primes of nonzero residues is nonzero. -/
theorem prodList_ne_zero (F : Frame p κ g) {q : Nat} {X : Nat → Shell p} (hX : ∀ ℓ, WPrime q ℓ → X ℓ ≠ 0) :
    ∀ {L : List Nat}, Nat.ListAll (WPrime q) L → prodList X L ≠ 0
  | [], _ => F.one_ne_zero
  | a :: l, ⟨ha, hl⟩ => F.mul_ne_zero (hX a ha) (prodList_ne_zero F hX hl)

/-- 20:G18 (iv) — the relations in the form `∏ X_i^{e_i} = 1`: nonzero residues `X_ℓ` at the primes of the window are the values
`ℓ^k` of a mode exactly when every list of window primes whose product is `1` on the shell (a relation, the exponents its
multiplicities) has `∏ X = 1`. -/
theorem mode_iff_relations_one (F : Frame p κ g) {q : Nat} (hq1 : q * q < p) (hq2 : p < (q + 1) * (q + 1))
    (X : Nat → Shell p) (hX : ∀ ℓ, WPrime q ℓ → X ℓ ≠ 0) :
    (∀ L, Nat.ListAll (WPrime q) L → prodList (labelRes p) L = 1 → prodList X L = 1) ↔
      ∃ k, k < p - 1 ∧ ∀ ℓ, Nat.isPrime ℓ → ℓ ≤ q → X ℓ = (ofNat ℓ : Shell p) ^ k := by
  constructor
  · intro h1
    refine (mode_iff_relations F hq1 hq2 X).1 (fun L M hL hM hLM => ?_)
    -- `L` followed by `p − 2` copies of `M` is a relation
    have hM0 : prodList (labelRes p) M ≠ 0 := prodList_window_ne_zero F hq1 hM
    have hMX : prodList X M ≠ 0 := prodList_ne_zero F hX hM
    have hp2 : p - 2 + 1 = p - 1 := FRC.Nat.sub_add_cancel (Nat.le_trans (by decide) F.two_lt_p |>
      fun h => (show 1 ≤ p - 1 from FRC.Nat.le_sub_of_add_le h))
    have hrel : prodList (labelRes p) (L ++ repList (p - 2) M) = 1 := by
      rw [prodList_append, prodList_repList, hLM, mul_comm, ← pow_succ, hp2]
      exact unit_pow_card F hM0
    have hX1 := h1 _ (Nat.listAll_append hL (listAll_repList hM (p - 2))) hrel
    rw [prodList_append, prodList_repList] at hX1
    have hfull : prodList X M ^ (p - 2) * prodList X M = 1 := by
      rw [← pow_succ, hp2]; exact unit_pow_card F hMX
    calc prodList X L = prodList X L * (prodList X M ^ (p - 2) * prodList X M) := by rw [hfull, mul_one]
      _ = (prodList X L * prodList X M ^ (p - 2)) * prodList X M := (mul_assoc _ _ _).symm
      _ = prodList X M := by rw [hX1, one_mul]
  · intro hk L hL hrel
    have h2 := (mode_iff_relations F hq1 hq2 X).2 hk L [] hL True.intro hrel
    exact h2

/-- 20:E15 (iii) — an eigenvector of the drive whose eigenvalue is not `±1` is isotropic: from `⟨Dv, Dv⟩ = ⟨v, v⟩` and
`Dv = λv`, `λ²⟨v, v⟩ = ⟨v, v⟩`, so `⟨v, v⟩ = 0` unless `λ² = 1`. -/
theorem drive_eigen_isotropic (F : Frame p κ g) {v : Nat → Shell p} {lam : Shell p}
    (h : ∀ l, l < p - 1 → v ((l + 1) % (p - 1)) = lam * v l) (hlam : lam * lam ≠ 1) :
    sumRange (fun l => v l * v l) (p - 1) = 0 := by
  have hiso := drive_isometry F v v
  have e : sumRange (fun l => v ((l + 1) % (p - 1)) * v ((l + 1) % (p - 1))) (p - 1)
      = lam * lam * sumRange (fun l => v l * v l) (p - 1) := by
    rw [← sum_mul_left]
    apply sum_congr; intro l hl
    rw [h l hl, mul_mul_mul_comm]
  rw [e] at hiso
  -- `(λ² − 1)·S = 0`
  have h0 : (lam * lam + -1) * sumRange (fun l => v l * v l) (p - 1) = 0 := by
    rw [right_distrib, hiso, neg_one_mul, add_neg]
  match F.mul_eq_zero h0 with
  | .inl e1 =>
    have e3 : lam * lam = 1 := by
      calc lam * lam = (lam * lam + -1) + 1 := by rw [add_assoc, neg_add, add_zero]
        _ = 1 := by rw [e1, zero_add]
    exact absurd e3 hlam
  | .inr e2 => exact e2

/-! ## The count operator on every vector with no constant part (20:G21 (iii)) -/

/-- 20:G21 (iii) — the sum of the dilations `Σ_{a ≠ 0} (1 − a)^(p − 2) D_a` is the count operator on every vector with no constant
part: for `v(x) = Σ_{k<p−1} c_k x^k` with `c_0 = 0` it gives `Σ_k k·c_k·x^k` at every residue `x`. By the mode expansion
(20:E12 (i), `mode_expansion`) every vector is such a sum, so the identity on the modes holds on every vector. -/
theorem dilation_sum_vector (F : Frame p κ g) (c : Nat → Shell p) (hc : c 0 = 0) (x : Shell p) :
    sumRange (fun l => (1 + -(ofNat (l + 1) : Shell p)) ^ (p - 2) *
        sumRange (fun k => c k * (ofNat (l + 1) * x) ^ k) (p - 1)) (p - 1) =
      sumRange (fun k => ofNat k * (c k * x ^ k)) (p - 1) := by
  have h1 : ∀ l, l < p - 1 → (1 + -(ofNat (l + 1) : Shell p)) ^ (p - 2) *
        sumRange (fun k => c k * (ofNat (l + 1) * x) ^ k) (p - 1) =
      sumRange (fun k => c k * ((1 + -(ofNat (l + 1) : Shell p)) ^ (p - 2) * (ofNat (l + 1) * x) ^ k)) (p - 1) := by
    intro l _
    rw [← sum_mul_left]
    apply sum_congr; intro k _
    rw [mul_left_comm]
  rw [sum_congr (p - 1) h1,
    sum_comm (fun l k => c k * ((1 + -(ofNat (l + 1) : Shell p)) ^ (p - 2) * (ofNat (l + 1) * x) ^ k)) (p - 1) (p - 1)]
  apply sum_congr; intro k hk
  rw [sum_mul_left]
  match k with
  | 0 => rw [hc, zero_mul, zero_mul, mul_zero]
  | k + 1 => rw [dilation_sum_mode F (Nat.succ_pos k) hk, mul_left_comm]

/-- 20:G21 (iii) — the sum of the dilations multiplies the constant mode by `−1`:
`Σ_{a ≠ 0} (1 − a)^(p − 2) = −1`, the pairing `Σ_{x≠0} x^(p−1)(1 − x)^(p−2) = −C(p − 2, 0)`. -/
theorem dilation_sum_constant (F : Frame p κ g) (x : Shell p) :
    sumRange (fun l => (1 + -(ofNat (l + 1) : Shell p)) ^ (p - 2) * (ofNat (l + 1) * x) ^ 0) (p - 1) = -1 := by
  have e : ∀ l, l < p - 1 → (1 + -(ofNat (l + 1) : Shell p)) ^ (p - 2) * (ofNat (l + 1) * x) ^ 0 =
      (ofNat (l + 1) : Shell p) ^ (p - 1) * (1 + -(ofNat (l + 1))) ^ (p - 2) := fun l hl => by
    have hl1 : l + 1 < p := Nat.lt_of_lt_of_le (Nat.succ_lt_succ hl) (Nat.le_of_eq (p_sub_one_succ F))
    rw [pow_zero, mul_one, unit_pow_card F (label_ne_zero (Nat.succ_pos l) hl1), one_mul]
  rw [sum_congr (p - 1) e]
  have hm : p - 2 < p - 1 := (Nat.sub_lt F.n_pos (by decide) : p - 1 - 1 < p - 1)
  have h := sum_pairing_choose F (p - 2) hm (p - 1) 0 F.n_pos (Nat.add_zero _)
  show sumPairing p (p - 1) (p - 2) = -1
  rw [h, Nat.choose_zero_right]
  show -((1 : Shell p) * 1) = -1
  rw [one_mul]

/-- 20:G21 (iii) — the sum of the dilations on every vector `v(x) = Σ_{k<p−1} c_k x^k`: it gives `Σ_k k·c_k·x^k − c_0`, the
count operator on the part with no constant mode and `−1` on the constant mode. -/
theorem dilation_sum_all (F : Frame p κ g) (c : Nat → Shell p) (x : Shell p) :
    sumRange (fun l => (1 + -(ofNat (l + 1) : Shell p)) ^ (p - 2) *
        sumRange (fun k => c k * (ofNat (l + 1) * x) ^ k) (p - 1)) (p - 1) =
      sumRange (fun k => ofNat k * (c k * x ^ k)) (p - 1) + -(c 0) := by
  let S : Nat → Shell p := fun k =>
    sumRange (fun l => (1 + -(ofNat (l + 1) : Shell p)) ^ (p - 2) * (ofNat (l + 1) * x) ^ k) (p - 1)
  have h1 : ∀ l, l < p - 1 → (1 + -(ofNat (l + 1) : Shell p)) ^ (p - 2) *
        sumRange (fun k => c k * (ofNat (l + 1) * x) ^ k) (p - 1) =
      sumRange (fun k => c k * ((1 + -(ofNat (l + 1) : Shell p)) ^ (p - 2) * (ofNat (l + 1) * x) ^ k)) (p - 1) := by
    intro l _
    rw [← sum_mul_left]
    apply sum_congr; intro k _
    rw [mul_left_comm]
  rw [sum_congr (p - 1) h1,
    sum_comm (fun l k => c k * ((1 + -(ofNat (l + 1) : Shell p)) ^ (p - 2) * (ofNat (l + 1) * x) ^ k)) (p - 1) (p - 1)]
  have h2 : ∀ k, k < p - 1 →
      sumRange (fun l => c k * ((1 + -(ofNat (l + 1) : Shell p)) ^ (p - 2) * (ofNat (l + 1) * x) ^ k)) (p - 1) =
        ofNat k * (c k * x ^ k) + (c k * S k + -(ofNat k * (c k * x ^ k))) := by
    intro k _
    rw [sum_mul_left, add_comm (c k * S k), ← add_assoc, add_neg, zero_add]
  rw [sum_congr (p - 1) h2, sum_add]
  congr 1
  have h3 : ∀ k, k < p - 1 → k ≠ 0 → c k * S k + -(ofNat k * (c k * x ^ k)) = 0 := by
    intro k hk hne
    have hS : S k = ofNat k * x ^ k := dilation_sum_mode F (Nat.pos_of_ne_zero hne) hk x
    rw [hS, mul_left_comm, add_neg]
  rw [sum_eq_single F.n_pos h3]
  have hS0 : S 0 = -1 := dilation_sum_constant F x
  rw [hS0, ← mul_neg, mul_one]
  show -(c 0) + -((0 : Shell p) * (c 0 * 1)) = -(c 0)
  rw [zero_mul, neg_zero, add_zero]

end clauses20261219

end FRC.Horizon
