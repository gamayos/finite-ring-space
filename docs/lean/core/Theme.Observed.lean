import FrcCore.Theme.Registered
import FrcCore.Theme.Steps
import FrcCore.Theme.ZeroValues

/-!
# FrcCore.Theme.Observed — the observed values of the modes (20-rh, 19 December 2026)

A Lean definition of the observed values of Definition 7.5 (row G16): at the label `n` the Subject observes the value `v`
when `v = ±a` or `v·a = ±1` for a power `a = n^j` with the integer `n^j < p`. On it, the counting steps of rows G17 (vi) and
(vii) and G23: two modes have the same observed values exactly when they are observed at the same labels and the labels have
the value `1` at the difference of the counts; a mode and its conjugate exactly when every observed value is `±1`; the
cardinal pair exactly when no label with `n^(2κ) = −1` has a power below `p` that squares to `−1`; counts that agree modulo
`L` and lie in `1..p−2` span at most `L·⌊(p−3)/L⌋`; a common period `L` of the window puts the whole progression in one
class; the modes with no observed value at the label `2` have their counts more than `M` from `0`, `2κ` and `p − 1`, they
come in conjugate pairs, and below `2κ` they are symmetric about `κ`; if `2` is a primitive root a mode observed at `2` is
determined. The value of a mode at one label and the composed statements are in `Theme/Determine.lean`, the dilation sums in
`Theme/Clauses.lean`. No axioms.
-/

namespace FRC.Horizon

open FRC.Shell FRC.Shell.Frame

variable {p : Nat} [Pos p] {κ : Nat} {g : Shell p}

section observed20261219

/-! ## The observed values (20:G16) -/

/-- 20:G16 — the Subject observes the value `v` at the label `n` when `v` is `a` or `−a`, or `v·a` is `1` or `−1`, for a power
`a = n^j` of the label with the integer `n^j < p`. -/
def Observed (n : Nat) (v : Shell p) : Prop :=
  ∃ j : Nat, n ^ j < p ∧
    (v = ofNat (n ^ j) ∨ v = -ofNat (n ^ j) ∨ v * ofNat (n ^ j) = 1 ∨ v * ofNat (n ^ j) = -1)

/-- `a·b = −1` gives `b·a = −1` and `(−a)·b = 1`. -/
theorem neg_of_mul_eq_neg_one {a b : Shell p} (h : a * b = -1) : -a * b = 1 := by
  rw [← neg_mul, h, neg_neg]

/-- 20:G16, 20:G17 — the observed values at a label are closed under the inverse: if `v·w = 1` and the Subject observes `v` at `n`,
it observes `w` there. -/
theorem observed_inv (F : Frame p κ g) {n : Nat} {v w : Shell p} (hvw : v * w = 1) (h : Observed n v) :
    Observed n w :=
  match h with
  | ⟨j, hj, hv⟩ => by
    refine ⟨j, hj, ?_⟩
    have hv0 : v ≠ 0 := fun e => F.one_ne_zero (by rw [← hvw, e, zero_mul])
    match hv with
    | .inl e => exact .inr (.inr (.inl (by rw [mul_comm, ← e]; exact hvw)))
    | .inr (.inl e) =>
      refine .inr (.inr (.inr ?_))
      have h1 : -(ofNat (n ^ j) * w) = 1 := by rw [neg_mul, ← e]; exact hvw
      rw [mul_comm, ← neg_neg (ofNat (n ^ j) * w), h1]
    | .inr (.inr (.inl e)) => exact .inl (F.mul_left_cancel hv0 (hvw.trans e.symm))
    | .inr (.inr (.inr e)) =>
      refine .inr (.inl (F.mul_left_cancel hv0 ?_))
      rw [hvw, ← mul_neg, e, neg_neg]

/-- 20:G16, 20:G17 — the observed values at a label are closed under the sign. -/
theorem observed_neg {n : Nat} {v : Shell p} (h : Observed n v) : Observed n (-v) :=
  match h with
  | ⟨j, hj, hv⟩ => ⟨j, hj, match hv with
    | .inl e => .inr (.inl (by rw [e]))
    | .inr (.inl e) => .inl (by rw [e, neg_neg])
    | .inr (.inr (.inl e)) => .inr (.inr (.inr (by rw [← neg_mul, e])))
    | .inr (.inr (.inr e)) => .inr (.inr (.inl (by rw [← neg_mul, e, neg_neg])))⟩

/-- 20:G16, 20:G17 — a power below `p` is observed: if `n^k < p`, the Subject observes `n^k` at `n`. -/
theorem observed_pow {n k : Nat} (h : n ^ k < p) : Observed n ((ofNat n : Shell p) ^ k) :=
  ⟨k, h, .inl (label_pow n k)⟩

/-- 20:G16 — the value `±1` is observed at every label, through `j = 0`. -/
theorem observed_one (hp : 1 < p) (n : Nat) : Observed n (1 : Shell p) :=
  ⟨0, hp, .inl rfl⟩

/-- 20:G16 — the label `n` of the window is a nonzero residue. -/
theorem label_ne_zero' {n : Nat} (hn : 0 < n) (hnp : n < p) : (ofNat n : Shell p) ≠ 0 :=
  label_ne_zero hn hnp

/-! ## A mode and its conjugate are observed at the same labels (20:G17 (vii), 20:G23 (iii)) -/

/-- 20:G17 (vii), 20:G23 (iii) — a mode and its conjugate are observed at the same labels: the conjugate's value
`x^(p − 1 − k)` is the inverse of `x^k`. -/
theorem observed_conjugate (F : Frame p κ g) {n : Nat} (hn : 0 < n) (hnp : n < p) {k : Nat} (hk : k ≤ p - 1) :
    Observed n ((ofNat n : Shell p) ^ k) ↔ Observed n ((ofNat n : Shell p) ^ (p - 1 - k)) := by
  have hx := label_ne_zero hn hnp (p := p)
  have h1 := pow_conjugate_mul F hx hk
  refine ⟨observed_inv F h1, observed_inv F ?_⟩
  rw [mul_comm]; exact h1

/-! ## Two modes with the same observed values (20:G17 (vi)) -/

/-- 20:G17 (vi) — two modes have the same observed value at the label `n`: the Subject observes both or neither, and the values
are equal where it observes them. -/
def AgreeAt (n k k' : Nat) : Prop :=
  (Observed n ((ofNat n : Shell p) ^ k) ↔ Observed n ((ofNat n : Shell p) ^ k')) ∧
    (Observed n ((ofNat n : Shell p) ^ k) → (ofNat n : Shell p) ^ k = (ofNat n : Shell p) ^ k')

/-- 20:G17 (vi) — the modes of counts `k` and `k'` have the same observed values at the labels `2, …, q` of the window. -/
def SameObserved (p q k k' : Nat) [Pos p] : Prop :=
  ∀ n, 2 ≤ n → n ≤ q → AgreeAt (p := p) n k k'

/-- 20:G17 (vi), 20:G23 — two modes of counts `k ≤ k'` have the same observed values exactly when the Subject observes them at the
same labels and every such label has `n^(k' − k) = 1`, that is, the order of the label divides `k' − k`. -/
theorem same_observed_iff (F : Frame p κ g) {q : Nat} (hq : q < p) {k k' : Nat} (hkk : k ≤ k') :
    SameObserved p q k k' ↔ ∀ n, 2 ≤ n → n ≤ q →
      (Observed n ((ofNat n : Shell p) ^ k) ↔ Observed n ((ofNat n : Shell p) ^ k')) ∧
      (Observed n ((ofNat n : Shell p) ^ k) → (ofNat n : Shell p) ^ (k' - k) = 1) := by
  have hk' : k' = k + (k' - k) := (FRC.Nat.add_sub_of_le hkk).symm
  have key : ∀ n, 2 ≤ n → n ≤ q →
      ((ofNat n : Shell p) ^ k = (ofNat n : Shell p) ^ k' ↔ (ofNat n : Shell p) ^ (k' - k) = 1) := by
    intro n h2 hnq
    have hx := label_ne_zero (Nat.lt_of_lt_of_le (by decide) h2) (Nat.lt_of_le_of_lt hnq hq) (p := p)
    have h := observed_values_agree F hx k (k' - k)
    rw [← hk'] at h
    exact h
  constructor
  · intro h n h2 hnq
    exact ⟨(h n h2 hnq).1, fun ho => (key n h2 hnq).1 ((h n h2 hnq).2 ho)⟩
  · intro h n h2 hnq
    exact ⟨(h n h2 hnq).1, fun ho => (key n h2 hnq).2 ((h n h2 hnq).2 ho)⟩

/-! ## A mode and its conjugate; the cardinal pair (20:G17 (vii)) -/

/-- 20:G17 (vii) — a mode and its conjugate have the same observed values exactly when every value of the mode that the
Subject observes is `1` or `−1`. -/
theorem conjugate_same_iff (F : Frame p κ g) {q : Nat} (hq : q < p) {k : Nat} (hk : k ≤ p - 1) :
    SameObserved p q k (p - 1 - k) ↔ ∀ n, 2 ≤ n → n ≤ q →
      Observed n ((ofNat n : Shell p) ^ k) →
        (ofNat n : Shell p) ^ k = 1 ∨ (ofNat n : Shell p) ^ k = -1 := by
  have hx : ∀ n, 2 ≤ n → n ≤ q → (ofNat n : Shell p) ≠ 0 := fun n h2 hnq =>
    label_ne_zero (Nat.lt_of_lt_of_le (by decide) h2) (Nat.lt_of_le_of_lt hnq hq)
  constructor
  · intro h n h2 hnq ho
    exact (conjugate_values_agree F (hx n h2 hnq) hk).1 ((h n h2 hnq).2 ho).symm
  · intro h n h2 hnq
    refine ⟨observed_conjugate F (Nat.lt_of_lt_of_le (by decide) h2) (Nat.lt_of_le_of_lt hnq hq) hk, fun ho => ?_⟩
    exact ((conjugate_values_agree F (hx n h2 hnq) hk).2 (h n h2 hnq ho)).symm

/-- 20:G17, 20:G19 — two roots of `−1`: if `v·v = −1` and `a·a = −1`, then `v = a` or `v = −a`. -/
theorem roots_neg_one (F : Frame p κ g) {v a : Shell p} (hv : v * v = -1) (ha : a * a = -1) : v = a ∨ v = -a := by
  have ha0 : a ≠ 0 := fun e => F.one_ne_zero (by
    have : (0 : Shell p) = -1 := by rw [← ha, e, zero_mul]
    rw [← neg_neg (1 : Shell p), ← this, neg_zero])
  match F.exists_inv ha0 with
  | ⟨b, hb⟩ =>
    have hsq : (v * b) * (v * b) = 1 := by
      calc (v * b) * (v * b) = (v * v) * (b * b) := by
            rw [mul_assoc, mul_left_comm b v b, ← mul_assoc]
        _ = (a * a) * (b * b) := by rw [hv, ha]
        _ = (a * b) * (a * b) := by rw [mul_assoc, mul_left_comm a b b, ← mul_assoc]
        _ = 1 := by rw [hb, mul_one]
    have hba : b * a = 1 := by rw [mul_comm]; exact hb
    match F.sq_eq_one hsq with
    | .inl e =>
      refine .inl ?_
      rw [← mul_one v, ← hba, ← mul_assoc, e, one_mul]
    | .inr e =>
      refine .inr ?_
      rw [← mul_one v, ← hba, ← mul_assoc, e, neg_one_mul]

/-- 20:G17 (vii) — when `n^(2κ) = −1`, the Subject observes the value `n^κ` of the cardinal mode at `n` exactly when a power
`a = n^j < p` with `j > 0` has `a² = −1`. -/
theorem cardinal_observed_iff (F : Frame p κ g) {n : Nat}
    (h : (ofNat n : Shell p) ^ (2 * κ) = -1) :
    Observed n ((ofNat n : Shell p) ^ κ) ↔
      ∃ j, 0 < j ∧ n ^ j < p ∧ (ofNat (n ^ j) : Shell p) * ofNat (n ^ j) = -1 := by
  have hv : (ofNat n : Shell p) ^ κ * (ofNat n : Shell p) ^ κ = -1 := (cardinal_pair_values h).2
  have h1m : (1 : Shell p) ≠ -1 := fun e => F.one_ne_zero (F.eq_zero_of_eq_neg e)
  constructor
  · intro ho
    match ho with
    | ⟨j, hj, hval⟩ =>
      have ha : (ofNat (n ^ j) : Shell p) * ofNat (n ^ j) = -1 := by
        match hval with
        | .inl e => rw [← e]; exact hv
        | .inr (.inl e) =>
          have e' : ofNat (n ^ j) = -((ofNat n : Shell p) ^ κ) := by rw [e, neg_neg]
          rw [e', neg_mul_neg]; exact hv
        | .inr (.inr (.inl e)) =>
          have h2 : ((ofNat n : Shell p) ^ κ * (ofNat n : Shell p) ^ κ) *
              ((ofNat (n ^ j) : Shell p) * ofNat (n ^ j)) = 1 := by
            rw [mul_assoc, mul_left_comm ((ofNat n : Shell p) ^ κ) (ofNat (n ^ j)), ← mul_assoc, e, one_mul]
          rw [hv, neg_one_mul] at h2
          rw [← neg_neg ((ofNat (n ^ j) : Shell p) * ofNat (n ^ j)), h2]
        | .inr (.inr (.inr e)) =>
          have h2 : ((ofNat n : Shell p) ^ κ * (ofNat n : Shell p) ^ κ) *
              ((ofNat (n ^ j) : Shell p) * ofNat (n ^ j)) = 1 := by
            rw [mul_assoc, mul_left_comm ((ofNat n : Shell p) ^ κ) (ofNat (n ^ j)), ← mul_assoc, e,
              neg_one_mul, neg_neg]
          rw [hv, neg_one_mul] at h2
          rw [← neg_neg ((ofNat (n ^ j) : Shell p) * ofNat (n ^ j)), h2]
      match j with
      | 0 => exact absurd (show (1 : Shell p) = -1 by rw [← ha]; exact (mul_one 1).symm) h1m
      | j + 1 => exact ⟨j + 1, Nat.succ_pos j, hj, ha⟩
  · intro hex
    match hex with
    | ⟨j, _, hj, ha⟩ =>
      refine ⟨j, hj, ?_⟩
      match roots_neg_one F hv ha with
      | .inl e => exact .inl e
      | .inr e => exact .inr (.inl e)

/-- 20:G17 (vii) — the cardinal modes of counts `κ` and `3κ` have the same observed values exactly when no label `n` of the
window with `n^(2κ) = −1` has a power `a = n^j < p`, `j > 0`, with `a² = −1`. -/
theorem cardinal_same_iff (F : Frame p κ g) {q : Nat} (hq : q < p) :
    SameObserved p q κ (3 * κ) ↔ ∀ n, 2 ≤ n → n ≤ q → (ofNat n : Shell p) ^ (2 * κ) = -1 →
      ¬ ∃ j, 0 < j ∧ n ^ j < p ∧ (ofNat (n ^ j) : Shell p) * ofNat (n ^ j) = -1 := by
  have h3 : p - 1 - κ = 3 * κ := by
    rw [F.n_eq, Nat.succ_mul 3 κ]; exact FRC.Nat.add_sub_cancel (3 * κ) κ
  have hk : κ ≤ p - 1 := by rw [F.n_eq]; exact Nat.le_mul_of_pos_left κ (by decide)
  constructor
  · intro h n h2 hnq hc hex
    have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) h2
    have hnp : n < p := Nat.lt_of_le_of_lt hnq hq
    have ho := (cardinal_observed_iff F hc).2 hex
    exact cardinal_pair_distinct F (label_ne_zero hn hnp) hc ((h n h2 hnq).2 ho).symm
  · intro h n h2 hnq
    have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) h2
    have hnp : n < p := Nat.lt_of_le_of_lt hnq hq
    have hconj := observed_conjugate F hn hnp hk
    rw [h3] at hconj
    refine ⟨hconj, fun ho => ?_⟩
    match centre_value F (label_ne_zero hn hnp) with
    | .inl e => rw [Nat.succ_mul 2 κ, pow_add, e, one_mul]
    | .inr e => exact absurd ((cardinal_observed_iff F e).1 ho) (h n h2 hnq e)


/-! ## How far the observed values leave a mode undetermined (20:G23) -/

omit [Pos p] in
/-- 20:G23 (i) — counts that agree modulo `L` and lie in `1 ≤ k`, `k + L·t ≤ p − 2` span at most `L·Q`, where `p − 3 = L·Q + R`
with `R < L`: the span `L·⌊(p − 3)/L⌋`. -/
theorem progression_span {L Q R k t : Nat} (hR : R < L) (hdiv : p - 3 = L * Q + R) (hk : 1 ≤ k)
    (hk' : k + L * t ≤ p - 2) : L * t ≤ L * Q := by
  have h1 : L * t + 1 ≤ p - 2 := Nat.le_trans (by rw [Nat.add_comm]; exact Nat.add_le_add_right hk (L * t)) hk'
  have h2 : L * t ≤ p - 3 := @FRC.Nat.le_sub_of_add_le (p - 2) 1 (L * t) h1
  match Nat.lt_or_ge t (Q + 1) with
  | .inl h => exact Nat.mul_le_mul_left L (Nat.le_of_lt_succ h)
  | .inr h =>
    have h3 : L * (Q + 1) ≤ L * t := Nat.mul_le_mul_left L h
    have h4 : L * Q + R < L * (Q + 1) := by rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_lt_add_left hR (L * Q)
    rw [← hdiv] at h4
    exact absurd (Nat.lt_of_lt_of_le h4 (Nat.le_trans h3 h2)) (Nat.lt_irrefl _)

omit [Pos p] in
/-- 20:G23 (i) — when the counts agree modulo `p − 1` the class is one mode: `k + (p − 1)·t ≤ p − 2` with `1 ≤ k` forces
`t = 0`. -/
theorem progression_single {k t : Nat} (hk : 1 ≤ k) (hk' : k + (p - 1) * t ≤ p - 2) : t = 0 := by
  match t with
  | 0 => rfl
  | t + 1 =>
    have h1 : p - 1 ≤ (p - 1) * (t + 1) := Nat.le_mul_of_pos_right (p - 1) (Nat.succ_pos t)
    have h2 : 1 + (p - 1) ≤ p - 2 := Nat.le_trans (Nat.add_le_add hk h1) hk'
    have h3 : p - 2 ≤ p - 1 := (Nat.sub_le (p - 1) 1 : p - 1 - 1 ≤ p - 1)
    have h4 : (p - 1) + 1 ≤ p - 1 := by rw [Nat.add_comm]; exact Nat.le_trans h2 h3
    exact absurd h4 (Nat.not_succ_le_self (p - 1))

/-- 20:G17 (vi) — the class condition at one label of order `d`: `n^m = 1` exactly when `d` divides `m`, so the counts of
modes with the same observed values agree modulo the order of every observed label. -/
theorem pow_eq_one_iff_mod {x : Shell p} {d : Nat} (hd0 : 0 < d) (hd : IsPrimitive x d) (m : Nat) :
    x ^ m = 1 ↔ m % d = 0 := by
  constructor
  · intro h
    rw [pow_mod_of_pow_eq_one hd0 hd.1 m] at h
    match Nat.decEq (m % d) 0 with
    | .isTrue h0 => exact h0
    | .isFalse h0 => exact absurd h (hd.2 _ (Nat.mod_lt m hd0) (Nat.pos_of_ne_zero h0))
  · intro h
    rw [pow_mod_of_pow_eq_one hd0 hd.1 m, h, pow_zero]

/-- 20:G23 (i) — the energy of the count `k` on a cycle of `U` places, `U = p − 1` on the shell: the smaller of `k` and
`U − k`. -/
def energy (U k : Nat) : Nat :=
  match Nat.decLe k (U - k) with
  | .isTrue _ => k
  | .isFalse _ => U - k

omit [Pos p] in
theorem energy_of_le {U k : Nat} (h : k ≤ U - k) : energy U k = k := by
  unfold energy
  match Nat.decLe k (U - k) with
  | .isTrue _ => rfl
  | .isFalse h' => exact absurd h h'

omit [Pos p] in
theorem energy_of_not_le {U k : Nat} (h : ¬ k ≤ U - k) : energy U k = U - k := by
  unfold energy
  match Nat.decLe k (U - k) with
  | .isTrue h' => exact absurd h' h
  | .isFalse _ => rfl

omit [Pos p] in
/-- 20:G23 (i) — the energy changes by at most `1` when the count changes by `1`. -/
theorem energy_step {U k : Nat} (hk : k + 1 ≤ U) :
    energy U (k + 1) ≤ energy U k + 1 ∧ energy U k ≤ energy U (k + 1) + 1 := by
  have h1 : 1 ≤ U - k := FRC.Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hk)
  have hs : U - (k + 1) + 1 = U - k := FRC.Nat.sub_add_cancel h1
  have hle : U - (k + 1) ≤ U - k := (Nat.sub_le (U - k) 1 : U - k - 1 ≤ U - k)
  match Nat.decLe k (U - k), Nat.decLe (k + 1) (U - (k + 1)) with
  | .isTrue ha, .isTrue hb =>
    rw [energy_of_le ha, energy_of_le hb]
    exact ⟨Nat.le_refl _, Nat.le_trans (Nat.le_succ k) (Nat.le_succ (k + 1))⟩
  | .isTrue ha, .isFalse hb =>
    rw [energy_of_le ha, energy_of_not_le hb]
    refine ⟨Nat.le_of_lt (Nat.gt_of_not_le hb), ?_⟩
    rw [hs]; exact ha
  | .isFalse ha, .isTrue hb =>
    have h2 : U - k < k + 1 := Nat.lt_succ_of_lt (Nat.gt_of_not_le ha)
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hb hle) h2) (Nat.lt_irrefl _)
  | .isFalse ha, .isFalse hb =>
    rw [energy_of_not_le ha, energy_of_not_le hb]
    exact ⟨Nat.le_trans hle (Nat.le_succ _), Nat.le_of_eq hs.symm⟩

omit [Pos p] in
/-- 20:G23 (i) — the energy is `1`-Lipschitz in the count: for `k + t ≤ U` the energies of `k` and `k + t` differ by at most
`t`. So the energies of a class span at most the span of its counts, and the error of the energy is at most the error of the
zero label. -/
theorem energy_lipschitz {U k : Nat} : ∀ t, k + t ≤ U →
    energy U (k + t) ≤ energy U k + t ∧ energy U k ≤ energy U (k + t) + t
  | 0, _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | t + 1, h =>
    have ih := energy_lipschitz t (Nat.le_trans (Nat.le_succ (k + t)) h)
    have hs := energy_step (U := U) (k := k + t) h
    have h2 : energy U (k + t) + t ≤ energy U (k + t + 1) + (t + 1) := by
      have h' := Nat.add_le_add_right hs.2 t
      rw [Nat.add_assoc (energy U (k + t + 1)) 1 t, Nat.add_comm 1 t] at h'
      exact h'
    ⟨Nat.le_trans hs.1 (Nat.add_le_add_right ih.1 1), Nat.le_trans ih.2 h2⟩

omit [Pos p] in
/-- 20:G23 (iii) — a mode and its conjugate have one energy. -/
theorem energy_conjugate {U k : Nat} (hk : k ≤ U) : energy U (U - k) = energy U k := by
  have e : U - (U - k) = k := by
    have h0 : k + (U - k) = U := FRC.Nat.add_sub_of_le hk
    calc U - (U - k) = k + (U - k) - (U - k) := by rw [h0]
      _ = k := FRC.Nat.add_sub_cancel k (U - k)
  match Nat.decLe k (U - k) with
  | .isTrue ha =>
    rw [energy_of_le ha]
    match Nat.decLe (U - k) (U - (U - k)) with
    | .isTrue hb => rw [energy_of_le hb]; rw [e] at hb; exact Nat.le_antisymm hb ha
    | .isFalse hb => rw [energy_of_not_le hb, e]
  | .isFalse ha =>
    rw [energy_of_not_le ha]
    match Nat.decLe (U - k) (U - (U - k)) with
    | .isTrue hb => rw [energy_of_le hb]
    | .isFalse hb =>
      rw [e] at hb
      exact absurd (Nat.le_of_lt (Nat.gt_of_not_le hb)) ha

/-- 20:G23 — the count `z` lies within `r` of the count `x`: `|z − x| ≤ r`, written without subtraction. -/
def Within (z x r : Nat) : Prop := x ≤ z + r ∧ z ≤ x + r

omit [Pos p] in
/-- 20:G23 — the error of a set of counts with least `a` and largest `a + s` is `δ = ⌈s/2⌉`, the integer with
`s ≤ 2δ ≤ s + 1`: the estimate `a + δ` lies within `δ` of every count from `a` to `a + s`, and no estimate lies within less
than `δ` of both `a` and `a + s`. -/
theorem error_closed_form {a s e : Nat} (h1 : s ≤ e + e) (h2 : e + e ≤ s + 1) :
    (∀ x, a ≤ x → x ≤ a + s → Within (a + e) x e) ∧
      (∀ z r, r < e → ¬ (Within z a r ∧ Within z (a + s) r)) := by
  refine ⟨fun x hax hxs => ⟨?_, Nat.add_le_add_right hax e⟩, fun z r hr hw => ?_⟩
  · rw [Nat.add_assoc]; exact Nat.le_trans hxs (Nat.add_le_add_left h1 a)
  · have h3 : a + s ≤ a + (r + r) := by
      rw [← Nat.add_assoc]
      exact Nat.le_trans hw.2.1 (Nat.add_le_add_right hw.1.2 r)
    have h4 : s ≤ r + r := FRC.Nat.le_of_add_le_add_left h3
    have h5 : (r + 1) + (r + 1) ≤ e + e := Nat.add_le_add hr hr
    have h6 : (r + 1) + (r + 1) ≤ (r + r) + 1 := Nat.le_trans h5 (Nat.le_trans h2 (Nat.add_le_add_right h4 1))
    have h7 : (r + 1) + r ≤ r + r := Nat.le_of_succ_le_succ h6
    rw [Nat.succ_add] at h7
    exact Nat.not_succ_le_self (r + r) h7

/-- 20:G23 (ii) — a common period of the window puts a whole progression in one class: if `n^L = 1` at every label
`n = 2, …, q`, the modes of counts `k` and `k + L·t` have the same observed values. -/
theorem period_same {q L : Nat} (hL : ∀ n, 2 ≤ n → n ≤ q → (ofNat n : Shell p) ^ L = 1) (k t : Nat) :
    SameObserved p q k (k + L * t) := by
  intro n h2 hnq
  have e : (ofNat n : Shell p) ^ (k + L * t) = (ofNat n : Shell p) ^ k := by
    rw [pow_add, pow_mul, hL n h2 hnq, one_pow, mul_one]
  unfold AgreeAt
  rw [e]
  exact ⟨Iff.rfl, fun _ => rfl⟩

omit [Pos p] in
/-- 20:G23 (ii) — the progression of the counts `1 + L·t` reaches `1 + L·Q ≤ p − 2`, where `p − 3 = L·Q + R`. -/
theorem progression_top {L Q R : Nat} (h3 : 3 ≤ p) (hdiv : p - 3 = L * Q + R) : 1 + L * Q ≤ p - 2 := by
  have h := FRC.Nat.sub_add_cancel h3
  have e : p - 2 = p - 3 + 1 := by
    calc p - 2 = (p - 3 + 3) - 2 := by rw [h]
      _ = p - 3 + 1 := rfl
  rw [e, hdiv, Nat.add_comm 1 (L * Q)]
  exact Nat.add_le_add_right (Nat.le_add_right (L * Q) R) 1

/-- 20:G23 (iii) — the Subject observes the value of the centre mode at every label: `n^(2κ) = ±1 = ±n^0`. -/
theorem observed_centre (F : Frame p κ g) {n : Nat} (hn : 0 < n) (hnp : n < p) :
    Observed n ((ofNat n : Shell p) ^ (2 * κ)) := by
  have hp : 1 < p := Nat.lt_of_le_of_lt hn hnp
  match centre_value F (label_ne_zero hn hnp) with
  | .inl e => rw [e]; exact observed_one hp n
  | .inr e => rw [e]; exact observed_neg (observed_one hp n)

/-- 20:G23 (iii) — a count `k ≥ p − 1 − M` is observed: if `n^(p − 1 − k) < p`, the value `n^k` is the inverse of that
power. -/
theorem observed_large (F : Frame p κ g) {n : Nat} (hn : 0 < n) (hnp : n < p) {k : Nat} (hk : k ≤ p - 1)
    (h : n ^ (p - 1 - k) < p) : Observed n ((ofNat n : Shell p) ^ k) :=
  (observed_conjugate F hn hnp hk).2 (observed_pow h)

/-- 20:G23 (iii) — the counts near the centre are observed: if `t ≤ 2κ` and `n^t < p`, the values `n^(2κ ± t) = ±n^(±t)` are
observed. -/
theorem observed_centre_band (F : Frame p κ g) {n : Nat} (hn : 0 < n) (hnp : n < p) {t : Nat} (ht : t ≤ 2 * κ)
    (h : n ^ t < p) :
    Observed n ((ofNat n : Shell p) ^ (2 * κ + t)) ∧ Observed n ((ofNat n : Shell p) ^ (2 * κ - t)) := by
  have hb := centre_band (ofNat n : Shell p) ht
  have hpow := observed_pow (p := p) h
  match centre_value F (label_ne_zero hn hnp) with
  | .inl e =>
    rw [e] at hb
    refine ⟨?_, ?_⟩
    · rw [hb.1, one_mul]; exact hpow
    · exact observed_inv F (by rw [mul_comm]; exact hb.2) hpow
  | .inr e =>
    rw [e] at hb
    refine ⟨?_, ?_⟩
    · rw [hb.1, neg_one_mul]; exact observed_neg hpow
    · have h1 : (ofNat n : Shell p) ^ t * -((ofNat n : Shell p) ^ (2 * κ - t)) = 1 := by
        rw [← mul_neg, mul_comm, hb.2, neg_neg]
      have h2 := observed_neg (observed_inv F h1 hpow)
      rw [neg_neg] at h2
      exact h2

/-- 20:G23 (iii) — the label `2` observes every count within `M` of `0`, `2κ` or `p − 1`, where `2^M < p`. -/
theorem observed_two_near (F : Frame p κ g) {M k : Nat} (hM : 2 ^ M < p) (hk : k ≤ p - 1)
    (hnear : k ≤ M ∨ p - 1 - k ≤ M ∨ (k ≤ 2 * κ + M ∧ 2 * κ ≤ k + M)) :
    Observed 2 ((ofNat 2 : Shell p) ^ k) := by
  have hp2 : 2 < p := by
    rw [F.cap]
    exact Nat.succ_lt_succ (Nat.lt_of_lt_of_le (by decide : 1 < 4) (Nat.le_mul_of_pos_right 4 F.cap_pos))
  have hpow : ∀ {t : Nat}, t ≤ M → 2 ^ t < p := fun ht =>
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) ht) hM
  match hnear with
  | .inl h => exact observed_pow (hpow h)
  | .inr (.inl h) => exact observed_large F (by decide) hp2 hk (hpow h)
  | .inr (.inr ⟨h1, h2⟩) =>
    match Nat.lt_or_ge k (2 * κ) with
    | .inl hlt =>
      have hle : k ≤ 2 * κ := Nat.le_of_lt hlt
      have ht : 2 * κ - k ≤ M := FRC.Nat.sub_le_of_le_add (by rw [Nat.add_comm]; exact h2)
      have e : 2 * κ - (2 * κ - k) = k := by
        have h0 : k + (2 * κ - k) = 2 * κ := FRC.Nat.add_sub_of_le hle
        calc 2 * κ - (2 * κ - k) = k + (2 * κ - k) - (2 * κ - k) := by rw [h0]
          _ = k := FRC.Nat.add_sub_cancel k (2 * κ - k)
      have hb := (observed_centre_band F (by decide) hp2 (Nat.sub_le (2 * κ) k) (hpow ht)).2
      rw [e] at hb
      exact hb
    | .inr hge =>
      have ht : k - 2 * κ ≤ M := FRC.Nat.sub_le_of_le_add (by rw [Nat.add_comm]; exact h1)
      have e : 2 * κ + (k - 2 * κ) = k := FRC.Nat.add_sub_of_le hge
      have htk : k - 2 * κ ≤ 2 * κ := by
        have hk4 : k ≤ 4 * κ := by rw [← F.n_eq]; exact hk
        apply FRC.Nat.sub_le_of_le_add
        have : 4 * κ = 2 * κ + 2 * κ := by rw [← Nat.add_mul]
        rw [← this]; exact hk4
      have hb := (observed_centre_band F (by decide) hp2 htk (hpow ht)).1
      rw [e] at hb
      exact hb

/-- 20:G23 (iii) — a mode with no observed value at a label `n = 2, …, q`. -/
def Unobserved (p q k : Nat) [Pos p] : Prop :=
  ∀ n, 2 ≤ n → n ≤ q → ¬ Observed n ((ofNat n : Shell p) ^ k)

/-- 20:G23 (iii) — the counts of the modes with no observed value lie in `M + 1 ≤ k ≤ 2κ − M − 1` or
`2κ + M + 1 ≤ k ≤ p − 2 − M`: more than `M` from `0`, from `p − 1` and from `2κ`. -/
theorem unobserved_confined (F : Frame p κ g) {q M k : Nat} (hq : 2 ≤ q) (hM : 2 ^ M < p) (hk : k ≤ p - 1)
    (hb : Unobserved p q k) : M < k ∧ M < p - 1 - k ∧ (k + M < 2 * κ ∨ 2 * κ + M < k) := by
  have hno : ¬ Observed 2 ((ofNat 2 : Shell p) ^ k) := hb 2 (Nat.le_refl 2) hq
  refine ⟨?_, ?_, ?_⟩
  · match Nat.lt_or_ge M k with
    | .inl h => exact h
    | .inr h => exact absurd (observed_two_near F hM hk (.inl h)) hno
  · match Nat.lt_or_ge M (p - 1 - k) with
    | .inl h => exact h
    | .inr h => exact absurd (observed_two_near F hM hk (.inr (.inl h))) hno
  · match Nat.lt_or_ge (k + M) (2 * κ) with
    | .inl h => exact .inl h
    | .inr h1 =>
      match Nat.lt_or_ge (2 * κ + M) k with
      | .inl h => exact .inr h
      | .inr h2 => exact absurd (observed_two_near F hM hk (.inr (.inr ⟨h2, h1⟩))) hno

/-- 20:G23 (iii) — the modes with no observed value come in conjugate pairs. -/
theorem unobserved_conjugate (F : Frame p κ g) {q k : Nat} (hq : q < p) (hk : k ≤ p - 1) :
    Unobserved p q k ↔ Unobserved p q (p - 1 - k) := by
  constructor
  · intro hb n h2 hnq ho
    exact hb n h2 hnq ((observed_conjugate F (Nat.lt_of_lt_of_le (by decide) h2) (Nat.lt_of_le_of_lt hnq hq) hk).2 ho)
  · intro hb n h2 hnq ho
    exact hb n h2 hnq ((observed_conjugate F (Nat.lt_of_lt_of_le (by decide) h2) (Nat.lt_of_le_of_lt hnq hq) hk).1 ho)

/-- 20:G23 (iii) — the modes with no observed value form one class. -/
theorem unobserved_same {q k k' : Nat} (hb : Unobserved p q k) (hb' : Unobserved p q k') : SameObserved p q k k' :=
  fun n h2 hnq => ⟨⟨fun ho => absurd ho (hb n h2 hnq), fun ho => absurd ho (hb' n h2 hnq)⟩,
    fun ho => absurd ho (hb n h2 hnq)⟩

/-- 20:G23 (iii) — the class of the modes with no observed value is symmetric about `2κ`: if `k₀` is its least count, its
largest is `p − 1 − k₀`. So its zero labels span `p − 1 − 2k₀ = 2(2κ − k₀)`. -/
theorem unobserved_span (F : Frame p κ g) {q k₀ : Nat} (hq : q < p) (hk₀ : k₀ ≤ p - 1) (hb₀ : Unobserved p q k₀)
    (hmin : ∀ k, k ≤ p - 1 → Unobserved p q k → k₀ ≤ k) :
    Unobserved p q (p - 1 - k₀) ∧ ∀ k, k ≤ p - 1 → Unobserved p q k → k ≤ p - 1 - k₀ := by
  refine ⟨(unobserved_conjugate F hq hk₀).1 hb₀, fun k hk hb => ?_⟩
  have h1 : k₀ ≤ p - 1 - k := hmin (p - 1 - k) (Nat.sub_le (p - 1) k) ((unobserved_conjugate F hq hk).1 hb)
  have h2 : k₀ + k ≤ p - 1 := by
    have := Nat.add_le_add_right h1 k
    rw [FRC.Nat.sub_add_cancel hk] at this
    exact this
  exact FRC.Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact h2)

/-- 20:G23 (iii) — the modes with no observed value are symmetric about `κ` below `2κ`: since `n^(2κ − k)·n^k = n^(2κ) = ±1`,
the value `n^(2κ − k)` is a signed inverse of `n^k`, and the Subject observes both or neither. -/
theorem unobserved_reflect (F : Frame p κ g) {q k : Nat} (hq : q < p) (hk : k ≤ 2 * κ) (hb : Unobserved p q k) :
    Unobserved p q (2 * κ - k) := by
  intro n h2 hnq ho
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) h2
  have hnp : n < p := Nat.lt_of_le_of_lt hnq hq
  have hcb := (centre_band (ofNat n : Shell p) hk).2
  apply hb n h2 hnq
  match centre_value F (label_ne_zero hn hnp) with
  | .inl e => exact observed_inv F (hcb.trans e) ho
  | .inr e =>
    have h1 : -((ofNat n : Shell p) ^ (2 * κ - k)) * (ofNat n : Shell p) ^ k = 1 := by
      rw [← neg_mul, hcb, e, neg_neg]
    exact observed_inv F h1 (observed_neg ho)

/-- 20:G23 (iv) — if `2` is a primitive root, the observed values determine every mode observed at the label `2`: a mode of
count `k' < p − 1` with the same observed values has `k' = k`. -/
theorem primitive_two_determined (F : Frame p κ g) (h2 : IsPrimitive (ofNat 2 : Shell p) (p - 1)) {q : Nat}
    (hq : 2 ≤ q) {k k' : Nat} (hk : k < p - 1) (hk' : k' < p - 1) (ho : Observed 2 ((ofNat 2 : Shell p) ^ k))
    (hs : SameObserved p q k k') : k = k' :=
  have F2 : Frame p κ (ofNat 2 : Shell p) := ⟨F.cap, F.cap_pos, h2⟩
  F2.pow_inj hk hk' ((hs 2 (Nat.le_refl 2) hq).2 ho)

/-- 20:G23 (iv) — if `2` is a primitive root, the observed values determine each mode whose count lies within `M` of `0`,
`2κ` or `p − 1`, where `2^M < p`. -/
theorem primitive_two_near_determined (F : Frame p κ g) (h2 : IsPrimitive (ofNat 2 : Shell p) (p - 1)) {q M : Nat}
    (hq : 2 ≤ q) (hM : 2 ^ M < p) {k k' : Nat} (hk : k < p - 1) (hk' : k' < p - 1)
    (hnear : k ≤ M ∨ p - 1 - k ≤ M ∨ (k ≤ 2 * κ + M ∧ 2 * κ ≤ k + M)) (hs : SameObserved p q k k') : k = k' :=
  primitive_two_determined F h2 hq hk hk' (observed_two_near F hM (Nat.le_of_lt hk) hnear) hs

end observed20261219

end FRC.Horizon
