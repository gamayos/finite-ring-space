import FrcCore.Theme.KurepaPermDer

/-!
# FrcCore.Theme.KurepaPermCycle — the single cycles on `n` states number `(n - 1)!` (24-kurepa)

A permutation on `n ≥ 1` states is a single cycle when its walk from the state `0` does not return before `n` steps.
The insertion of the last state after a state `j < n` keeps a single cycle single, and no other insertion gives
one (`single_ins`, `single_of_ins`). The single cycles on `n + 1` states therefore number `n!`
(`count_single`), and a single cycle on at least two states has no fixed state (`single_no_fix`). No axioms.
-/

namespace FRC

namespace Kurepa

/-- The state after `k` steps of the walk of the permutation from the state `x`. -/
def iter (σ : List Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => nth σ (iter σ k x)

theorem iter_lt {n : Nat} {σ : List Nat} (h : IsLaw n σ) {x : Nat} (hx : x < n) : ∀ k, iter σ k x < n
  | 0 => hx
  | k + 1 => h.2.1 _ (iter_lt h hx k)

theorem iter_add (σ : List Nat) (a x : Nat) : ∀ d, iter σ (a + d) x = iter σ d (iter σ a x)
  | 0 => rfl
  | d + 1 => congrArg (nth σ) (iter_add σ a x d)

theorem iter_inj {n : Nat} {σ : List Nat} (h : IsLaw n σ) {x y : Nat} (hx : x < n) (hy : y < n) :
    ∀ k, iter σ k x = iter σ k y → x = y
  | 0, e => e
  | k + 1, e => iter_inj h hx hy k (h.2.2 _ _ (iter_lt h hx k) (iter_lt h hy k) e)

/-- If the walk is at the same state after `a` and after `d + a` steps, it is at `0` after `d` steps. -/
theorem iter_cancel {n : Nat} {σ : List Nat} (h : IsLaw n σ) (hn : 0 < n) {d a : Nat}
    (e : iter σ (d + a) 0 = iter σ a 0) : iter σ d 0 = 0 :=
  iter_inj h (iter_lt h hn d) hn a ((iter_add σ d 0 a).symm.trans e)

/-- A single cycle on `n` states: the walk from the state `0` does not return before `n` steps. -/
@[reducible] def Single (n : Nat) (σ : List Nat) : Prop := ∀ k, k < n → 0 < k → iter σ k 0 ≠ 0

/-- Before its first return the walk visits no state twice. -/
theorem walk_no_repeat {n : Nat} {σ : List Nat} (h : IsLaw n σ) (hn : 0 < n) {B : Nat}
    (hB : ∀ d, d < B → 0 < d → iter σ d 0 ≠ 0) :
    ∀ i i', i < B → i' < B → iter σ i 0 = iter σ i' 0 → i = i' := by
  have aux : ∀ i i', i ≤ i' → i' < B → iter σ i 0 = iter σ i' 0 → i = i' := fun i i' hle hi' e => by
    obtain ⟨d, hd⟩ := Nat.le.dest hle
    cases d with
    | zero => exact hd
    | succ d' =>
      have e' : iter σ (d' + 1 + i) 0 = iter σ i 0 := by
        rw [Nat.add_comm (d' + 1) i, hd]; exact e.symm
      have hle' : d' + 1 ≤ i' := by
        rw [← hd]; exact Nat.le_add_left (d' + 1) i
      exact absurd (iter_cancel h hn e') (hB (d' + 1) (Nat.lt_of_le_of_lt hle' hi') (Nat.zero_lt_succ d'))
  intro i i' hi hi' e
  cases Nat.le_total i i' with
  | inl hle => exact aux i i' hle hi' e
  | inr hle => exact (aux i' i hle hi e.symm).symm

theorem walk_bound {n : Nat} {σ : List Nat} (h : IsLaw n σ) (hn : 0 < n) (m : Nat) :
    ∀ e, Pigeonhole.mem e (Shell.imageList (fun i => iter σ i 0) m) → e < n := fun e he =>
  match Shell.mem_imageList he with
  | ⟨i, _, ei⟩ => by
    have h1 := iter_lt h hn i
    rw [show iter σ i 0 = e from ei] at h1
    exact h1

/-- The walk of a permutation on `n` states returns to the state `0` within `n` steps. -/
theorem walk_returns {n : Nat} {σ : List Nat} (h : IsLaw n σ) (hn : 0 < n) :
    ∃ r, 0 < r ∧ r ≤ n ∧ iter σ r 0 = 0 :=
  match least_or_none (fun d => 0 < d ∧ iter σ d 0 = 0) (fun _ => inferInstance) (n + 1) with
  | Or.inr ⟨r, hr, ⟨hpos, hw⟩, _⟩ => ⟨r, hpos, Nat.le_of_lt_succ hr, hw⟩
  | Or.inl hnone => by
    have hinj := walk_no_repeat h hn (B := n + 1) (fun d hd hpos e => hnone d hd ⟨hpos, e⟩)
    have hnd := Shell.imageList_nodup (σ := fun i => iter σ i 0) hinj (Nat.le_refl (n + 1))
    have hle := Pigeonhole.length_le_of_nodup_lt n _ hnd (walk_bound h hn (n + 1))
    rw [Shell.imageList_length] at hle
    exact absurd hle (Nat.not_succ_le_self n)

/-- The walk of a single cycle visits every state before `n` steps. -/
theorem single_surj {n : Nat} {σ : List Nat} (h : IsLaw n σ) (hn : 0 < n) (hs : Single n σ) {x : Nat}
    (hx : x < n) : ∃ t, t < n ∧ iter σ t 0 = x := by
  have hinj := walk_no_repeat h hn (B := n) hs
  have hnd := Shell.imageList_nodup (σ := fun i => iter σ i 0) hinj (Nat.le_refl n)
  exact Shell.mem_imageList (Pigeonhole.mem_of_nodup_of_length_lt n _ hnd (walk_bound h hn n)
    (Shell.imageList_length _ n) x hx)

/-- Before its first visit to `j`, the walk of the inserted permutation is the walk of the old permutation. -/
theorem walk_prefix {n j : Nat} {σ : List Nat} (h : IsLaw n σ) (hn : 0 < n) :
    ∀ k, (∀ i, i < k → iter σ i 0 ≠ j) → iter (insAt σ n j) k 0 = iter σ k 0
  | 0, _ => rfl
  | k + 1, hk => by
    show nth (insAt σ n j) (iter (insAt σ n j) k 0) = nth σ (iter σ k 0)
    rw [walk_prefix h hn k (fun i hi => hk i (Nat.lt_succ_of_lt hi))]
    exact nth_ins_other h.1 (iter_lt h hn k) (hk k (Nat.lt_succ_self k))

/-- After its first visit to `j`, at the step `t`, the walk of the inserted permutation is one step behind the walk of
the old permutation, until the old walk visits `j` again. -/
theorem walk_suffix {n j t : Nat} {σ : List Nat} (h : IsLaw n σ) (hn : 0 < n) (hj : j < n)
    (ht : iter σ t 0 = j) (hpre : ∀ i, i < t → iter σ i 0 ≠ j) :
    ∀ k, t < k → (∀ i, t < i → i < k → iter σ i 0 ≠ j) → iter (insAt σ n j) (k + 1) 0 = iter σ k 0
  | 0, hk, _ => absurd hk (Nat.not_lt_zero t)
  | k + 1, hk, hmid => by
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
    | inl hlt =>
      show nth (insAt σ n j) (iter (insAt σ n j) (k + 1) 0) = nth σ (iter σ k 0)
      rw [walk_suffix h hn hj ht hpre k hlt (fun i hi hik => hmid i hi (Nat.lt_succ_of_lt hik))]
      exact nth_ins_other h.1 (iter_lt h hn k) (hmid k hlt (Nat.lt_succ_self k))
    | inr he =>
      have e1 : iter (insAt σ n j) k 0 = j := by
        rw [← he]; exact (walk_prefix h hn t hpre).trans ht
      show nth (insAt σ n j) (nth (insAt σ n j) (iter (insAt σ n j) k 0)) = nth σ (iter σ k 0)
      rw [e1, nth_ins_self h.1 (Nat.le_of_lt hj), nth_ins_top h.1 (Nat.ne_of_lt hj), ← he, ht]

/-- The insertion of the last state after a state `j < n` of a single cycle is a single cycle. -/
theorem single_ins {n j : Nat} {σ : List Nat} (h : IsLaw n σ) (hn : 0 < n) (hs : Single n σ) (hj : j < n) :
    Single (n + 1) (insAt σ n j) := by
  obtain ⟨t, ht, hwt⟩ := single_surj h hn hs hj
  have hinj := walk_no_repeat h hn (B := n) hs
  have huniq : ∀ i, i < n → i ≠ t → iter σ i 0 ≠ j := fun i hi hne e =>
    hne (hinj i t hi ht (e.trans hwt.symm))
  have hpre : ∀ i, i < t → iter σ i 0 ≠ j := fun i hi => huniq i (Nat.lt_trans hi ht) (Nat.ne_of_lt hi)
  intro k hk hpos
  cases Nat.lt_or_ge t k with
  | inr hle =>
    rw [walk_prefix h hn k (fun i hi => hpre i (Nat.lt_of_lt_of_le hi hle))]
    exact hs k (Nat.lt_of_le_of_lt hle ht) hpos
  | inl hlt =>
    cases k with
    | zero => exact absurd hlt (Nat.not_lt_zero t)
    | succ k' =>
      have hk' : k' < n := Nat.lt_of_succ_lt_succ hk
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
      | inl hlt' =>
        rw [walk_suffix h hn hj hwt hpre k' hlt'
          (fun i hi hik => huniq i (Nat.lt_trans hik hk') (Nat.ne_of_gt hi))]
        exact hs k' hk' (Nat.lt_of_le_of_lt (Nat.zero_le t) hlt')
      | inr he =>
        show nth (insAt σ n j) (iter (insAt σ n j) k' 0) ≠ 0
        rw [← he, walk_prefix h hn t hpre, hwt, nth_ins_self h.1 (Nat.le_of_lt hj)]
        exact Nat.ne_of_gt hn

/-- A single cycle on `n + 1` states is the insertion of the last state after a state `j < n` of a single
cycle on `n` states. -/
theorem single_of_ins {n j : Nat} {σ : List Nat} (h : IsLaw n σ) (hn : 0 < n) (hj : j ≤ n)
    (hs : Single (n + 1) (insAt σ n j)) : j < n ∧ Single n σ := by
  have hjn : j < n := by
    cases Nat.lt_or_eq_of_le hj with
    | inl hlt => exact hlt
    | inr he =>
      obtain ⟨r, hr, hrn, hw⟩ := walk_returns h hn
      have e := walk_prefix (j := j) h hn r (fun i _ => by rw [he]; exact Nat.ne_of_lt (iter_lt h hn i))
      exact absurd (e.trans hw) (hs r (Nat.lt_succ_of_le hrn) hr)
  refine ⟨hjn, fun k hk hpos hwk => ?_⟩
  cases least_or_none (fun d => 0 < d ∧ iter σ d 0 = 0) (fun _ => inferInstance) (k + 1) with
  | inl hnone => exact hnone k (Nat.lt_succ_self k) ⟨hpos, hwk⟩
  | inr hex =>
    obtain ⟨r, hr, ⟨hrpos, hwr⟩, hmin⟩ := hex
    have hrk : r ≤ k := Nat.le_of_lt_succ hr
    have hinj := walk_no_repeat h hn (B := r) (fun d hd hpos' e => hmin d hd ⟨hpos', e⟩)
    cases least_or_none (fun i => iter σ i 0 = j) (fun _ => inferInstance) r with
    | inl hno =>
      exact hs r (Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt hrk hk)) hrpos ((walk_prefix h hn r hno).trans hwr)
    | inr hex2 =>
      obtain ⟨t, ht, hwt, hmin2⟩ := hex2
      have e := walk_suffix h hn hjn hwt hmin2 r ht
        (fun i hi hir ei => Nat.ne_of_gt hi (hinj i t hir ht (ei.trans hwt.symm)))
      exact hs (r + 1) (Nat.succ_lt_succ (Nat.lt_of_le_of_lt hrk hk)) (Nat.zero_lt_succ r) (e.trans hwr)

/-! ### The count of the single cycles -/

instance decSingle (n : Nat) (σ : List Nat) : Decidable (Single n σ) :=
  inferInstanceAs (Decidable (∀ k, k < n → 0 < k → iter σ k 0 ≠ 0))

/-- The indicator of a single cycle. -/
def sI (σ : List Nat) : Nat := if Single σ.length σ then 1 else 0

theorem sI_pos {n : Nat} {σ : List Nat} (hl : σ.length = n) (h : Single n σ) : sI σ = 1 :=
  ite_eq_left (by rw [hl]; exact h)

theorem sI_neg {n : Nat} {σ : List Nat} (hl : σ.length = n) (h : ¬ Single n σ) : sI σ = 0 :=
  ite_eq_right (by rw [hl]; exact h)

theorem sI_ins {n j : Nat} {σ : List Nat} (h : IsLaw n σ) (hn : 0 < n) (hj : j < n) :
    sI (insAt σ n j) = sI σ :=
  match decSingle n σ with
  | isTrue hs => (sI_pos (length_insAt h.1 j) (single_ins h hn hs hj)).trans (sI_pos h.1 hs).symm
  | isFalse hs =>
    (sI_neg (length_insAt h.1 j) (fun hτ => hs (single_of_ins h hn (Nat.le_of_lt hj) hτ).2)).trans
      (sI_neg h.1 hs).symm

theorem sI_ins_last {n : Nat} {σ : List Nat} (h : IsLaw n σ) (hn : 0 < n) : sI (insAt σ n n) = 0 :=
  sI_neg (length_insAt h.1 n) (fun hτ => Nat.lt_irrefl n (single_of_ins h hn (Nat.le_refl n) hτ).1)

theorem sumN_const (c : Nat) : ∀ k, sumN (fun _ => c) k = k * c
  | 0 => (Nat.zero_mul c).symm
  | k + 1 => by
    show sumN (fun _ => c) k + c = (k + 1) * c
    rw [sumN_const c k, Nat.succ_mul]

theorem sumN_zero {φ : Nat → Nat} : ∀ k, (∀ i, i < k → φ i = 0) → sumN φ k = 0
  | 0, _ => rfl
  | k + 1, h => by
    show sumN φ k + φ k = 0
    rw [sumN_zero k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

/-- Of the `n + 1` insertions of the last state into a permutation on `n ≥ 1` states, `n` are single cycles if the permutation
is one, and none otherwise. -/
theorem single_sum {n : Nat} {σ : List Nat} (h : IsLaw n σ) (hn : 0 < n) :
    sumN (fun j => sI (insAt σ n j)) (n + 1) = n * sI σ := by
  show sumN (fun j => sI (insAt σ n j)) n + sI (insAt σ n n) = n * sI σ
  rw [sI_ins_last h hn, Nat.add_zero, sumN_congr n (fun j hj => sI_ins h hn hj)]
  exact sumN_const (sI σ) n

/-- The number of single cycles on `n` states. -/
def S (n : Nat) : Nat := sumL sI (laws n)

theorem S_step (n : Nat) : S (n + 2) = (n + 1) * S (n + 1) :=
  (sumL_lawsStep sI (n + 1) (laws (n + 1))).trans
    ((sumL_congr (laws (n + 1))
        (fun σ m => single_sum (laws_sound (n + 1) σ m) (Nat.zero_lt_succ n))).trans
      (sumL_mul (n + 1) sI (laws (n + 1))))

theorem S_one : S 1 = 1 := by decide

/-- 24:D3, 24:D7, the count: the single cycles on `n + 1` states number `n!`. -/
theorem count_single : ∀ n, S (n + 1) = fact n
  | 0 => S_one
  | n + 1 => (S_step n).trans (congrArg (fun x => (n + 1) * x) (count_single n))

/-- 24:D7: A single cycle on at least two states has no fixed state. -/
theorem single_no_fix {n : Nat} {σ : List Nat} (h : IsLaw n σ) (hn : 2 ≤ n) (hs : Single n σ) :
    fixes σ = 0 := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn
  rw [fixes_eq h.1]
  apply sumN_zero
  intro x hx
  apply ind_ne
  intro hfix
  obtain ⟨t, _, hwt⟩ := single_surj h hn0 hs hx
  have e : iter σ (1 + t) 0 = iter σ t 0 := by
    rw [Nat.add_comm 1 t]
    show nth σ (iter σ t 0) = iter σ t 0
    rw [hwt]; exact hfix
  exact hs 1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hn) (Nat.zero_lt_succ 0) (iter_cancel h hn0 e)

end Kurepa

end FRC
