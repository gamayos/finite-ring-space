import FrcCore.Theme.KurepaWilson

/-!
# FrcCore.Theme.KurepaPerm — the permutations on `n` states and their counts, first stage (24-kurepa)

The count of the permutations with no fixed state has the recurrence `der (n + 2) = (n + 1) (der (n + 1) + der n)`. On
every shell it is the residue `DS n` of the paper's alternating recurrence (`der_eq`), so the left factorial of an
odd cardinality is the count `der (p - 1)` on the shell (24:D1). The permutations on `n` states are enumerated by the
insertion of the last state into a cycle. The enumeration is exact (second stage): every member is a permutation, every
permutation is a member, no member occurs twice, and the permutations number `n!` (`laws_exact`). The counts of the permutations with no
fixed state and of the single cycles are in `KurepaPermFix.lean` and `KurepaPermCycle.lean`. No axioms.
-/

namespace FRC

namespace Kurepa

/-- The number of permutations on `n` states with no fixed state, by the recurrence of the count. -/
def der : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1) * (der (n + 1) + der n)

section shell

variable {p : Nat} [Pos p]

theorem der_alg (a x y s : Shell p) (h : x = a * y + s) : (a + 1) * x + s * -1 = a * x + a * y := by
  have e : x + -s = a * y := by rw [h, Shell.add_assoc, Shell.add_neg, Shell.add_zero]
  rw [Shell.right_distrib, Shell.one_mul, ← Shell.mul_neg, Shell.mul_one, Shell.add_assoc, e]

/-- On every shell the count `der` satisfies the alternating recurrence `D (n+1) = (n+1) D n + (-1)^(n+1)`. -/
theorem der_step : ∀ n, (Shell.ofNat (der (n + 1)) : Shell p) =
    Shell.ofNat (n + 1) * Shell.ofNat (der n) + (-1 : Shell p) ^ (n + 1)
  | 0 => by
    show (0 : Shell p) = (1 : Shell p) * 1 + (-1 : Shell p) ^ (0 + 1)
    rw [Shell.pow_succ, Shell.pow_zero, Shell.one_mul, Shell.one_mul, Shell.add_neg]
  | n + 1 => by
    have ih := der_step n
    have e1 : (Shell.ofNat ((n + 1) * (der (n + 1) + der n)) : Shell p) =
        Shell.ofNat (n + 1) * Shell.ofNat (der (n + 1)) + Shell.ofNat (n + 1) * Shell.ofNat (der n) := by
      rw [← ofNat_mul', ← ofNat_add' (der (n + 1)) (der n), Shell.left_distrib]
    have e2 : (Shell.ofNat (n + 1 + 1) : Shell p) = Shell.ofNat (n + 1) + 1 := (ofNat_add' (n + 1) 1).symm
    show (Shell.ofNat ((n + 1) * (der (n + 1) + der n)) : Shell p) =
      Shell.ofNat (n + 1 + 1) * Shell.ofNat (der (n + 1)) + (-1 : Shell p) ^ (n + 1 + 1)
    rw [e1, e2, Shell.pow_succ]
    exact (der_alg _ _ _ _ ih).symm

/-- The count `der n` is the residue `DS n` on every shell. -/
theorem der_eq : ∀ n, (Shell.ofNat (der n) : Shell p) = DS n
  | 0 => rfl
  | n + 1 => (der_step n).trans
      (congrArg (fun z => Shell.ofNat (n + 1) * z + (-1 : Shell p) ^ (n + 1)) (der_eq n))

/-- 24:D1 in the count: on an odd cardinality `p = q + 1`, `K p ≡ der q (mod p)`. -/
theorem left_factorial_count {q : Nat} (hq : q + 1 = p) (hodd : p % 2 = 1) : K p % p = der q % p :=
  Shell.val_injective ((left_factorial_is_derangement hq hodd).trans (der_eq q).symm)

end shell

/-! ### Lists of values -/

/-- The value of a permutation at the state `i`: the `i`-th entry of the list, and `0` beyond its end. Lean's own
`List.getD` depends on `propext`, so the module reads a list by this recursion. -/
def nth : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, i + 1 => nth l i

theorem length_app {α : Type} : ∀ (l l' : List α), (l ++ l').length = l.length + l'.length
  | [], _ => (Nat.zero_add _).symm
  | _ :: l, l' => (congrArg (fun k => k + 1) (length_app l l')).trans (Nat.add_right_comm _ _ _)

theorem nth_app_left : ∀ (l l' : List Nat) (i : Nat), i < l.length → nth (l ++ l') i = nth l i
  | [], _, i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, _, 0, _ => rfl
  | _ :: l, l', i + 1, h => nth_app_left l l' i (Nat.lt_of_succ_lt_succ h)

theorem nth_app_right : ∀ (l : List Nat) (x : Nat), nth (l ++ [x]) l.length = x
  | [], _ => rfl
  | _ :: l, x => nth_app_right l x

theorem length_set : ∀ (l : List Nat) (j v : Nat), (l.set j v).length = l.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: l, j + 1, v => congrArg (fun k => k + 1) (length_set l j v)

theorem nth_set_eq : ∀ (l : List Nat) (j v : Nat), j < l.length → nth (l.set j v) j = v
  | [], j, _, h => absurd h (Nat.not_lt_zero j)
  | _ :: _, 0, _, _ => rfl
  | _ :: l, j + 1, v, h => nth_set_eq l j v (Nat.lt_of_succ_lt_succ h)

theorem nth_set_ne : ∀ (l : List Nat) (j v i : Nat), i ≠ j → nth (l.set j v) i = nth l i
  | [], _, _, _, _ => rfl
  | _ :: _, 0, _, 0, h => absurd rfl h
  | _ :: _, 0, _, _ + 1, _ => rfl
  | _ :: _, _ + 1, _, 0, _ => rfl
  | _ :: l, j + 1, v, i + 1, h => nth_set_ne l j v i (fun e => h (congrArg (fun k => k + 1) e))

/-- Two lists of the same length with the same values are equal. -/
theorem ext_nth : ∀ (l l' : List Nat), l.length = l'.length → (∀ i, i < l.length → nth l i = nth l' i) → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => absurd h.symm (Nat.succ_ne_zero _)
  | _ :: _, [], h, _ => absurd h (Nat.succ_ne_zero _)
  | x :: l, y :: l', h, hn => by
    have e0 : x = y := hn 0 (Nat.zero_lt_succ _)
    have et : l = l' := ext_nth l l' (Nat.succ.inj h) (fun i hi => hn (i + 1) (Nat.succ_lt_succ hi))
    rw [e0, et]

/-- The list of the values `f 0, …, f (k - 1)`. -/
def tab (f : Nat → Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => tab f k ++ [f k]

theorem length_tab (f : Nat → Nat) : ∀ k, (tab f k).length = k
  | 0 => rfl
  | k + 1 => (length_app (tab f k) [f k]).trans (congrArg (fun m => m + 1) (length_tab f k))

theorem nth_tab (f : Nat → Nat) : ∀ k i, i < k → nth (tab f k) i = f i
  | 0, i, h => absurd h (Nat.not_lt_zero i)
  | k + 1, i, h => by
    show nth (tab f k ++ [f k]) i = f i
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl hlt =>
      rw [nth_app_left (tab f k) [f k] i (by rw [length_tab]; exact hlt)]
      exact nth_tab f k i hlt
    | inr he =>
      have e := nth_app_right (tab f k) (f k)
      rw [length_tab] at e
      rw [he]; exact e

/-! ### Permutations -/

/-- A permutation on `n` states: a list of `n` values below `n`, no value twice. -/
@[reducible] def IsLaw (n : Nat) (σ : List Nat) : Prop :=
  σ.length = n ∧ (∀ i, i < n → nth σ i < n) ∧ (∀ i j, i < n → j < n → nth σ i = nth σ j → i = j)

theorem isLaw_nil : IsLaw 0 [] :=
  ⟨rfl, fun i h => absurd h (Nat.not_lt_zero i), fun i _ h _ _ => absurd h (Nat.not_lt_zero i)⟩

/-- A permutation takes every value: the pigeonhole of the core. -/
theorem law_surj {n : Nat} {τ : List Nat} (h : IsLaw n τ) {v : Nat} (hv : v < n) : ∃ j, j < n ∧ nth τ j = v :=
  Shell.mem_imageList (Pigeonhole.mem_of_nodup_of_length_lt n (Shell.imageList (nth τ) n)
    (Shell.imageList_nodup h.2.2 (Nat.le_refl n))
    (fun _ he => match Shell.mem_imageList he with
      | ⟨j, hj, ej⟩ => ej ▸ h.2.1 j hj)
    (Shell.imageList_length (nth τ) n) v hv)

/-- The permutation on `n + 1` states that inserts the last state `n` after the state `j` in the cycle of `j`; at
`j = n` the last state is a fixed state. A permutation is the list of its values. -/
def insAt (σ : List Nat) (n j : Nat) : List Nat :=
  if j = n then σ ++ [n] else σ.set j n ++ [nth σ j]

theorem insAt_last (σ : List Nat) (n : Nat) : insAt σ n n = σ ++ [n] := ite_eq_left rfl

theorem insAt_inner (σ : List Nat) {n j : Nat} (h : j ≠ n) : insAt σ n j = σ.set j n ++ [nth σ j] :=
  ite_eq_right h

theorem length_insAt {σ : List Nat} {n : Nat} (hl : σ.length = n) (j : Nat) : (insAt σ n j).length = n + 1 :=
  match Nat.decEq j n with
  | isTrue e => by
    rw [e, insAt_last]
    exact (length_app σ [n]).trans (congrArg (fun k => k + 1) hl)
  | isFalse e => by
    rw [insAt_inner σ e]
    exact (length_app (σ.set j n) [nth σ j]).trans (congrArg (fun k => k + 1) ((length_set σ j n).trans hl))

/-- The inserted permutation sends `j` to the last state. -/
theorem nth_ins_self {σ : List Nat} {n : Nat} (hl : σ.length = n) {j : Nat} (hj : j ≤ n) :
    nth (insAt σ n j) j = n :=
  match Nat.decEq j n with
  | isTrue e => by
    rw [e, insAt_last]
    have h := nth_app_right σ n
    rw [hl] at h; exact h
  | isFalse e => by
    have hlt : j < n := Nat.lt_of_le_of_ne hj e
    rw [insAt_inner σ e, nth_app_left (σ.set j n) [nth σ j] j (by rw [length_set, hl]; exact hlt)]
    exact nth_set_eq σ j n (by rw [hl]; exact hlt)

/-- The inserted permutation keeps the value at every other state below `n`. -/
theorem nth_ins_other {σ : List Nat} {n : Nat} (hl : σ.length = n) {j i : Nat} (hi : i < n) (hij : i ≠ j) :
    nth (insAt σ n j) i = nth σ i :=
  match Nat.decEq j n with
  | isTrue e => by
    rw [e, insAt_last]
    exact nth_app_left σ [n] i (by rw [hl]; exact hi)
  | isFalse e => by
    rw [insAt_inner σ e, nth_app_left (σ.set j n) [nth σ j] i (by rw [length_set, hl]; exact hi)]
    exact nth_set_ne σ j n i hij

/-- The inserted permutation sends the last state to the old value at `j`, for `j < n`. -/
theorem nth_ins_top {σ : List Nat} {n : Nat} (hl : σ.length = n) {j : Nat} (hj : j ≠ n) :
    nth (insAt σ n j) n = nth σ j := by
  rw [insAt_inner σ hj]
  have h := nth_app_right (σ.set j n) (nth σ j)
  rw [length_set, hl] at h; exact h

/-- At a state `i ≠ j` the inserted permutation has a value of the old permutation, at the state `c`. -/
theorem ins_other {σ : List Nat} {n j : Nat} (hl : σ.length = n) (hj : j ≤ n) {i : Nat} (hi : i < n + 1)
    (hij : i ≠ j) : ∃ c, c < n ∧ nth (insAt σ n j) i = nth σ c ∧ (i < n → c = i) ∧ (i = n → c = j) :=
  match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
  | Or.inl hlt => ⟨i, hlt, nth_ins_other hl hlt hij, fun _ => rfl, fun e => absurd e (Nat.ne_of_lt hlt)⟩
  | Or.inr he => by
    have hjn : j ≠ n := fun e => hij (he.trans e.symm)
    refine ⟨j, Nat.lt_of_le_of_ne hj hjn, ?_, fun hlt => absurd he (Nat.ne_of_lt hlt), fun _ => rfl⟩
    rw [he]; exact nth_ins_top hl hjn

/-- The insertion of the last state into a permutation on `n` states is a permutation on `n + 1` states. -/
theorem insAt_law {n j : Nat} {σ : List Nat} (h : IsLaw n σ) (hj : j ≤ n) : IsLaw (n + 1) (insAt σ n j) := by
  obtain ⟨hl, hv, hinj⟩ := h
  refine ⟨length_insAt hl j, fun i hi => ?_, fun i i' hi hi' e => ?_⟩
  · cases Nat.decEq i j with
    | isTrue ei => rw [ei, nth_ins_self hl hj]; exact Nat.lt_succ_self n
    | isFalse ei =>
      obtain ⟨c, hc, ec, _, _⟩ := ins_other hl hj hi ei
      rw [ec]; exact Nat.lt_succ_of_lt (hv c hc)
  · cases Nat.decEq i j with
    | isTrue ei =>
      cases Nat.decEq i' j with
      | isTrue ei' => exact ei.trans ei'.symm
      | isFalse ei' =>
        obtain ⟨c, hc, ec, _, _⟩ := ins_other hl hj hi' ei'
        rw [ei, nth_ins_self hl hj, ec] at e
        exact absurd (hv c hc) (by rw [← e]; exact Nat.lt_irrefl n)
    | isFalse ei =>
      obtain ⟨c, hc, ec, c1, c2⟩ := ins_other hl hj hi ei
      cases Nat.decEq i' j with
      | isTrue ei' =>
        rw [ei', nth_ins_self hl hj, ec] at e
        exact absurd (hv c hc) (by rw [e]; exact Nat.lt_irrefl n)
      | isFalse ei' =>
        obtain ⟨c', hc', ec', c1', c2'⟩ := ins_other hl hj hi' ei'
        rw [ec, ec'] at e
        have ecc : c = c' := hinj c c' hc hc' e
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
        | inl hlt =>
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi') with
          | inl hlt' => exact (c1 hlt).symm.trans (ecc.trans (c1' hlt'))
          | inr he' => exact absurd ((c1 hlt).symm.trans (ecc.trans (c2' he'))) ei
        | inr he =>
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi') with
          | inl hlt' => exact absurd ((c1' hlt').symm.trans (ecc.symm.trans (c2 he))) ei'
          | inr he' => exact he.trans he'.symm

/-- The insertion determines the permutation and the place: it is one to one. -/
theorem insAt_inj {n j j' : Nat} {σ σ' : List Nat} (h : IsLaw n σ) (h' : IsLaw n σ') (hj : j ≤ n) (hj' : j' ≤ n)
    (e : insAt σ n j = insAt σ' n j') : σ = σ' ∧ j = j' := by
  have hτ := insAt_law h hj
  have e1 : nth (insAt σ n j) j = n := nth_ins_self h.1 hj
  have e2 : nth (insAt σ n j) j' = n := by rw [e]; exact nth_ins_self h'.1 hj'
  have ej : j = j' := hτ.2.2 j j' (Nat.lt_succ_of_le hj) (Nat.lt_succ_of_le hj') (e1.trans e2.symm)
  refine ⟨ext_nth σ σ' (h.1.trans h'.1.symm) (fun i hi => ?_), ej⟩
  rw [h.1] at hi
  rw [← ej] at e
  cases Nat.decEq i j with
  | isTrue ei =>
    have hjn : j ≠ n := fun en => Nat.ne_of_lt hi (ei.trans en)
    rw [ei, ← nth_ins_top h.1 hjn, e]; exact nth_ins_top h'.1 hjn
  | isFalse ei =>
    rw [← nth_ins_other h.1 hi ei, e]; exact nth_ins_other h'.1 hi ei

/-- The old permutation read from the new one: the value at `j` is the new value at the last state. -/
def splitFun (τ : List Nat) (n j i : Nat) : Nat := if i = j then nth τ n else nth τ i

theorem splitFun_self (τ : List Nat) (n j : Nat) : splitFun τ n j j = nth τ n := ite_eq_left rfl

theorem splitFun_other (τ : List Nat) (n : Nat) {j i : Nat} (h : i ≠ j) : splitFun τ n j i = nth τ i :=
  ite_eq_right h

/-- Every permutation on `n + 1` states is the insertion of the last state into a permutation on `n` states. -/
theorem law_split {n : Nat} {τ : List Nat} (h : IsLaw (n + 1) τ) :
    ∃ σ j, IsLaw n σ ∧ j ≤ n ∧ τ = insAt σ n j := by
  obtain ⟨j, hj, hjn⟩ := law_surj h (Nat.lt_succ_self n)
  obtain ⟨hl, hv, hinj⟩ := h
  have hjle : j ≤ n := Nat.le_of_lt_succ hj
  have key : ∀ i, i < n → ∃ c, c < n + 1 ∧ c ≠ j ∧ splitFun τ n j i = nth τ c ∧ (i ≠ j → c = i) ∧
      (i = j → c = n) := fun i hi =>
    match Nat.decEq i j with
    | isTrue e => ⟨n, Nat.lt_succ_self n, fun en => Nat.ne_of_lt hi (e.trans en.symm),
        by rw [e]; exact splitFun_self τ n j, fun ne => absurd e ne, fun _ => rfl⟩
    | isFalse e => ⟨i, Nat.lt_succ_of_lt hi, e, splitFun_other τ n e, fun _ => rfl, fun ei => absurd ei e⟩
  have hlt : (tab (splitFun τ n j) n).length = n := length_tab (splitFun τ n j) n
  refine ⟨tab (splitFun τ n j) n, j, ⟨hlt, fun i hi => ?_, fun i i' hi hi' e => ?_⟩, hjle, ?_⟩
  · rw [nth_tab (splitFun τ n j) n i hi]
    obtain ⟨c, hc, hcj, ec, _, _⟩ := key i hi
    rw [ec]
    exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (hv c hc)) (fun en => hcj (hinj c j hc hj (en.trans hjn.symm)))
  · rw [nth_tab (splitFun τ n j) n i hi, nth_tab (splitFun τ n j) n i' hi'] at e
    obtain ⟨c, hc, _, ec, c1, c2⟩ := key i hi
    obtain ⟨c', hc', _, ec', c1', c2'⟩ := key i' hi'
    rw [ec, ec'] at e
    have ecc : c = c' := hinj c c' hc hc' e
    cases Nat.decEq i j with
    | isTrue ei =>
      cases Nat.decEq i' j with
      | isTrue ei' => exact ei.trans ei'.symm
      | isFalse ei' => exact absurd ((c1' ei').symm.trans (ecc.symm.trans (c2 ei))) (Nat.ne_of_lt hi')
    | isFalse ei =>
      cases Nat.decEq i' j with
      | isTrue ei' => exact absurd ((c1 ei).symm.trans (ecc.trans (c2' ei'))) (Nat.ne_of_lt hi)
      | isFalse ei' => exact (c1 ei).symm.trans (ecc.trans (c1' ei'))
  · apply ext_nth τ _ (hl.trans (length_insAt hlt j).symm)
    intro i hi
    rw [hl] at hi
    cases Nat.decEq i j with
    | isTrue ei => rw [ei, nth_ins_self hlt hjle]; exact hjn
    | isFalse ei =>
      obtain ⟨c, hc, ec, c1, c2⟩ := ins_other hlt hjle hi ei
      rw [ec, nth_tab (splitFun τ n j) n c hc]
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl hlt' => rw [c1 hlt']; exact (splitFun_other τ n ei).symm
      | inr he => rw [c2 he, he]; exact (splitFun_self τ n j).symm

/-! ### The permutations on `n` states, enumerated -/

/-- The insertions of the last state into `σ` at the places below `m`. -/
def insAll (σ : List Nat) (n : Nat) : Nat → List (List Nat)
  | 0 => []
  | k + 1 => insAt σ n k :: insAll σ n k

/-- All the insertions of the last state into the permutations of a list. -/
def lawsStep (n : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | σ :: L => insAll σ n (n + 1) ++ lawsStep n L

/-- The permutations on `n` states. -/
def laws : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => lawsStep n (laws n)

/-- Membership in a list of permutations, by recursion. -/
def memL (x : List Nat) : List (List Nat) → Prop
  | [] => False
  | a :: L => a = x ∨ memL x L

/-- No permutation twice, by recursion. -/
def NoDupL : List (List Nat) → Prop
  | [] => True
  | a :: L => ¬ memL a L ∧ NoDupL L

theorem memL_app (x : List Nat) : ∀ (L L' : List (List Nat)), memL x (L ++ L') ↔ memL x L ∨ memL x L'
  | [], _ => ⟨Or.inr, fun h => h.elim False.elim id⟩
  | _ :: L, L' =>
    ⟨fun h => h.elim (fun e => Or.inl (Or.inl e))
        (fun h' => ((memL_app x L L').mp h').elim (fun m => Or.inl (Or.inr m)) Or.inr),
     fun h => h.elim (fun m => m.elim Or.inl (fun m' => Or.inr ((memL_app x L L').mpr (Or.inl m'))))
        (fun m => Or.inr ((memL_app x L L').mpr (Or.inr m)))⟩

theorem memL_insAll (τ σ : List Nat) (n : Nat) : ∀ m, memL τ (insAll σ n m) ↔ ∃ j, j < m ∧ insAt σ n j = τ
  | 0 => ⟨False.elim, fun ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero j)⟩
  | k + 1 =>
    ⟨fun h => h.elim (fun e => ⟨k, Nat.lt_succ_self k, e⟩)
        (fun m => match (memL_insAll τ σ n k).mp m with
          | ⟨j, hj, e⟩ => ⟨j, Nat.lt_succ_of_lt hj, e⟩),
     fun ⟨j, hj, e⟩ => match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
        | Or.inl hlt => Or.inr ((memL_insAll τ σ n k).mpr ⟨j, hlt, e⟩)
        | Or.inr he => Or.inl (he ▸ e)⟩

theorem memL_lawsStep (n : Nat) (τ : List Nat) : ∀ L, memL τ (lawsStep n L) ↔
    ∃ σ, memL σ L ∧ ∃ j, j < n + 1 ∧ insAt σ n j = τ
  | [] => ⟨False.elim, fun ⟨_, hσ, _⟩ => False.elim hσ⟩
  | a :: L =>
    ⟨fun h => ((memL_app τ (insAll a n (n + 1)) (lawsStep n L)).mp h).elim
        (fun m => ⟨a, Or.inl rfl, (memL_insAll τ a n (n + 1)).mp m⟩)
        (fun m => match (memL_lawsStep n τ L).mp m with
          | ⟨σ, hσ, r⟩ => ⟨σ, Or.inr hσ, r⟩),
     fun ⟨σ, hσ, r⟩ => (memL_app τ (insAll a n (n + 1)) (lawsStep n L)).mpr
        (hσ.elim (fun e => Or.inl ((memL_insAll τ a n (n + 1)).mpr (e ▸ r)))
          (fun m => Or.inr ((memL_lawsStep n τ L).mpr ⟨σ, m, r⟩)))⟩

/-- Every member of the enumeration is a permutation. -/
theorem laws_sound : ∀ n σ, memL σ (laws n) → IsLaw n σ
  | 0, _, h => h.elim (fun e => e ▸ isLaw_nil) False.elim
  | n + 1, _, h => match (memL_lawsStep n _ (laws n)).mp h with
    | ⟨σ', hσ', _, hj, e⟩ => e ▸ insAt_law (laws_sound n σ' hσ') (Nat.le_of_lt_succ hj)

/-- Every permutation is a member of the enumeration. -/
theorem laws_complete : ∀ n σ, IsLaw n σ → memL σ (laws n)
  | 0, [], _ => Or.inl rfl
  | 0, _ :: _, h => absurd h.1 (Nat.succ_ne_zero _)
  | n + 1, σ, h => match law_split h with
    | ⟨σ', j, hσ', hj, e⟩ =>
      (memL_lawsStep n σ (laws n)).mpr ⟨σ', laws_complete n σ' hσ', j, Nat.lt_succ_of_le hj, e.symm⟩

theorem nodup_insAll {n : Nat} {σ : List Nat} (h : IsLaw n σ) : ∀ m, m ≤ n + 1 → NoDupL (insAll σ n m)
  | 0, _ => trivial
  | k + 1, hk =>
    ⟨fun hm => match (memL_insAll (insAt σ n k) σ n k).mp hm with
      | ⟨_, hj, e⟩ =>
        Nat.ne_of_lt hj (insAt_inj h h (Nat.le_trans (Nat.le_of_lt hj) (Nat.le_of_lt_succ hk))
          (Nat.le_of_lt_succ hk) e).2,
     nodup_insAll h k (Nat.le_of_lt hk)⟩

theorem nodup_app : ∀ (L L' : List (List Nat)), NoDupL L → NoDupL L' →
    (∀ x, memL x L → memL x L' → False) → NoDupL (L ++ L')
  | [], _, _, h', _ => h'
  | a :: L, L', h, h', hd =>
    ⟨fun hm => ((memL_app a L L').mp hm).elim h.1 (hd a (Or.inl rfl)),
     nodup_app L L' h.2 h' (fun x hx => hd x (Or.inr hx))⟩

theorem nodup_lawsStep (n : Nat) : ∀ L, (∀ σ, memL σ L → IsLaw n σ) → NoDupL L → NoDupL (lawsStep n L)
  | [], _, _ => trivial
  | a :: L, hl, hnd =>
    nodup_app (insAll a n (n + 1)) (lawsStep n L) (nodup_insAll (hl a (Or.inl rfl)) (n + 1) (Nat.le_refl _))
      (nodup_lawsStep n L (fun σ m => hl σ (Or.inr m)) hnd.2)
      (fun x hx hx' => match (memL_insAll x a n (n + 1)).mp hx, (memL_lawsStep n x L).mp hx' with
        | ⟨_, hj, e⟩, ⟨σ, hσ, _, hj', e'⟩ =>
          hnd.1 ((insAt_inj (hl a (Or.inl rfl)) (hl σ (Or.inr hσ)) (Nat.le_of_lt_succ hj)
            (Nat.le_of_lt_succ hj') (e.trans e'.symm)).1 ▸ hσ))

/-- No permutation occurs twice in the enumeration. -/
theorem laws_nodup : ∀ n, NoDupL (laws n)
  | 0 => ⟨id, trivial⟩
  | n + 1 => nodup_lawsStep n (laws n) (laws_sound n) (laws_nodup n)

theorem length_insAll (σ : List Nat) (n : Nat) : ∀ m, (insAll σ n m).length = m
  | 0 => rfl
  | k + 1 => congrArg (fun m => m + 1) (length_insAll σ n k)

theorem length_lawsStep (n : Nat) : ∀ L : List (List Nat), (lawsStep n L).length = (n + 1) * L.length
  | [] => rfl
  | a :: L => by
    show (insAll a n (n + 1) ++ lawsStep n L).length = (n + 1) * (L.length + 1)
    rw [length_app, length_insAll, length_lawsStep n L]
    exact (Nat.add_comm _ _).trans (Nat.mul_succ _ _).symm

/-- The permutations on `n` states number `n!`. -/
theorem count_laws : ∀ n, (laws n).length = fact n
  | 0 => rfl
  | n + 1 => by
    show (lawsStep n (laws n)).length = (n + 1) * fact n
    rw [length_lawsStep, count_laws n]

/-- 24:B1, the enumeration is exact: the members of `permutations n` are the permutations on `n` states, each once, and they
number `n!`. -/
theorem laws_exact (n : Nat) :
    (∀ σ, memL σ (laws n) ↔ IsLaw n σ) ∧ NoDupL (laws n) ∧ (laws n).length = fact n :=
  ⟨fun σ => ⟨laws_sound n σ, laws_complete n σ⟩, laws_nodup n, count_laws n⟩

/-- The number of permutations of all the parts of a system of `n` states together. -/
def lawsOfParts : Nat → Nat
  | 0 => 0
  | n + 1 => lawsOfParts n + (laws n).length

/-- 24:B1: the left factorial `K n` is the number of permutations of all the parts of a system of `n` states together. -/
theorem K_counts_laws : ∀ n, lawsOfParts n = K n
  | 0 => rfl
  | n + 1 => by
    show lawsOfParts n + (laws n).length = K n + fact n
    rw [K_counts_laws n, count_laws]

end Kurepa

end FRC
