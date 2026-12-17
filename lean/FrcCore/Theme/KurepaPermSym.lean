import FrcCore.Theme.KurepaPermRows

/-!
# FrcCore.Theme.KurepaPermSym — the given state of row D1 is any state (24-kurepa)

The permutations on `q + 1` states whose only fixed state is a given state `s` number `der q`, for every state `s`
(`count_only_at`), and so for the origin `s = 0` (`count_only_origin`). The count of `FrcCore.KurepaPermRows` is the
case of the last state. Conjugation by the exchange of `s` with the last state maps the permutations onto themselves, is
its own inverse, keeps the number of fixed states, and carries the fixed state `s` to the last state. A sum over
the exact enumeration of the permutations does not change under such a map (`sumL_invol`). No axioms.
-/

namespace FRC

namespace Kurepa

/-! ### Sums over a list of permutations, under a map that is its own inverse -/

/-- Remove the first occurrence of a permutation from a list. -/
def eraseL (a : List Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | b :: M => if b = a then M else b :: eraseL a M

theorem sumL_erase (f : List Nat → Nat) (a : List Nat) :
    ∀ M, memL a M → sumL f M = f a + sumL f (eraseL a M)
  | [], h => False.elim h
  | b :: M, h =>
    match (inferInstance : Decidable (b = a)) with
    | isTrue e => by
      show f b + sumL f M = f a + sumL f (if b = a then M else b :: eraseL a M)
      rw [ite_eq_left e, e]
    | isFalse e => by
      have hm : memL a M := h.elim (fun e' => absurd e' e) id
      show f b + sumL f M = f a + sumL f (if b = a then M else b :: eraseL a M)
      rw [ite_eq_right e, sumL_erase f a M hm]
      exact Nat.add_left_comm _ _ _

theorem memL_erase_of_ne {x a : List Nat} (hne : x ≠ a) : ∀ M, memL x M → memL x (eraseL a M)
  | [], h => False.elim h
  | b :: M, h =>
    match (inferInstance : Decidable (b = a)) with
    | isTrue e => by
      show memL x (if b = a then M else b :: eraseL a M)
      rw [ite_eq_left e]
      exact h.elim (fun e' => absurd (e'.symm.trans e) hne) id
    | isFalse e => by
      show memL x (if b = a then M else b :: eraseL a M)
      rw [ite_eq_right e]
      exact h.elim Or.inl (fun hm => Or.inr (memL_erase_of_ne hne M hm))

/-- A list with no permutation twice, inside another list, has the smaller sum. -/
theorem sumL_le_of_subset (f : List Nat → Nat) :
    ∀ L M, NoDupL L → (∀ x, memL x L → memL x M) → sumL f L ≤ sumL f M
  | [], _, _, _ => Nat.zero_le _
  | a :: L, M, hnd, hsub => by
    have ha : memL a M := hsub a (Or.inl rfl)
    have ih : sumL f L ≤ sumL f (eraseL a M) :=
      sumL_le_of_subset f L (eraseL a M) hnd.2 (fun x hx =>
        memL_erase_of_ne (fun (e : x = a) => hnd.1 (by rw [← e]; exact hx)) M (hsub x (Or.inr hx)))
    rw [sumL_erase f a M ha]
    exact Nat.add_le_add_left ih (f a)

/-- The image of a list of permutations under a map. -/
def mapL (φ : List Nat → List Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | a :: L => φ a :: mapL φ L

theorem sumL_mapL (f : List Nat → Nat) (φ : List Nat → List Nat) :
    ∀ L, sumL f (mapL φ L) = sumL (fun σ => f (φ σ)) L
  | [] => rfl
  | a :: L => congrArg (fun x => f (φ a) + x) (sumL_mapL f φ L)

theorem memL_mapL (φ : List Nat → List Nat) (y : List Nat) :
    ∀ L, memL y (mapL φ L) → ∃ x, memL x L ∧ φ x = y
  | [], h => False.elim h
  | a :: L, h =>
    h.elim (fun e => ⟨a, Or.inl rfl, e⟩)
      (fun hm => match memL_mapL φ y L hm with | ⟨x, hx, e⟩ => ⟨x, Or.inr hx, e⟩)

theorem nodup_mapL (φ : List Nat → List Nat) :
    ∀ L, NoDupL L → (∀ x y, memL x L → memL y L → φ x = φ y → x = y) → NoDupL (mapL φ L)
  | [], _, _ => True.intro
  | a :: L, hnd, hinj =>
    ⟨fun hm => match memL_mapL φ (φ a) L hm with
      | ⟨x, hx, e⟩ => hnd.1 ((hinj x a (Or.inr hx) (Or.inl rfl) e) ▸ hx),
     nodup_mapL φ L hnd.2 (fun x y hx hy => hinj x y (Or.inr hx) (Or.inr hy))⟩

theorem sumL_invol_le (f : List Nat → Nat) (φ : List Nat → List Nat) (L : List (List Nat)) (hnd : NoDupL L)
    (hφ : ∀ σ, memL σ L → memL (φ σ) L) (hinv : ∀ σ, memL σ L → φ (φ σ) = σ) :
    sumL (fun σ => f (φ σ)) L ≤ sumL f L := by
  have hinj : ∀ x y, memL x L → memL y L → φ x = φ y → x = y := fun x y hx hy e =>
    (hinv x hx).symm.trans ((congrArg φ e).trans (hinv y hy))
  rw [← sumL_mapL f φ L]
  exact sumL_le_of_subset f (mapL φ L) L (nodup_mapL φ L hnd hinj)
    (fun y hy => match memL_mapL φ y L hy with | ⟨x, hx, e⟩ => e ▸ hφ x hx)

/-- A sum over a list with no permutation twice does not change under a map of the list onto itself that is its own
inverse. -/
theorem sumL_invol (f : List Nat → Nat) (φ : List Nat → List Nat) (L : List (List Nat)) (hnd : NoDupL L)
    (hφ : ∀ σ, memL σ L → memL (φ σ) L) (hinv : ∀ σ, memL σ L → φ (φ σ) = σ) :
    sumL (fun σ => f (φ σ)) L = sumL f L := by
  have h1 := sumL_invol_le f φ L hnd hφ hinv
  have h2 := sumL_invol_le (fun σ => f (φ σ)) φ L hnd hφ hinv
  have e : sumL (fun σ => f (φ (φ σ))) L = sumL f L :=
    sumL_congr L (fun σ m => congrArg f (hinv σ m))
  rw [e] at h2
  exact Nat.le_antisymm h1 h2

/-! ### The exchange of a state with the last state -/

/-- The exchange of the states `s` and `q`. -/
def sw (s q i : Nat) : Nat := if i = s then q else if i = q then s else i

theorem sw_s (s q : Nat) : sw s q s = q := ite_eq_left rfl

theorem sw_q {s q : Nat} (h : q ≠ s) : sw s q q = s := by
  show (if q = s then q else if q = q then s else q) = s
  rw [ite_eq_right h, ite_eq_left (rfl : q = q)]

theorem sw_other {s q i : Nat} (h1 : i ≠ s) (h2 : i ≠ q) : sw s q i = i := by
  show (if i = s then q else if i = q then s else i) = i
  rw [ite_eq_right h1, ite_eq_right h2]

theorem sw_invol {s q : Nat} (hsq : q ≠ s) (i : Nat) : sw s q (sw s q i) = i :=
  match Nat.decEq i s, Nat.decEq i q with
  | isTrue e, _ => by rw [e, sw_s, sw_q hsq]
  | isFalse _, isTrue e => by rw [e, sw_q hsq, sw_s]
  | isFalse e1, isFalse e2 => by rw [sw_other e1 e2, sw_other e1 e2]

theorem sw_lt {s q : Nat} (hs : s < q) {i : Nat} (hi : i < q + 1) : sw s q i < q + 1 :=
  match Nat.decEq i s, Nat.decEq i q with
  | isTrue e, _ => by rw [e, sw_s]; exact Nat.lt_succ_self q
  | isFalse _, isTrue e => by rw [e, sw_q (Nat.ne_of_gt hs)]; exact Nat.lt_succ_of_lt hs
  | isFalse e1, isFalse e2 => by rw [sw_other e1 e2]; exact hi

theorem sw_inj {s q : Nat} (hsq : q ≠ s) {i j : Nat} (h : sw s q i = sw s q j) : i = j :=
  (sw_invol hsq i).symm.trans ((congrArg (sw s q) h).trans (sw_invol hsq j))

theorem ind_iff {a b c d : Nat} (h : a = b ↔ c = d) : ind a b = ind c d :=
  match Nat.decEq a b with
  | isTrue e => by rw [e, h.mp e, ind_self, ind_self]
  | isFalse e => by rw [ind_ne e, ind_ne (fun e' => e (h.mpr e'))]

theorem ind_sw {s q : Nat} (hsq : q ≠ s) (x i : Nat) : ind (sw s q x) i = ind x (sw s q i) :=
  ind_iff ⟨fun e => by rw [← e, sw_invol hsq], fun e => by rw [e, sw_invol hsq]⟩

/-- Two sums that differ at one index. -/
theorem sumN_diff {φ ψ : Nat → Nat} {j : Nat} : ∀ k, j < k →
    (∀ i, i < k → i ≠ j → φ i = ψ i) → sumN φ k + ψ j = sumN ψ k + φ j
  | 0, h, _ => absurd h (Nat.not_lt_zero j)
  | k + 1, h, hc => by
    show sumN φ k + φ k + ψ j = sumN ψ k + ψ k + φ j
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl hlt =>
      rw [Nat.add_right_comm (sumN φ k) (φ k) (ψ j),
        sumN_diff k hlt (fun i hi => hc i (Nat.lt_succ_of_lt hi)),
        hc k (Nat.lt_succ_self k) (Nat.ne_of_gt hlt), Nat.add_right_comm (sumN ψ k) (φ j) (ψ k)]
    | inr he =>
      have hcong : sumN φ j = sumN ψ j :=
        sumN_congr j (fun i hi => hc i (Nat.lt_succ_of_lt (he ▸ hi)) (Nat.ne_of_lt hi))
      rw [← he, hcong, Nat.add_right_comm]

/-- A sum over the states does not change under the exchange. -/
theorem sumN_sw (g : Nat → Nat) {s q : Nat} (hs : s < q) :
    sumN (fun i => g (sw s q i)) (q + 1) = sumN g (q + 1) := by
  have hne : q ≠ s := Nat.ne_of_gt hs
  have h1 : sumN (fun i => g (sw s q i)) q + g s = sumN g q + g (sw s q s) :=
    sumN_diff (φ := fun i => g (sw s q i)) (ψ := g) q hs
      (fun i hi hij => congrArg g (sw_other hij (Nat.ne_of_lt hi)))
  show sumN (fun i => g (sw s q i)) q + g (sw s q q) = sumN g q + g q
  rw [sw_q hne, h1, sw_s]

/-- The conjugate of a permutation by the exchange of `s` with the last state `q`. -/
def conj (s q : Nat) (τ : List Nat) : List Nat := tab (fun i => sw s q (nth τ (sw s q i))) (q + 1)

theorem nth_conj (s q : Nat) (τ : List Nat) {i : Nat} (hi : i < q + 1) :
    nth (conj s q τ) i = sw s q (nth τ (sw s q i)) :=
  nth_tab (fun i => sw s q (nth τ (sw s q i))) (q + 1) i hi

theorem conj_law {s q : Nat} (hs : s < q) {τ : List Nat} (h : IsLaw (q + 1) τ) : IsLaw (q + 1) (conj s q τ) :=
  ⟨length_tab _ (q + 1),
   fun i hi => by rw [nth_conj s q τ hi]; exact sw_lt hs (h.2.1 _ (sw_lt hs hi)),
   fun i j hi hj e => by
    rw [nth_conj s q τ hi, nth_conj s q τ hj] at e
    exact sw_inj (Nat.ne_of_gt hs) (h.2.2 _ _ (sw_lt hs hi) (sw_lt hs hj) (sw_inj (Nat.ne_of_gt hs) e))⟩

theorem conj_conj {s q : Nat} (hs : s < q) {τ : List Nat} (h : IsLaw (q + 1) τ) : conj s q (conj s q τ) = τ := by
  have hl : (conj s q (conj s q τ)).length = q + 1 := length_tab _ (q + 1)
  apply ext_nth _ _ (hl.trans h.1.symm)
  intro i hi
  rw [hl] at hi
  rw [nth_conj s q _ hi, nth_conj s q τ (sw_lt hs hi), sw_invol (Nat.ne_of_gt hs), sw_invol (Nat.ne_of_gt hs)]

theorem fixes_conj {s q : Nat} (hs : s < q) {τ : List Nat} (h : IsLaw (q + 1) τ) :
    fixes (conj s q τ) = fixes τ := by
  have hne : q ≠ s := Nat.ne_of_gt hs
  have hl : (conj s q τ).length = q + 1 := length_tab _ (q + 1)
  rw [fixes_eq hl, fixes_eq h.1]
  have hterm : ∀ i, i < q + 1 → ind (nth (conj s q τ) i) i = ind (nth τ (sw s q i)) (sw s q i) := fun i hi => by
    rw [nth_conj s q τ hi, ind_sw hne]
  rw [sumN_congr (q + 1) hterm]
  exact sumN_sw (fun j => ind (nth τ j) j) hs

/-! ### The count -/

/-- The indicator of a permutation whose only fixed state is `s`. -/
def onlyAt (s : Nat) (τ : List Nat) : Nat := ind (nth τ s) s * ind (fixes τ) 1

theorem only_at_conj {s q : Nat} (hs : s < q) {τ : List Nat} (h : IsLaw (q + 1) τ) :
    onlyLast q (conj s q τ) = onlyAt s τ := by
  have hne : q ≠ s := Nat.ne_of_gt hs
  show ind (nth (conj s q τ) q) q * ind (fixes (conj s q τ)) 1 = ind (nth τ s) s * ind (fixes τ) 1
  rw [nth_conj s q τ (Nat.lt_succ_self q), fixes_conj hs h, sw_q hne, ind_sw hne, sw_q hne]

/-- 24:D1, for every state: the permutations on `q + 1` states whose only fixed state is `s` number `der q`. -/
theorem count_only_at (q s : Nat) (hs : s ≤ q) : sumL (onlyAt s) (laws (q + 1)) = der q := by
  cases Nat.lt_or_eq_of_le hs with
  | inr e => rw [e]; exact count_only_last q
  | inl hlt =>
    have e1 : sumL (onlyAt s) (laws (q + 1)) = sumL (fun τ => onlyLast q (conj s q τ)) (laws (q + 1)) :=
      sumL_congr (laws (q + 1)) (fun τ m => (only_at_conj hlt (laws_sound (q + 1) τ m)).symm)
    have e2 : sumL (fun τ => onlyLast q (conj s q τ)) (laws (q + 1)) = sumL (onlyLast q) (laws (q + 1)) :=
      sumL_invol (onlyLast q) (conj s q) (laws (q + 1)) (laws_nodup (q + 1))
        (fun τ m => laws_complete (q + 1) _ (conj_law hlt (laws_sound (q + 1) τ m)))
        (fun τ m => conj_conj hlt (laws_sound (q + 1) τ m))
    exact e1.trans (e2.trans (count_only_last q))

/-- 24:D1: the permutations on `q + 1` states whose only fixed state is the origin number `der q`. -/
theorem count_only_origin (q : Nat) : sumL (onlyAt 0) (laws (q + 1)) = der q :=
  count_only_at q 0 (Nat.zero_le q)

section shell

variable {p : Nat} [Pos p]

/-- 24:D1: on an odd cardinality `p = q + 1`, `K p` is congruent to the number of permutations on `p` states whose only
fixed state is a given state `s`. -/
theorem left_factorial_counts_laws_at {q : Nat} (hq : q + 1 = p) (hodd : p % 2 = 1) (s : Nat) (hs : s ≤ q) :
    K p % p = sumL (onlyAt s) (laws (q + 1)) % p := by
  rw [count_only_at q s hs]
  exact left_factorial_count hq hodd

/-- 24:D1: on an odd cardinality `p = q + 1`, `K p` is congruent to the number of permutations on `p` states whose only
fixed state is the origin. -/
theorem left_factorial_counts_origin {q : Nat} (hq : q + 1 = p) (hodd : p % 2 = 1) :
    K p % p = sumL (onlyAt 0) (laws (q + 1)) % p :=
  left_factorial_counts_laws_at hq hodd 0 (Nat.zero_le q)

end shell

end Kurepa

end FRC
