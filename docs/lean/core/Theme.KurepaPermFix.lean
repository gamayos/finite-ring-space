import FrcCore.Theme.KurepaPerm

/-!
# FrcCore.Theme.KurepaPermFix — the fixed states of a permutation under insertion (24-kurepa)

The insertion of the last state as a fixed state adds one fixed state. The insertion after a fixed state removes
one, and the insertion after any other state changes none. Summed over the permutations on `n` states this gives the
recurrence of the table `A n f`, the number of permutations on `n` states with `f` fixed states:
`A (n+1) f + f A n f = A n (f-1) + (f+1) A n (f+1) + n A n f`. No axioms.
-/

namespace FRC

namespace Kurepa

/-- The indicator of an equality of counts. -/
def ind (a b : Nat) : Nat := if a = b then 1 else 0

theorem ind_self (a : Nat) : ind a a = 1 := ite_eq_left rfl

theorem ind_ne {a b : Nat} (h : a ≠ b) : ind a b = 0 := ite_eq_right h

theorem ind_succ (a b : Nat) : ind (a + 1) (b + 1) = ind a b :=
  match Nat.decEq a b with
  | isTrue e => by rw [e, ind_self, ind_self]
  | isFalse e => by rw [ind_ne e, ind_ne (fun h => e (Nat.succ.inj h))]

theorem ind_mul (a b : Nat) : a * ind a b = b * ind a b :=
  match Nat.decEq a b with
  | isTrue e => by rw [e]
  | isFalse e => by rw [ind_ne e, Nat.mul_zero, Nat.mul_zero]

theorem ind_le_one (a b : Nat) : ind a b ≤ 1 :=
  match Nat.decEq a b with
  | isTrue e => by rw [e, ind_self]; exact Nat.le_refl 1
  | isFalse e => by rw [ind_ne e]; exact Nat.zero_le 1

/-- The sum of `φ` over the indices below `k`. -/
def sumN (φ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumN φ k + φ k

theorem sumN_congr {φ ψ : Nat → Nat} : ∀ k, (∀ i, i < k → φ i = ψ i) → sumN φ k = sumN ψ k
  | 0, _ => rfl
  | k + 1, h => by
    show sumN φ k + φ k = sumN ψ k + ψ k
    rw [sumN_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumN_le {φ : Nat → Nat} (h : ∀ i, φ i ≤ 1) : ∀ k, sumN φ k ≤ k
  | 0 => Nat.le_refl 0
  | k + 1 => Nat.add_le_add (sumN_le h k) (h k)

/-- Two sums that differ at one index `j`, where the first term is zero. -/
theorem sumN_except {φ ψ : Nat → Nat} {j : Nat} (hφ : φ j = 0) : ∀ k, j < k →
    (∀ i, i < k → i ≠ j → φ i = ψ i) → sumN φ k + ψ j = sumN ψ k
  | 0, h, _ => absurd h (Nat.not_lt_zero j)
  | k + 1, h, hc => by
    show sumN φ k + φ k + ψ j = sumN ψ k + ψ k
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl hlt =>
      rw [Nat.add_right_comm (sumN φ k) (φ k) (ψ j),
        sumN_except hφ k hlt (fun i hi => hc i (Nat.lt_succ_of_lt hi)),
        hc k (Nat.lt_succ_self k) (Nat.ne_of_gt hlt)]
    | inr he =>
      have hcong : sumN φ j = sumN ψ j :=
        sumN_congr j (fun i hi => hc i (Nat.lt_succ_of_lt (he ▸ hi)) (Nat.ne_of_lt hi))
      rw [← he, hφ, Nat.add_zero, hcong]

/-- The number of fixed states of a permutation. -/
def fixes (σ : List Nat) : Nat := sumN (fun i => ind (nth σ i) i) σ.length

theorem fixes_eq {n : Nat} {σ : List Nat} (hl : σ.length = n) :
    fixes σ = sumN (fun i => ind (nth σ i) i) n :=
  congrArg (sumN (fun i => ind (nth σ i) i)) hl

theorem fixes_le {n : Nat} {σ : List Nat} (hl : σ.length = n) : fixes σ ≤ n := by
  rw [fixes_eq hl]; exact sumN_le (fun i => ind_le_one _ _) n

/-- The insertion of the last state as a fixed state adds one fixed state. -/
theorem fixes_ins_last {n : Nat} {σ : List Nat} (h : IsLaw n σ) : fixes (insAt σ n n) = fixes σ + 1 := by
  rw [fixes_eq (length_insAt h.1 n), fixes_eq h.1]
  show sumN (fun i => ind (nth (insAt σ n n) i) i) n + ind (nth (insAt σ n n) n) n =
    sumN (fun i => ind (nth σ i) i) n + 1
  rw [nth_ins_self h.1 (Nat.le_refl n), ind_self,
    sumN_congr n (fun i hi => congrArg (fun v => ind v i) (nth_ins_other h.1 hi (Nat.ne_of_lt hi)))]

/-- The insertion after a state `j < n` removes the fixed state `j`, if `j` is one, and changes no other. -/
theorem fixes_ins_inner {n j : Nat} {σ : List Nat} (h : IsLaw n σ) (hj : j < n) :
    fixes (insAt σ n j) + ind (nth σ j) j = fixes σ := by
  have hjn : j ≠ n := Nat.ne_of_lt hj
  have h0 : ind (nth (insAt σ n j) j) j = 0 := by
    rw [nth_ins_self h.1 (Nat.le_of_lt hj)]; exact ind_ne (Nat.ne_of_gt hj)
  rw [fixes_eq (length_insAt h.1 j), fixes_eq h.1]
  show sumN (fun i => ind (nth (insAt σ n j) i) i) n + ind (nth (insAt σ n j) n) n + ind (nth σ j) j =
    sumN (fun i => ind (nth σ i) i) n
  rw [nth_ins_top h.1 hjn, ind_ne (Nat.ne_of_lt (h.2.1 j hj)), Nat.add_zero]
  exact sumN_except (φ := fun i => ind (nth (insAt σ n j) i) i) (ψ := fun i => ind (nth σ i) i) h0 n hj
    (fun i hi hij => congrArg (fun v => ind v i) (nth_ins_other h.1 hi hij))

/-- The indicator of the number of fixed states after an insertion at `j < n`. -/
theorem ind_fixes_ins {n j : Nat} {σ : List Nat} (h : IsLaw n σ) (hj : j < n) (f : Nat) :
    ind (fixes (insAt σ n j)) f + ind (nth σ j) j * ind (fixes σ) f =
      ind (nth σ j) j * ind (fixes σ) (f + 1) + ind (fixes σ) f := by
  have e := fixes_ins_inner h hj
  cases Nat.decEq (nth σ j) j with
  | isTrue ef =>
    rw [ef, ind_self] at e
    rw [ef, ind_self, Nat.one_mul, Nat.one_mul, ← e, ind_succ]
  | isFalse ef =>
    rw [ind_ne ef, Nat.add_zero] at e
    rw [ind_ne ef, Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.zero_add, e]

theorem sum_two (φ u : Nat → Nat) (x y : Nat) : ∀ k, (∀ j, j < k → φ j + u j * y = u j * x + y) →
    sumN φ k + sumN u k * y = sumN u k * x + k * y
  | 0, _ => by
    show 0 + 0 * y = 0 * x + 0 * y
    rw [Nat.zero_mul, Nat.zero_mul]
  | k + 1, h => by
    have ih := sum_two φ u x y k (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hk := h k (Nat.lt_succ_self k)
    show sumN φ k + φ k + (sumN u k + u k) * y = (sumN u k + u k) * x + (k + 1) * y
    rw [FRC.Nat.add_mul (sumN u k) (u k) y, FRC.Nat.add_mul (sumN u k) (u k) x, Nat.succ_mul k y,
      FRC.Nat.add_add_add_comm (sumN φ k) (φ k) (sumN u k * y) (u k * y), ih, hk,
      FRC.Nat.add_add_add_comm (sumN u k * x) (k * y) (u k * x) y]

/-- The insertions of the last state into one permutation, counted by their fixed states. -/
theorem per_law {n : Nat} {σ : List Nat} (h : IsLaw n σ) (f : Nat) :
    sumN (fun j => ind (fixes (insAt σ n j)) f) (n + 1) + fixes σ * ind (fixes σ) f =
      ind (fixes σ + 1) f + (fixes σ * ind (fixes σ) (f + 1) + n * ind (fixes σ) f) := by
  have hs := sum_two (fun j => ind (fixes (insAt σ n j)) f) (fun j => ind (nth σ j) j)
    (ind (fixes σ) (f + 1)) (ind (fixes σ) f) n (fun j hj => ind_fixes_ins h hj f)
  rw [← fixes_eq h.1] at hs
  show sumN (fun j => ind (fixes (insAt σ n j)) f) n + ind (fixes (insAt σ n n)) f +
      fixes σ * ind (fixes σ) f =
    ind (fixes σ + 1) f + (fixes σ * ind (fixes σ) (f + 1) + n * ind (fixes σ) f)
  rw [fixes_ins_last h, Nat.add_right_comm _ (ind (fixes σ + 1) f) _, hs]
  exact Nat.add_comm _ _

/-! ### Sums over a list of permutations -/

def sumL (φ : List Nat → Nat) : List (List Nat) → Nat
  | [] => 0
  | a :: L => φ a + sumL φ L

theorem sumL_app (φ : List Nat → Nat) : ∀ L L', sumL φ (L ++ L') = sumL φ L + sumL φ L'
  | [], _ => (Nat.zero_add _).symm
  | a :: L, L' => by
    show φ a + sumL φ (L ++ L') = φ a + sumL φ L + sumL φ L'
    rw [sumL_app φ L L', Nat.add_assoc]

theorem sumL_insAll (φ : List Nat → Nat) (σ : List Nat) (n : Nat) :
    ∀ m, sumL φ (insAll σ n m) = sumN (fun j => φ (insAt σ n j)) m
  | 0 => rfl
  | k + 1 => by
    show φ (insAt σ n k) + sumL φ (insAll σ n k) = sumN (fun j => φ (insAt σ n j)) k + φ (insAt σ n k)
    rw [sumL_insAll φ σ n k]
    exact Nat.add_comm _ _

theorem sumL_lawsStep (φ : List Nat → Nat) (n : Nat) :
    ∀ L, sumL φ (lawsStep n L) = sumL (fun σ => sumN (fun j => φ (insAt σ n j)) (n + 1)) L
  | [] => rfl
  | a :: L => by
    show sumL φ (insAll a n (n + 1) ++ lawsStep n L) =
      sumN (fun j => φ (insAt a n j)) (n + 1) + sumL (fun σ => sumN (fun j => φ (insAt σ n j)) (n + 1)) L
    rw [sumL_app, sumL_insAll, sumL_lawsStep φ n L]

theorem sumL_congr {φ ψ : List Nat → Nat} : ∀ L, (∀ σ, memL σ L → φ σ = ψ σ) → sumL φ L = sumL ψ L
  | [], _ => rfl
  | a :: L, h => by
    show φ a + sumL φ L = ψ a + sumL ψ L
    rw [h a (Or.inl rfl), sumL_congr L (fun σ m => h σ (Or.inr m))]

theorem sumL_add (φ ψ : List Nat → Nat) : ∀ L, sumL (fun σ => φ σ + ψ σ) L = sumL φ L + sumL ψ L
  | [] => rfl
  | a :: L => by
    show φ a + ψ a + sumL (fun σ => φ σ + ψ σ) L = φ a + sumL φ L + (ψ a + sumL ψ L)
    rw [sumL_add φ ψ L]
    exact FRC.Nat.add_add_add_comm _ _ _ _

theorem sumL_mul (c : Nat) (φ : List Nat → Nat) : ∀ L, sumL (fun σ => c * φ σ) L = c * sumL φ L
  | [] => rfl
  | a :: L => by
    show c * φ a + sumL (fun σ => c * φ σ) L = c * (φ a + sumL φ L)
    rw [sumL_mul c φ L, Nat.mul_add]

theorem sumL_zero : ∀ L, sumL (fun _ => 0) L = 0
  | [] => rfl
  | _ :: L => by
    show 0 + sumL (fun _ => 0) L = 0
    rw [sumL_zero L]

/-! ### The table of the fixed states -/

/-- The number of permutations on `n` states with `f` fixed states. -/
def A (n f : Nat) : Nat := sumL (fun σ => ind (fixes σ) f) (laws n)

/-- The recurrence of the table, from the insertion of the last state. -/
theorem table_step (n f : Nat) :
    A (n + 1) f + f * A n f =
      sumL (fun σ => ind (fixes σ + 1) f) (laws n) + ((f + 1) * A n (f + 1) + n * A n f) := by
  have h1 : sumL (fun σ => sumN (fun j => ind (fixes (insAt σ n j)) f) (n + 1) +
        fixes σ * ind (fixes σ) f) (laws n) =
      sumL (fun σ => ind (fixes σ + 1) f +
        (fixes σ * ind (fixes σ) (f + 1) + n * ind (fixes σ) f)) (laws n) :=
    sumL_congr (laws n) (fun σ m => per_law (laws_sound n σ m) f)
  have e1 : sumL (fun σ => sumN (fun j => ind (fixes (insAt σ n j)) f) (n + 1)) (laws n) = A (n + 1) f :=
    (sumL_lawsStep (fun τ => ind (fixes τ) f) n (laws n)).symm
  have e2 : sumL (fun σ => fixes σ * ind (fixes σ) f) (laws n) = f * A n f :=
    (sumL_congr (laws n) (fun σ _ => ind_mul (fixes σ) f)).trans
      (sumL_mul f (fun σ => ind (fixes σ) f) (laws n))
  have e3 : sumL (fun σ => fixes σ * ind (fixes σ) (f + 1)) (laws n) = (f + 1) * A n (f + 1) :=
    (sumL_congr (laws n) (fun σ _ => ind_mul (fixes σ) (f + 1))).trans
      (sumL_mul (f + 1) (fun σ => ind (fixes σ) (f + 1)) (laws n))
  have e4 : sumL (fun σ => n * ind (fixes σ) f) (laws n) = n * A n f :=
    sumL_mul n (fun σ => ind (fixes σ) f) (laws n)
  rw [sumL_add, sumL_add, sumL_add, e1, e2, e3, e4] at h1
  exact h1

theorem prev_zero (n : Nat) : sumL (fun σ => ind (fixes σ + 1) 0) (laws n) = 0 :=
  (sumL_congr (laws n) (fun σ _ => ind_ne (Nat.succ_ne_zero (fixes σ)))).trans (sumL_zero (laws n))

theorem prev_succ (n f : Nat) : sumL (fun σ => ind (fixes σ + 1) (f + 1)) (laws n) = A n f :=
  sumL_congr (laws n) (fun σ _ => ind_succ (fixes σ) f)

/-- No permutation on `n` states has more than `n` fixed states. -/
theorem A_zero {n f : Nat} (h : n < f) : A n f = 0 :=
  (sumL_congr (laws n) (fun σ m =>
    ind_ne (Nat.ne_of_lt (Nat.lt_of_le_of_lt (fixes_le (laws_sound n σ m).1) h)))).trans (sumL_zero (laws n))

end Kurepa

end FRC
