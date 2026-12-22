import FrcCore.Theme.Logic

/-!
# FrcCore.Theme.Facts — the facts of a finite structure fix its cardinality (the logic theme; 21 December 2026)

The first-order sentence `atMost n`, "among any `n + 1` elements two are equal", holds in a finite structure exactly
when the structure has at most `n` elements (`atMost_iff`). Two finite structures that satisfy the same sentences
therefore have the same number of elements (`card_fixed_by_facts`): the cardinality of a finite structure is a
registered characteristic (5-reductio D14, the master's A2, the finite direction of the chain from 00:A1). The
direction for infinite structures is the Löwenheim–Skolem theorem, which no core statement asserts. No axioms.
-/

namespace FRC.Logic

/-! ### the formulas -/

/-- A formula that fails under every environment: `¬ (x₀ = x₀)`. -/
def falseF : FForm := .neg (.eq 0 0)

/-- Disjunction from negation and conjunction. -/
def orF (a b : FForm) : FForm := .neg (.conj (.neg a) (.neg b))

/-- `eqWith j i`: variable `j` equals one of the variables `0, …, i − 1`. -/
def eqWith (j : Nat) : Nat → FForm
  | 0 => falseF
  | i + 1 => orF (eqWith j i) (.eq i j)

/-- `collide j`: two of the variables `0, …, j − 1` are equal. -/
def collide : Nat → FForm
  | 0 => falseF
  | j + 1 => orF (collide j) (eqWith j j)

/-- `k` universal quantifiers in front of a formula. -/
def allN : Nat → FForm → FForm
  | 0, φ => φ
  | k + 1, φ => .all (allN k φ)

/-- `atMost n`: among any `n + 1` elements two are equal. -/
def atMost (n : Nat) : FForm := allN (n + 1) (collide (n + 1))

/-! ### the Boolean disjunction -/

theorem or_true_cases {x y : Bool} (h : (!((!x) && (!y))) = true) : x = true ∨ y = true := by
  cases x <;> cases y
  · exact Bool.noConfusion h
  · exact .inr rfl
  · exact .inl rfl
  · exact .inl rfl

theorem or_false_cases {x y : Bool} (h : (!((!x) && (!y))) = false) : x = false ∧ y = false := by
  cases x <;> cases y
  · exact ⟨rfl, rfl⟩
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h

theorem fval_falseF (M : FinStr) (env : Nat → Nat) : fval M env falseF = false :=
  show (!(decide (env 0 = env 0))) = false from
    have h : decide (env 0 = env 0) = true := decide_eq_true rfl
    by rw [h]; rfl

theorem fval_orF (M : FinStr) (env : Nat → Nat) (a b : FForm) :
    fval M env (orF a b) = (!((!(fval M env a)) && (!(fval M env b)))) := rfl

/-! ### the collision formulas -/

theorem eqWith_true (M : FinStr) (env : Nat → Nat) (j : Nat) :
    ∀ i, fval M env (eqWith j i) = true → ∃ a, a < i ∧ env a = env j
  | 0, h => by
    have h0 := fval_falseF M env
    exact Bool.noConfusion (h0.symm.trans h)
  | i + 1, h => by
    rw [eqWith, fval_orF] at h
    match or_true_cases h with
    | .inl h1 =>
      match eqWith_true M env j i h1 with
      | ⟨a, ha, e⟩ => exact ⟨a, Nat.lt_succ_of_lt ha, e⟩
    | .inr h2 => exact ⟨i, Nat.lt_succ_self i, of_decide_eq_true h2⟩

theorem eqWith_false (M : FinStr) (env : Nat → Nat) (j : Nat) :
    ∀ i, fval M env (eqWith j i) = false → ∀ a, a < i → env a ≠ env j
  | 0, _, a, ha => absurd ha (Nat.not_lt_zero a)
  | i + 1, h, a, ha => by
    rw [eqWith, fval_orF] at h
    have hh := or_false_cases h
    match Nat.lt_or_ge a i with
    | .inl hlt => exact eqWith_false M env j i hh.1 a hlt
    | .inr hge =>
      have hai : a = i := Nat.le_antisymm (Nat.le_of_lt_succ ha) hge
      intro e
      have hd : decide (env i = env j) = true := decide_eq_true (hai ▸ e)
      exact Bool.noConfusion (hd.symm.trans hh.2)

theorem collide_true (M : FinStr) (env : Nat → Nat) :
    ∀ j, fval M env (collide j) = true → ∃ a b, a < b ∧ b < j ∧ env a = env b
  | 0, h => by
    have h0 := fval_falseF M env
    exact Bool.noConfusion (h0.symm.trans h)
  | j + 1, h => by
    rw [collide, fval_orF] at h
    match or_true_cases h with
    | .inl h1 =>
      match collide_true M env j h1 with
      | ⟨a, b, hab, hb, e⟩ => exact ⟨a, b, hab, Nat.lt_succ_of_lt hb, e⟩
    | .inr h2 =>
      match eqWith_true M env j j h2 with
      | ⟨a, ha, e⟩ => exact ⟨a, j, ha, Nat.lt_succ_self j, e⟩

theorem collide_false (M : FinStr) (env : Nat → Nat) :
    ∀ j, fval M env (collide j) = false → ∀ a b, a < b → b < j → env a ≠ env b
  | 0, _, _, b, _, hb => absurd hb (Nat.not_lt_zero b)
  | j + 1, h, a, b, hab, hb => by
    rw [collide, fval_orF] at h
    have hh := or_false_cases h
    match Nat.lt_or_ge b j with
    | .inl hlt => exact collide_false M env j hh.1 a b hab hlt
    | .inr hge =>
      have hbj : b = j := Nat.le_antisymm (Nat.le_of_lt_succ hb) hge
      have hne := eqWith_false M env j j hh.2 a (hbj ▸ hab)
      exact hbj ▸ hne

/-! ### environments filled by a list of values -/

/-- The environment after the values of a list are bound in turn, the first value outermost. -/
def preL : List Nat → (Nat → Nat) → (Nat → Nat)
  | [], env => env
  | x :: l, env => preL l (cons x env)

/-- Every value of the list lies below `m`. -/
def allLt (m : Nat) : List Nat → Prop
  | [] => True
  | x :: l => x < m ∧ allLt m l

theorem preL_shift : ∀ (l : List Nat) (env : Nat → Nat) (j : Nat), preL l env (l.length + j) = env j
  | [], _, j => by rw [List.length_nil, Nat.zero_add]; rfl
  | x :: l, env, j => by
    show preL l (cons x env) (l.length + 1 + j) = env j
    rw [Nat.add_assoc, Nat.add_comm 1 j]
    exact preL_shift l (cons x env) (j + 1)

theorem preL_lt (m : Nat) : ∀ (l : List Nat) (env : Nat → Nat), allLt m l → ∀ i, i < l.length → preL l env i < m
  | [], _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | x :: l, env, ⟨hx, hl⟩, i, hi => by
    show preL l (cons x env) i < m
    match Nat.lt_or_ge i l.length with
    | .inl hlt => exact preL_lt m l (cons x env) hl i hlt
    | .inr hge =>
      have hil : i = l.length := Nat.le_antisymm (Nat.le_of_lt_succ hi) hge
      have e := preL_shift l (cons x env) 0
      rw [Nat.add_zero] at e
      rw [hil, e]
      exact hx

/-- The list `k − 1, …, 1, 0`. -/
def desc : Nat → List Nat
  | 0 => []
  | k + 1 => k :: desc k

theorem desc_length : ∀ k, (desc k).length = k
  | 0 => rfl
  | k + 1 => by
    show (desc k).length + 1 = k + 1
    rw [desc_length k]

theorem desc_allLt (m : Nat) : ∀ k, k ≤ m → allLt m (desc k)
  | 0, _ => True.intro
  | k + 1, h => ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self k) h, desc_allLt m k (Nat.le_of_succ_le h)⟩

/-- Bound in turn, the values `k − 1, …, 0` put the value `i` at the variable `i`. -/
theorem preL_desc : ∀ (k : Nat) (env : Nat → Nat) (i : Nat), i < k → preL (desc k) env i = i
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | k + 1, env, i, hi => by
    show preL (desc k) (cons k env) i = i
    match Nat.lt_or_ge i k with
    | .inl hlt => exact preL_desc k (cons k env) i hlt
    | .inr hge =>
      have hik : i = k := Nat.le_antisymm (Nat.le_of_lt_succ hi) hge
      have e := preL_shift (desc k) (cons k env) 0
      rw [Nat.add_zero, desc_length k] at e
      rw [hik, e]
      rfl

/-! ### the universal block -/

theorem allN_true (M : FinStr) (φ : FForm) : ∀ (k : Nat) (env : Nat → Nat), fval M env (allN k φ) = true →
    ∀ l : List Nat, l.length = k → allLt M.m l → fval M (preL l env) φ = true
  | 0, _, h, [], _, _ => h
  | 0, _, _, _ :: _, hl, _ => Nat.noConfusion hl
  | _ + 1, _, _, [], hl, _ => Nat.noConfusion hl
  | k + 1, env, h, x :: l, hl, ⟨hx, hlt⟩ => by
    have hall : allBelow (fun x => fval M (cons x env) (allN k φ)) M.m = true := h
    have hx' := (allBelow_iff _ M.m).1 hall x hx
    exact allN_true M φ k (cons x env) hx' l (Nat.succ.inj hl) hlt

theorem allN_of (M : FinStr) (φ : FForm) : ∀ (k : Nat) (env : Nat → Nat),
    (∀ l : List Nat, l.length = k → allLt M.m l → fval M (preL l env) φ = true) → fval M env (allN k φ) = true
  | 0, _, h => h [] rfl True.intro
  | k + 1, env, h => by
    show allBelow (fun x => fval M (cons x env) (allN k φ)) M.m = true
    exact (allBelow_iff _ M.m).2 (fun x hx => allN_of M φ k (cons x env)
      (fun l hl hlt => h (x :: l) (by rw [List.length_cons, hl]) ⟨hx, hlt⟩))

/-! ### the cardinality -/

/-- 5:D14 — `atMost n` holds in a finite structure exactly when it has at most `n` elements. -/
theorem atMost_iff (M : FinStr) (env : Nat → Nat) (n : Nat) : fval M env (atMost n) = true ↔ M.m ≤ n := by
  constructor
  · intro h
    match Nat.lt_or_ge M.m (n + 1) with
    | .inl hlt => exact Nat.le_of_lt_succ hlt
    | .inr hge =>
      have hc := allN_true M (collide (n + 1)) (n + 1) env h (desc (n + 1)) (desc_length (n + 1))
        (desc_allLt M.m (n + 1) hge)
      match collide_true M _ (n + 1) hc with
      | ⟨a, b, hab, hb, e⟩ =>
        have ea := preL_desc (n + 1) env a (Nat.lt_trans hab hb)
        have eb := preL_desc (n + 1) env b hb
        rw [ea, eb] at e
        exact absurd (e ▸ hab) (Nat.lt_irrefl b)
  · intro hm
    apply allN_of M (collide (n + 1)) (n + 1) env
    intro l hl hlt
    match hv : fval M (preL l env) (collide (n + 1)) with
    | true => rfl
    | false =>
      have hne := collide_false M (preL l env) (n + 1) hv
      have hR : M.m < n + 1 := Nat.lt_succ_of_le hm
      have hρ : ∀ i, i < n + 1 → preL l env i < M.m := fun i hi => preL_lt M.m l env hlt i (hl ▸ hi)
      have hinj : ∀ i j, i < n + 1 → j < n + 1 → preL l env i = preL l env j → i = j := by
        intro i j hi hj e
        match Nat.lt_or_ge i j with
        | .inl hij => exact absurd e (hne i j hij hj)
        | .inr hji =>
          match Nat.lt_or_ge j i with
          | .inl hlt' => exact absurd e.symm (hne j i hlt' hi)
          | .inr hle => exact Nat.le_antisymm hle hji
      exact absurd hinj (part_collides hR (preL l env) hρ)

/-- 5:D14, 5:D15, 00:A2 — the facts of a finite structure fix its cardinality: two finite structures that satisfy the same
sentences `atMost n` ("among any `n + 1` elements two are equal") have the same number of elements. -/
theorem card_fixed_by_facts (M N : FinStr)
    (h : ∀ n : Nat, Sat M (fun _ => 0) (atMost n) ↔ Sat N (fun _ => 0) (atMost n)) : M.m = N.m :=
  have hM : Sat M (fun _ => 0) (atMost M.m) :=
    (fin_theory_decidable M _ _).1 ((atMost_iff M _ M.m).2 (Nat.le_refl M.m))
  have hN : Sat N (fun _ => 0) (atMost N.m) :=
    (fin_theory_decidable N _ _).1 ((atMost_iff N _ N.m).2 (Nat.le_refl N.m))
  have h1 : N.m ≤ M.m := (atMost_iff N _ M.m).1 ((fin_theory_decidable N _ _).2 ((h M.m).1 hM))
  have h2 : M.m ≤ N.m := (atMost_iff M _ N.m).1 ((fin_theory_decidable M _ _).2 ((h N.m).2 hN))
  Nat.le_antisymm h2 h1

end FRC.Logic
