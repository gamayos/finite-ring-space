import FrcCore.Theme.History

/-!
# Operations of finite arity (29-finitism, 11 December 2026)

The model of `Theme/Formation.lean` with finitely many formation operations of finite arity: an arrow asserts that an
operation, applied to named objects, yields a named object. Idleness, the sizes of the realizations, matched regions
and the universe of the presented objects hold as in the unary model, which is the case of one operation of one
argument. `Theme/Derivation.lean` reads derivations as tables of such arrows. No imports beyond the logic theme; no
axioms.
-/

namespace FRC.Derivation

/-- A universe of formations: `form l args` is the formation image of the operation `l` on the argument list. -/
structure Universe where
  size : Nat
  form : Nat → List Nat → Option Nat

/-- An asserted arrow: the operation, the names of its arguments, the name of its image. -/
structure Arrow where
  op : Nat
  args : List Nat
  out : Nat
deriving DecidableEq

/-- A trace: `t` names and finitely many asserted arrows between them. -/
structure Trace where
  t : Nat
  arrows : List Arrow

/-- The check passes in `U` under the reading `e`: the names are read as distinct objects of `U`, and every asserted
arrow holds there. The check reads nothing else. -/
def Passes (T : Trace) (U : Universe) (e : Nat → Nat) : Prop :=
  (∀ i, i < T.t → e i < U.size) ∧
  (∀ i j, i < T.t → j < T.t → e i = e j → i = j) ∧
  (∀ a, a ∈ T.arrows → (∀ x, x ∈ a.args → x < T.t) ∧ a.out < T.t ∧ U.form a.op (a.args.map e) = some (e a.out))

/-! ### Helpers on lists: membership in a concatenation, the position of an element (explicit, no simp) -/

theorem map_id' : ∀ (l : List Nat), l.map (fun i => i) = l
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (map_id' xs)

theorem map_comp (c e : Nat → Nat) : ∀ (l : List Nat), l.map (fun i => c (e i)) = (l.map e).map c
  | [] => rfl
  | x :: xs => by
    show c (e x) :: xs.map (fun i => c (e i)) = c (e x) :: (xs.map e).map c
    rw [map_comp c e xs]

theorem mem_map_R (R : Nat → Prop) (e : Nat → Nat) (t : Nat) (he : ∀ i, i < t → R (e i)) :
    ∀ (l : List Nat), (∀ x, x ∈ l → x < t) → ∀ y, y ∈ l.map e → R y
  | [], _, _, h => nomatch h
  | x :: xs, hl, y, h => by
    cases h with
    | head => exact he x (hl x (List.Mem.head _))
    | tail _ h' => exact mem_map_R R e t he xs (fun z hz => hl z (List.Mem.tail _ hz)) y h'

theorem gl {α : Type} {x : α} : ∀ (l1 l2 : List α), x ∈ l1 → x ∈ l1 ++ l2
  | [], _, h => nomatch h
  | _ :: l1, l2, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (gl l1 l2 h')

theorem gr {α : Type} {x : α} : ∀ (l1 l2 : List α), x ∈ l2 → x ∈ l1 ++ l2
  | [], _, h => h
  | _ :: l1, l2, h => List.Mem.tail _ (gr l1 l2 h)

theorem gor {α : Type} {x : α} : ∀ (l1 l2 : List α), x ∈ l1 ++ l2 → x ∈ l1 ∨ x ∈ l2
  | [], _, h => Or.inr h
  | _ :: l1, l2, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' => exact (gor l1 l2 h').elim (fun h => Or.inl (List.Mem.tail _ h)) Or.inr

def gidx {α : Type} [DecidableEq α] (φ : α) : List α → Nat
  | [] => 0
  | x :: r => if x = φ then 0 else gidx φ r + 1

def gnth {α : Type} (dflt : α) : List α → Nat → α
  | [], _ => dflt
  | x :: _, 0 => x
  | _ :: r, n + 1 => gnth dflt r n

theorem gidx_lt {α : Type} [DecidableEq α] (φ : α) : ∀ (F : List α), φ ∈ F → gidx φ F < F.length
  | [], h => nomatch h
  | x :: r, h => by
    by_cases hx : x = φ
    · have e : gidx φ (x :: r) = 0 := (ite_eq_left hx : (if x = φ then 0 else gidx φ r + 1) = 0)
      rw [e]; exact Nat.succ_pos _
    · have e : gidx φ (x :: r) = gidx φ r + 1 := (ite_eq_right hx : (if x = φ then 0 else gidx φ r + 1) = gidx φ r + 1)
      have h' : φ ∈ r := by
        cases h with
        | head => exact absurd rfl hx
        | tail _ h' => exact h'
      rw [e]; exact Nat.succ_lt_succ (gidx_lt φ r h')

theorem gnth_idx {α : Type} [DecidableEq α] (dflt φ : α) : ∀ (F : List α), φ ∈ F → gnth dflt F (gidx φ F) = φ
  | [], h => nomatch h
  | x :: r, h => by
    by_cases hx : x = φ
    · have e : gidx φ (x :: r) = 0 := (ite_eq_left hx : (if x = φ then 0 else gidx φ r + 1) = 0)
      rw [e]; exact hx
    · have e : gidx φ (x :: r) = gidx φ r + 1 := (ite_eq_right hx : (if x = φ then 0 else gidx φ r + 1) = gidx φ r + 1)
      have h' : φ ∈ r := by
        cases h with
        | head => exact absurd rfl hx
        | tail _ h' => exact h'
      rw [e]; exact gnth_idx dflt φ r h'

/-- The first asserted image of the operation `l` on the names `args`. -/
def look (l : Nat) (args : List Nat) : List Arrow → Option Nat
  | [] => none
  | a :: as => if a.op = l ∧ a.args = args then some a.out else look l args as

theorem look_spec (l : Nat) (args : List Nat) : ∀ (as : List Arrow) (r : Nat), look l args as = some r →
    ∃ a, a ∈ as ∧ a.op = l ∧ a.args = args ∧ a.out = r
  | [], _, h => nomatch h
  | a :: as, r, h => by
    unfold look at h
    by_cases hc : a.op = l ∧ a.args = args
    · rw [ite_eq_left hc] at h
      exact ⟨a, List.Mem.head _, hc.1, hc.2, Option.some.inj h⟩
    · rw [ite_eq_right hc] at h
      exact match look_spec l args as r h with
        | ⟨b, hb, h1, h2, h3⟩ => ⟨b, List.Mem.tail _ hb, h1, h2, h3⟩

theorem look_some (a : Arrow) : ∀ (as : List Arrow), a ∈ as → ∃ r, look a.op a.args as = some r
  | [], h => nomatch h
  | b :: bs, h => by
    by_cases hc : b.op = a.op ∧ b.args = a.args
    · exact ⟨b.out, (ite_eq_left hc : (if b.op = a.op ∧ b.args = a.args then some b.out else look a.op a.args bs) = some b.out)⟩
    · have step : look a.op a.args (b :: bs) = look a.op a.args bs :=
        (ite_eq_right hc : (if b.op = a.op ∧ b.args = a.args then some b.out else look a.op a.args bs) = look a.op a.args bs)
      have h' : a ∈ bs := by
        cases h with
        | head => exact absurd ⟨rfl, rfl⟩ hc
        | tail _ h' => exact h'
      exact match look_some a bs h' with
        | ⟨r, hr⟩ => ⟨r, step.trans hr⟩

/-! ### The minimal realization (Theorem idleness for operations of finite arity) -/

/-- The universe of the trace itself: its `t` names as objects, its asserted arrows as formations. -/
def minimal (T : Trace) : Universe := ⟨T.t, fun l args => look l args T.arrows⟩

/-- 29:C21 — idleness for operations of finite arity: a passed check passes in the universe of its own trace, with its
names as the objects, a universe of `t` objects. -/
theorem realized (T : Trace) (U : Universe) (e : Nat → Nat) (hp : Passes T U e) : Passes T (minimal T) (fun i => i) :=
  ⟨fun _ hi => hi, fun _ _ _ _ h => h, fun a ha =>
    have h3 := hp.2.2 a ha
    ⟨h3.1, h3.2.1, by
      show look a.op (a.args.map fun i => i) T.arrows = some a.out
      rw [map_id']
      exact match look_some a T.arrows ha with
        | ⟨r, hr⟩ =>
          match look_spec a.op a.args T.arrows r hr with
          | ⟨b, hb, h1, h2, h3'⟩ =>
            have hb3 := hp.2.2 b hb
            have e1 : U.form a.op (a.args.map e) = some (e b.out) := h1 ▸ h2 ▸ hb3.2.2
            have e2 : e b.out = e a.out := Option.some.inj (e1.symm.trans h3.2.2)
            have e3 : b.out = a.out := hp.2.1 b.out a.out hb3.2.1 h3.2.1 e2
            by rw [hr, ← h3', e3]⟩⟩

/-! ### Padding -/

/-- `k` fresh objects beside `U`: no formation involves them. -/
def pad (U : Universe) (k : Nat) : Universe :=
  ⟨U.size + k, fun l args => if (∀ x, x ∈ args → x < U.size) then U.form l args else none⟩

/-- A passed check passes after padding by any number of fresh objects: its passing entails no upper bound. -/
theorem passes_pad (T : Trace) (U : Universe) (e : Nat → Nat) (hp : Passes T U e) (k : Nat) : Passes T (pad U k) e :=
  ⟨fun i hi => Nat.lt_of_lt_of_le (hp.1 i hi) (Nat.le_add_right _ _), hp.2.1, fun a ha =>
    have h3 := hp.2.2 a ha
    ⟨h3.1, h3.2.1, by
      show (if (∀ x, x ∈ a.args.map e → x < U.size) then U.form a.op (a.args.map e) else none) = some (e a.out)
      rw [ite_eq_left (mem_map_R (fun x => x < U.size) e T.t hp.1 a.args h3.1)]
      exact h3.2.2⟩⟩

/-! ### Matched regions, the sizes of the realizations, the unary case and the universe of the presented objects -/

/-- 29:C21 — matched regions for operations of finite arity: two universes whose arrows agree on a region, through a
map `c` that is injective on the region, give every check whose reading lies in the region one outcome. -/
theorem passes_region (T : Trace) (U V : Universe) (R : Nat → Prop) (c : Nat → Nat) (e : Nat → Nat)
    (he : ∀ i, i < T.t → R (e i)) (hU : ∀ x, R x → x < U.size) (hV : ∀ x, R x → c x < V.size)
    (hinj : ∀ x y, R x → R y → c x = c y → x = y)
    (harr : ∀ l args out, (∀ x, x ∈ args → R x) → R out →
      (U.form l args = some out ↔ V.form l (args.map c) = some (c out))) :
    Passes T U e ↔ Passes T V (fun i => c (e i)) :=
  ⟨fun hp => ⟨fun i hi => hV _ (he i hi), fun i j hi hj h => hp.2.1 i j hi hj (hinj _ _ (he i hi) (he j hj) h),
      fun a ha =>
        have h3 := hp.2.2 a ha
        ⟨h3.1, h3.2.1, by
          rw [map_comp c e a.args]
          exact (harr a.op (a.args.map e) (e a.out) (mem_map_R R e T.t he a.args h3.1) (he _ h3.2.1)).mp h3.2.2⟩⟩,
   fun hp => ⟨fun i hi => hU _ (he i hi), fun i j hi hj h => hp.2.1 i j hi hj (congrArg c h),
      fun a ha =>
        have h3 := hp.2.2 a ha
        ⟨h3.1, h3.2.1, by
          have h4 := h3.2.2
          rw [map_comp c e a.args] at h4
          exact (harr a.op (a.args.map e) (e a.out) (mem_map_R R e T.t he a.args h3.1) (he _ h3.2.1)).mpr h4⟩⟩⟩

/-- 29:C21 — a check on `t` names passes in no universe of fewer than `t` objects: its reading is injective. -/
theorem size_ge (T : Trace) (U : Universe) (e : Nat → Nat) (hp : Passes T U e) : T.t ≤ U.size :=
  (Nat.lt_or_ge U.size T.t).elim (fun hlt => (Logic.no_mirror hlt e hp.1 hp.2.1).elim) id

/-- 29:C21 — a passed check is realized at every size from `t` on: its own trace padded by `k` objects has `t + k`. -/
theorem realization_at_size (T : Trace) (U : Universe) (e : Nat → Nat) (hp : Passes T U e) (k : Nat) :
    Passes T (pad (minimal T) k) (fun i => i) ∧ (pad (minimal T) k).size = T.t + k :=
  ⟨passes_pad T (minimal T) _ (realized T U e hp) k, rfl⟩

/-- A unary formation as the operation 0 of a universe of operations of finite arity. -/
def un (form : Nat → Option Nat) : Nat → List Nat → Option Nat
  | 0, [x] => form x
  | 0, [] => none
  | 0, _ :: _ :: _ => none
  | _ + 1, _ => none

/-- 29:C21 — the model of `Theme/Formation.lean` is the case of one operation of one argument: a check of that model
passes exactly when its table, written as arrows of the operation 0 on one argument, passes here. -/
theorem unary_iff (t : Nat) (A : List Arrow) (atom : Nat → Nat → Bool)
    (hA : ∀ a, a ∈ A → ∃ i j, i < t ∧ j < t ∧ atom i j = true ∧ a = (⟨0, [i], j⟩ : Arrow))
    (hatom : ∀ i j, i < t → j < t → atom i j = true → (⟨0, [i], j⟩ : Arrow) ∈ A)
    (size : Nat) (form : Nat → Option Nat) (e : Nat → Nat) :
    Passes ⟨t, A⟩ ⟨size, un form⟩ e ↔ Formation.Passes ⟨t, atom⟩ ⟨size, form⟩ e :=
  ⟨fun hp => ⟨hp.1, hp.2.1, fun i j hi hj ha => (hp.2.2 _ (hatom i j hi hj ha)).2.2⟩,
   fun hp => ⟨hp.1, hp.2.1, fun a ha =>
     match hA a ha with
     | ⟨i, j, hi, hj, hij, he⟩ => by
       rw [he]
       refine ⟨fun x hx => ?_, hj, hp.2.2 i j hi hj hij⟩
       cases hx with
       | head => exact hi
       | tail _ h' => exact nomatch h'⟩⟩

/-- The universe of the presented objects for operations of finite arity: `N` records, `code x` the chosen record of
the presented object `x`, `A x = true` for "`x` is presented", and `dec rs` the objects that the list of records `rs`
presents (`none` when one of them presents nothing). An operation on records yields the chosen record of its image
on the presented objects, when that image is presented. -/
def presented (U : Universe) (N : Nat) (A : Nat → Bool) (code : Nat → Nat) (dec : List Nat → Option (List Nat)) : Universe :=
  ⟨N, fun l rs =>
    match dec rs with
    | none => none
    | some xs => Formation.keep A code (U.form l xs)⟩

theorem presented_form (U : Universe) (N : Nat) (A : Nat → Bool) (code : Nat → Nat) (dec : List Nat → Option (List Nat))
    (hd : ∀ args, (∀ x, x ∈ args → A x = true) → dec (args.map code) = some args)
    (hinj : ∀ x y, A x = true → A y = true → code x = code y → x = y) (l : Nat) (args : List Nat) (y : Nat)
    (ha : ∀ x, x ∈ args → A x = true) (hy : A y = true) :
    U.form l args = some y ↔ (presented U N A code dec).form l (args.map code) = some (code y) := by
  have hred : (presented U N A code dec).form l (args.map code) = Formation.keep A code (U.form l args) := by
    show (match dec (args.map code) with
      | none => none
      | some xs => Formation.keep A code (U.form l xs)) = Formation.keep A code (U.form l args)
    rw [hd args ha]
  rw [hred]
  cases U.form l args with
  | none => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | some z =>
    show some z = some y ↔ (if A z = true then some (code z) else none) = some (code y)
    constructor
    · intro h
      rw [Option.some.inj h]
      show (if A y = true then some (code y) else none) = some (code y)
      rw [hy]
      rfl
    · intro h
      cases hA : A z with
      | false => rw [hA] at h; exact nomatch h
      | true =>
        rw [hA] at h
        rw [hinj z y hA hy (Option.some.inj h)]

/-- 29:C21 — one universe for a whole history, for operations of finite arity: let `code` choose one record for each
presented object of a frame `U`, injectively, among the records of an agent of capacity `K`, and let `dec` read every
list of chosen records back. Then every check whose reading lies in the presented objects has in the universe of the
presented objects, read through the chosen records, the outcome that it has in `U`. That universe has one object per
record, fewer than `s ^ (K + 1)` by `Logic.records_lt`. -/
theorem history_realized (U : Universe) (s K : Nat) (A : Nat → Bool) (code : Nat → Nat) (dec : List Nat → Option (List Nat))
    (hU : ∀ x, A x = true → x < U.size) (hc : ∀ x, A x = true → code x < Logic.records s K)
    (hinj : ∀ x y, A x = true → A y = true → code x = code y → x = y)
    (hd : ∀ args, (∀ x, x ∈ args → A x = true) → dec (args.map code) = some args) (T : Trace) (e : Nat → Nat)
    (he : ∀ i, i < T.t → A (e i) = true) :
    Passes T U e ↔ Passes T (presented U (Logic.records s K) A code dec) (fun i => code (e i)) :=
  passes_region T U (presented U (Logic.records s K) A code dec) (fun x => A x = true) code e he hU hc hinj
    (fun l args out ha ho => presented_form U (Logic.records s K) A code dec hd hinj l args out ha ho)

end FRC.Derivation
