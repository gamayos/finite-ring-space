import FrcCore.Theme.Formation

/-!
# One universe for a history, fixed readings, the count of stages, the least size, the certificate that stands
alone, and the license up to a length (29-finitism, 10, 11 and 15 December 2026)

Five statements on the formation universes of `Theme/Formation.lean`. The checks of a whole history of an agent have,
in one universe with one object per record, the outcomes that they have in the frame. For fixed readings in two
universes, every formation table has one outcome in both exactly when the arrows between the named objects agree. In a
universe of `M` objects, `M` successive acts yield two stages that are one object. A check on `t` names passes in
no universe of fewer than `t` objects. The table of a check together with one reference for each named object has
`t² + tℓ` symbols and determines the table and the references. A sixth statement holds of a partial formation on any
type: under the license up to a length `n`, the first `n + 1` stages from a seed are pairwise distinct, the seed is the
image of none of them, and the formation is injective on them. No imports beyond the formation theme; no axioms.
-/

namespace FRC.Formation

/-! ### One universe for a whole history -/

/-- The record of a formation image, kept exactly when the image is presented. -/
def keep (A : Nat → Bool) (code : Nat → Nat) : Option Nat → Option Nat
  | none => none
  | some y => if A y = true then some (code y) else none

/-- The universe of the presented objects of an agent of capacity `K` over `s` letters: one object per record.
`dec r` is the object that the record `r` presents (`none`: the record is unused), `code x` is the chosen record of
the presented object `x`, and `A x = true` reads "`x` is presented". Two records may present one object: `code`
chooses one of them, and every reading goes through it. The chosen record of `x` is formed to the chosen record of
the formation image of `x` exactly when that image is presented. -/
def presented (U : Universe) (s K : Nat) (A : Nat → Bool) (code : Nat → Nat) (dec : Nat → Option Nat) : Universe :=
  ⟨Logic.records s K, fun r =>
    match dec r with
    | none => none
    | some x => keep A code (U.form x)⟩

/-- 29:C17 — the universe of the presented objects has fewer than `s ^ (K + 1)` objects, whatever the frame. -/
theorem presented_size_lt (U : Universe) (s : Nat) (hs : 2 ≤ s) (K : Nat) (A : Nat → Bool) (code : Nat → Nat)
    (dec : Nat → Option Nat) : (presented U s K A code dec).size < s ^ (K + 1) :=
  Logic.records_lt s hs K

/-- The formation arrows between presented objects are the arrows between their records. -/
theorem presented_form (U : Universe) (s K : Nat) (A : Nat → Bool) (code : Nat → Nat) (dec : Nat → Option Nat)
    (hd : ∀ x, A x = true → dec (code x) = some x) (x y : Nat) (hx : A x = true) (hy : A y = true) :
    U.form x = some y ↔ (presented U s K A code dec).form (code x) = some (code y) := by
  have hinj : code x = code y → x = y := fun h =>
    Option.some.inj ((hd x hx).symm.trans ((congrArg dec h).trans (hd y hy)))
  have hred : (presented U s K A code dec).form (code x) = keep A code (U.form x) := by
    show (match dec (code x) with
      | none => none
      | some x => keep A code (U.form x)) = keep A code (U.form x)
    rw [hd x hx]
  rw [hred]
  cases U.form x with
  | none => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | some z =>
    show some z = some y ↔ (if A z = true then some (code z) else none) = some (code y)
    constructor
    · intro h
      have hz : z = y := Option.some.inj h
      rw [hz]
      show (if A y = true then some (code y) else none) = some (code y)
      rw [hy]
      rfl
    · intro h
      cases hA : A z with
      | false => rw [hA] at h; exact nomatch h
      | true =>
        rw [hA] at h
        have hc : code z = code y := Option.some.inj h
        have hz : z = y :=
          Option.some.inj ((hd z hA).symm.trans ((congrArg dec hc).trans (hd y hy)))
        rw [hz]

/-- 29:C17 — one universe for a whole history: let the records of an agent present the objects `A` of a frame `U`, and
let `code` choose one record for each presented object (`dec (code x) = some x` for every presented `x`). Then every
check whose reading lies in the presented objects has in the universe of the presented objects, read through the
chosen records, the outcome that it has in `U`. The universe does not depend on the check. -/
theorem history_realized (U : Universe) (s K : Nat) (A : Nat → Bool) (code : Nat → Nat) (dec : Nat → Option Nat)
    (hU : ∀ x, A x = true → x < U.size) (hc : ∀ x, A x = true → code x < Logic.records s K)
    (hd : ∀ x, A x = true → dec (code x) = some x) (T : Trace) (e : Nat → Nat)
    (he : ∀ i, i < T.t → A (e i) = true) :
    Passes T U e ↔ Passes T (presented U s K A code dec) (fun i => code (e i)) :=
  passes_region T U (presented U s K A code dec) (fun x => A x = true) code e he hU hc
    (fun x y hx hy h => Option.some.inj ((hd x hx).symm.trans ((congrArg dec h).trans (hd y hy))))
    (fun x y hx hy => presented_form U s K A code dec hd x y hx hy)

/-! ### Fixed readings — the tables agree exactly when the arrows agree -/

/-- 29:C18 — for one list of `t` distinct named objects in each of two universes, every formation table on the list
has one outcome in both universes exactly when the formation arrows between the named objects agree. -/
theorem tables_agree_iff (U V : Universe) (t : Nat) (e e' : Nat → Nat)
    (hU : ∀ i, i < t → e i < U.size) (hV : ∀ i, i < t → e' i < V.size)
    (hi : ∀ i j, i < t → j < t → e i = e j → i = j) (hi' : ∀ i j, i < t → j < t → e' i = e' j → i = j) :
    (∀ atom : Nat → Nat → Bool, Passes ⟨t, atom⟩ U e ↔ Passes ⟨t, atom⟩ V e') ↔
      (∀ i j, i < t → j < t → (U.form (e i) = some (e j) ↔ V.form (e' i) = some (e' j))) := by
  constructor
  · intro h i j hit hjt
    have key : ∀ a b : Nat, decide (a = i ∧ b = j) = true → a = i ∧ b = j := fun a b hab => of_decide_eq_true hab
    have hii : decide (i = i ∧ j = j) = true := decide_eq_true ⟨rfl, rfl⟩
    constructor
    · intro hf
      have hp : Passes ⟨t, fun a b => decide (a = i ∧ b = j)⟩ U e :=
        ⟨hU, hi, fun a b _ _ hab => by rw [(key a b hab).1, (key a b hab).2]; exact hf⟩
      exact ((h _).mp hp).2.2 i j hit hjt hii
    · intro hf
      have hp : Passes ⟨t, fun a b => decide (a = i ∧ b = j)⟩ V e' :=
        ⟨hV, hi', fun a b _ _ hab => by rw [(key a b hab).1, (key a b hab).2]; exact hf⟩
      exact ((h _).mpr hp).2.2 i j hit hjt hii
  · intro h atom
    exact ⟨fun hp => ⟨hV, hi', fun i j hit hjt ha => (h i j hit hjt).mp (hp.2.2 i j hit hjt ha)⟩,
      fun hp => ⟨hU, hi, fun i j hit hjt ha => (h i j hit hjt).mpr (hp.2.2 i j hit hjt ha)⟩⟩

/-! ### The count of stages -/

/-- 29:B8 — the count of stages: in a closed universe of `M` objects let `M` successive formation acts succeed, from the
stage `st 0` to the stage `st M`. Then one of these stages is an earlier stage: two of `st 0, …, st M` are one
object. -/
theorem stages_repeat (U : Universe) (hU : U.Closed) (st : Nat → Nat) (h0 : st 0 < U.size)
    (hstep : ∀ i, i < U.size → U.form (st i) = some (st (i + 1))) :
    ∃ i j, i < j ∧ j ≤ U.size ∧ st i = st j := by
  have hf : ∀ y, y < U.size → (U.form y).getD y < U.size := fun y hy => by
    cases h : U.form y with
    | none => exact hy
    | some z => exact hU y z hy h
  have hst : ∀ i, i ≤ U.size → Logic.iter (fun y => (U.form y).getD y) (st 0) i = st i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      show (U.form (Logic.iter (fun y => (U.form y).getD y) (st 0) k)).getD _ = st (k + 1)
      rw [ih (Nat.le_of_succ_le hk), hstep k hk]
      rfl
  exact match Logic.repeat_below (fun y => (U.form y).getD y) U.size hf (st 0) h0 with
  | ⟨i, j, hij, hj, e⟩ =>
    ⟨i, j, hij, hj, by rw [← hst i (Nat.le_trans (Nat.le_of_lt hij) hj), ← hst j hj]; exact e⟩

/-- 29:B8 — pairwise distinct stages number at most `M`: in a closed universe of `M` objects, if `n` successive acts
succeed and the stages `st 0, …, st n` are pairwise distinct, then `n < M`. A sequence of acts in which each act
reaches a new formation has fewer acts than the universe has objects. -/
theorem distinct_stages_lt (U : Universe) (hU : U.Closed) (st : Nat → Nat) (h0 : st 0 < U.size) (n : Nat)
    (hstep : ∀ i, i < n → U.form (st i) = some (st (i + 1)))
    (hd : ∀ i j, i < j → j ≤ n → st i ≠ st j) : n < U.size :=
  match Nat.lt_or_ge n U.size with
  | Or.inl h => h
  | Or.inr h =>
    match stages_repeat U hU st h0 (fun i hi => hstep i (Nat.lt_of_lt_of_le hi h)) with
    | ⟨i, j, hij, hj, e⟩ => absurd e (hd i j hij (Nat.le_trans hj h))

/-! ### No act on a presented stage fails -/

/-- 29:X1 — in a buffer frame of `D ≥ s ^ (K + 1)` rounds let an agent of capacity `K` present `n` stages of the chain
from a seed, one object per record (`code` sends the stage `i` to its record, injectively). Then the act on every
presented stage succeeds and yields a fresh object one level up, whatever `n` the agent reaches: no act on a
presented stage fails, and the agent's records bound `n` before the rounds do. -/
theorem presented_acts_succeed (s : Nat) (hs : 2 ≤ s) (K σ D sd n : Nat) (hD : s ^ (K + 1) ≤ D) (hsd : sd < σ)
    (code : Nat → Nat) (hc : ∀ i, i < n → code i < Logic.records s K)
    (hinj : ∀ i j, i < n → j < n → code i = code j → i = j) :
    n < D ∧ ∀ k, k < n → ∃ x y, chain σ D sd k = some x ∧ (buffer σ D).form x = some y ∧
      chain σ D sd (k + 1) = some y ∧ x < y ∧ y < (buffer σ D).size :=
  have hn : n < D := Nat.lt_of_lt_of_le (reach_lt s hs K n code hc hinj) hD
  ⟨hn, fun k hk => illusion σ D sd k hsd (Nat.lt_trans hk hn)⟩

/-! ### The least size of a realization -/

/-- 29:C19 — a check on `t` names passes in no universe of fewer than `t` objects, because its reading is injective.
With `realization_at_size`, the sizes at which a passed check is realized are exactly the sizes from `t` on. -/
theorem passes_size_ge (T : Trace) (U : Universe) (e : Nat → Nat) (h : Passes T U e) : T.t ≤ U.size :=
  (Nat.lt_or_ge U.size T.t).elim (fun hlt => (Logic.no_mirror hlt e h.1 h.2.1).elim) id

/-! ### The certificate that stands alone: the table and one reference for each named object -/

/-- The references `ref 0, …, ref (n − 1)` in a row. -/
def refs (ref : Nat → List Bool) : Nat → List Bool
  | 0 => []
  | i + 1 => refs ref i ++ ref i

/-- The certificate of a check that stands alone: the table of the trace, then a reference for each of its names. -/
def certificate (T : Trace) (ref : Nat → List Bool) : List Bool := record T T.t ++ refs ref T.t

theorem refs_length (ref : Nat → List Bool) (ℓ : Nat) :
    ∀ n, (∀ i, i < n → (ref i).length = ℓ) → (refs ref n).length = n * ℓ
  | 0, _ => by rw [Nat.zero_mul]; rfl
  | n + 1, h => by
    show (refs ref n ++ ref n).length = (n + 1) * ℓ
    rw [length_append, refs_length ref ℓ n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n), Nat.succ_mul]

/-- 29:C20 — the certificate of a check on `t` names with references of `ℓ` symbols has `t² + tℓ` symbols. -/
theorem certificate_length (T : Trace) (ref : Nat → List Bool) (ℓ : Nat) (h : ∀ i, i < T.t → (ref i).length = ℓ) :
    (certificate T ref).length = T.t * T.t + T.t * ℓ := by
  show (record T T.t ++ refs ref T.t).length = T.t * T.t + T.t * ℓ
  rw [length_append, record_square, refs_length ref ℓ T.t h]

theorem append_cancel : ∀ (l₁ l₂ m₁ m₂ : List Bool), l₁.length = l₂.length → l₁ ++ m₁ = l₂ ++ m₂ → l₁ = l₂ ∧ m₁ = m₂
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, _, hl, _ => nomatch hl
  | _ :: _, [], _, _, hl, _ => nomatch hl
  | _ :: l₁, _ :: l₂, m₁, m₂, hl, h =>
    have hh := List.cons.inj h
    have r := append_cancel l₁ l₂ m₁ m₂ (Nat.succ.inj hl) hh.2
    ⟨hh.1 ▸ r.1 ▸ rfl, r.2⟩

theorem rowList_eq (f g : Nat → Bool) : ∀ n, rowList f n = rowList g n → ∀ j, j < n → f j = g j
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, h, j, hj =>
    have r := append_cancel (rowList f n) (rowList g n) [f n] [g n] ((rowList_length f n).trans (rowList_length g n).symm) h
    (Nat.lt_or_ge j n).elim (rowList_eq f g n r.1 j)
      (fun hge => Nat.le_antisymm (Nat.le_of_lt_succ hj) hge ▸ (List.cons.inj r.2).1)

/-- 29:C20 — a certificate determines its table and its references: two checks on `t` names, with references of `ℓ`
symbols, that have one certificate assert the same arrows and hold the same reference for each name. -/
theorem certificate_determines (t : Nat) (a a' : Nat → Nat → Bool) (ref ref' : Nat → List Bool) (ℓ : Nat)
    (h : ∀ i, i < t → (ref i).length = ℓ) (h' : ∀ i, i < t → (ref' i).length = ℓ)
    (hc : certificate ⟨t, a⟩ ref = certificate ⟨t, a'⟩ ref') :
    (∀ i j, i < t → j < t → a i j = a' i j) ∧ ∀ i, i < t → ref i = ref' i := by
  have r := append_cancel _ _ _ _ ((record_square ⟨t, a⟩).trans (record_square ⟨t, a'⟩).symm) hc
  have rows : ∀ n, n ≤ t → record ⟨t, a⟩ n = record ⟨t, a'⟩ n → ∀ i j, i < n → j < t → a i j = a' i j := by
    intro n
    induction n with
    | zero => exact fun _ _ i _ hi _ => absurd hi (Nat.not_lt_zero _)
    | succ n ih =>
      intro hn hr i j hi hj
      have c := append_cancel (record ⟨t, a⟩ n) (record ⟨t, a'⟩ n) _ _
        ((record_length ⟨t, a⟩ n).trans (record_length ⟨t, a'⟩ n).symm) hr
      exact (Nat.lt_or_ge i n).elim (fun hlt => ih (Nat.le_of_succ_le hn) c.1 i j hlt hj)
        (fun hge => Nat.le_antisymm (Nat.le_of_lt_succ hi) hge ▸ rowList_eq (a n) (a' n) t c.2 j hj)
  have rf : ∀ n, n ≤ t → refs ref n = refs ref' n → ∀ i, i < n → ref i = ref' i := by
    intro n
    induction n with
    | zero => exact fun _ _ i hi => absurd hi (Nat.not_lt_zero _)
    | succ n ih =>
      intro hn hr i hi
      have c := append_cancel (refs ref n) (refs ref' n) (ref n) (ref' n)
        ((refs_length ref ℓ n (fun k hk => h k (Nat.lt_of_lt_of_le hk (Nat.le_of_succ_le hn)))).trans
          (refs_length ref' ℓ n (fun k hk => h' k (Nat.lt_of_lt_of_le hk (Nat.le_of_succ_le hn)))).symm) hr
      exact (Nat.lt_or_ge i n).elim (ih (Nat.le_of_succ_le hn) c.1 i)
        (fun hge => Nat.le_antisymm (Nat.le_of_lt_succ hi) hge ▸ c.2)
  exact ⟨fun i j hi hj => rows t (Nat.le_refl t) r.1 i j hi hj, rf t (Nat.le_refl t) r.2⟩

/-- For a fixed width `ℓ` the length `t² + tℓ` of a certificate rises strictly with the number of names. -/
theorem certificate_length_strict (ℓ : Nat) {t t' : Nat} (h : t < t') : t * t + t * ℓ < t' * t' + t' * ℓ := by
  rw [← Nat.left_distrib, ← Nat.left_distrib]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left t (Nat.add_le_add_right (Nat.le_of_lt h) ℓ))
    (Nat.mul_lt_mul_of_lt_of_pos h (Nat.lt_of_lt_of_le (Nat.pos_of_lt h) (Nat.le_add_right t' ℓ)))

/-- 29:C20 — with one fixed width of the references, the certificate determines the number of its names: two
certificates that are one string have the same number of names. With `certificate_determines` they have the same table
and the same references. -/
theorem certificate_names (t t' : Nat) (a a' : Nat → Nat → Bool) (ref ref' : Nat → List Bool) (ℓ : Nat)
    (h : ∀ i, i < t → (ref i).length = ℓ) (h' : ∀ i, i < t' → (ref' i).length = ℓ)
    (hc : certificate ⟨t, a⟩ ref = certificate ⟨t', a'⟩ ref') : t = t' := by
  have hl : t * t + t * ℓ = t' * t' + t' * ℓ := by
    rw [← certificate_length ⟨t, a⟩ ref ℓ h, ← certificate_length ⟨t', a'⟩ ref' ℓ h', hc]
  exact (Nat.lt_or_ge t t').elim (fun hlt => (Nat.lt_irrefl _ (hl ▸ certificate_length_strict ℓ hlt)).elim)
    (fun hge => (Nat.lt_or_ge t' t).elim
      (fun hlt => (Nat.lt_irrefl _ (hl ▸ certificate_length_strict ℓ hlt)).elim) (fun hle => Nat.le_antisymm hle hge))

/-! ### The license up to a length (29:D5, 29:D6)

A formation is partial: `f x = none` when the act on `x` fails. The license up to a length `n` asks that each run of at
most `n` pairwise distinct stages from a seed admit a further stage, distinct from each of them. Under it the first
`n + 1` stages exist and are pairwise distinct, the seed is the image of none of the first `n`, and the formation is
injective on them: the successor structure of the natural numbers up to `n`. -/

/-- The stage that `k` successive acts reach from the seed `z`, when every act succeeds. -/
def stage {U : Type} (f : U → Option U) (z : U) : Nat → Option U
  | 0 => some z
  | n+1 => (stage f z n).bind f

/-- The stages `0, …, m` exist and are pairwise distinct. -/
def Good {U : Type} (f : U → Option U) (z : U) (m : Nat) : Prop :=
  (∀ i, i ≤ m → stage f z i ≠ none) ∧
  (∀ i j, i ≤ m → j ≤ m → stage f z i = stage f z j → i = j)

/-- The license up to the length `n`: each run of at most `n` pairwise distinct stages admits a further stage, distinct
from each of them. -/
def LicenseUpTo {U : Type} (f : U → Option U) (z : U) (n : Nat) : Prop :=
  ∀ m, m < n → Good f z m →
    stage f z (m+1) ≠ none ∧ ∀ i, i ≤ m → stage f z (m+1) ≠ stage f z i

/-- The seed alone is a run of pairwise distinct stages. -/
theorem good_zero {U : Type} (f : U → Option U) (z : U) : Good f z 0 := by
  refine ⟨?_, ?_⟩
  · intro i hi h
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    have h' : some z = (none : Option U) := h
    cases h'
  · intro i j hi hj _
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    rw [hi0, hj0]

/-- A run of pairwise distinct stages, extended by a stage distinct from each of them, is again such a run. -/
theorem good_step {U : Type} (f : U → Option U) (z : U) (m : Nat)
    (g : Good f z m)
    (h : stage f z (m+1) ≠ none ∧ ∀ i, i ≤ m → stage f z (m+1) ≠ stage f z i) :
    Good f z (m+1) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    cases Nat.lt_or_ge i (m+1) with
    | inl hlt => exact g.1 i (Nat.le_of_lt_succ hlt)
    | inr hge =>
      have e : i = m+1 := Nat.le_antisymm hi hge
      subst e
      exact h.1
  · intro i j hi hj e
    cases Nat.lt_or_ge i (m+1) with
    | inl hi' =>
      cases Nat.lt_or_ge j (m+1) with
      | inl hj' => exact g.2 i j (Nat.le_of_lt_succ hi') (Nat.le_of_lt_succ hj') e
      | inr hj' =>
        have hj1 : j = m+1 := Nat.le_antisymm hj hj'
        subst hj1
        exact absurd e.symm (h.2 i (Nat.le_of_lt_succ hi'))
    | inr hi' =>
      have hi1 : i = m+1 := Nat.le_antisymm hi hi'
      subst hi1
      cases Nat.lt_or_ge j (m+1) with
      | inl hj' => exact absurd e (h.2 j (Nat.le_of_lt_succ hj'))
      | inr hj' => exact (Nat.le_antisymm hj hj').symm

/-- 29:D5, 29:D6, 20:A2 — the license up to a length, first clause: under the license up to `n`, the stages `0, …, n` exist and
are pairwise distinct. -/
theorem license_distinct {U : Type} (f : U → Option U) (z : U) (n : Nat)
    (h : LicenseUpTo f z n) : Good f z n := by
  have key : ∀ k, k ≤ n → Good f z k := by
    intro k
    induction k with
    | zero => intro _; exact good_zero f z
    | succ k ih =>
      intro hk
      have hlt : k < n := Nat.lt_of_succ_le hk
      have gk : Good f z k := ih (Nat.le_of_lt hlt)
      exact good_step f z k gk (h k hlt gk)
  exact key n (Nat.le_refl n)

/-- 29:D5, 29:D6, 20:A2 — the license up to a length, second clause: the seed is the image of none of the first `n` stages, and
the formation is injective on them. -/
theorem license_peano {U : Type} (f : U → Option U) (z : U) (n : Nat)
    (h : LicenseUpTo f z n) :
    (∀ k, k < n → stage f z (k+1) ≠ some z) ∧
    (∀ i j, i < n → j < n → stage f z (i+1) = stage f z (j+1) → i = j) := by
  have g := license_distinct f z n h
  refine ⟨?_, ?_⟩
  · intro k hk e
    have : k + 1 = 0 := g.2 (k+1) 0 (Nat.succ_le_of_lt hk) (Nat.zero_le n) e
    exact Nat.noConfusion this
  · intro i j hi hj e
    have : i + 1 = j + 1 := g.2 (i+1) (j+1) (Nat.succ_le_of_lt hi) (Nat.succ_le_of_lt hj) e
    exact Nat.succ.inj this

/-- Induction over the stages from a seed, in every universe: a property of the seed that the formation preserves holds
of every stage that exists. -/
theorem stage_induction {U : Type} (f : U → Option U) (z : U) (P : U → Prop) (h0 : P z)
    (hs : ∀ x y, P x → f x = some y → P y) :
    ∀ n x, stage f z n = some x → P x := by
  intro n
  induction n with
  | zero =>
    intro x e
    have : z = x := Option.some.inj e
    exact this ▸ h0
  | succ n ih =>
    intro x e
    cases hst : stage f z n with
    | none =>
      have e' : (stage f z n).bind f = some x := e
      rw [hst] at e'
      have e'' : (none : Option U) = some x := e'
      cases e''
    | some y =>
      have e' : (stage f z n).bind f = some x := e
      rw [hst] at e'
      exact hs y x (ih y hst) e'

end FRC.Formation
