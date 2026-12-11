import FrcCore.Theme.Derivation

/-!
# The syntax of first-order logic as a condition on the table (29-finitism, 11 December 2026)

`Theme/Derivation.lean` has one category, the expressions (its type `Tm`). This file states the two sorts of first-order logic. "The name names
an individual term" and "the name names a formula" are conditions on the table alone. A certificate is valid for
first-order logic when, in addition, its names lie within the table and its lines and hypotheses name formulas. Such a
certificate derives its lines in the two-sorted calculus, and every derivation of that calculus has one. Two universes
in which the table passes, each with the datum read as the variable 0, read a name of either sort as one expression
(`tmT_fixed`, `fmT_fixed`, `validF_fixed`; row 29:C26). No axioms.
-/

namespace FRC.Derivation

/-- The sorts of the symbols. The binary symbol 0 is the implication; a binary symbol `l ≠ 0` is a relation symbol when
`rel l`, else a function symbol. A constant `c` is propositional when `prop c`, else an individual constant. -/
structure Sig where
  rel : Nat → Bool
  prop : Nat → Bool

/-- The individual terms: variables, individual constants, function symbols on individual terms. -/
inductive IsTm (S : Sig) : Tm → Prop where
  | var (j : Nat) : IsTm S (.var j)
  | con {c : Nat} : S.prop c = false → IsTm S (.con c)
  | app {l : Nat} {a b : Tm} : l ≠ 0 → S.rel l = false → IsTm S a → IsTm S b → IsTm S (.app l a b)

/-- The formulas: propositional constants, relation symbols on individual terms, implications, quantifications. -/
inductive IsFm (S : Sig) : Tm → Prop where
  | con {c : Nat} : S.prop c = true → IsFm S (.con c)
  | rel {l : Nat} {a b : Tm} : l ≠ 0 → S.rel l = true → IsTm S a → IsTm S b → IsFm S (.app l a b)
  | imp {a b : Tm} : IsFm S a → IsFm S b → IsFm S (.app 0 a b)
  | all {m : Nat} {b : Tm} : IsFm S b → IsFm S (.all m b)

/-- The metavariables of a schema. -/
def Pat.mvs : Pat → List Nat
  | .mv k => [k]
  | .pc _ => []
  | .papp _ P Q => P.mvs ++ Q.mvs

/-- A propositional schema: metavariables, propositional constants and the implication. -/
inductive PProp (S : Sig) : Pat → Prop where
  | mv (k : Nat) : PProp S (.mv k)
  | pc {c : Nat} : S.prop c = true → PProp S (.pc c)
  | imp {P Q : Pat} : PProp S P → PProp S Q → PProp S (.papp 0 P Q)

/-- 29:C24 — a formula that is an instance of a propositional schema has a formula for every metavariable. -/
theorem inst_fm (S : Sig) (σ : Nat → Tm) : ∀ (P : Pat), PProp S P → IsFm S (P.inst σ) → ∀ k, k ∈ P.mvs → IsFm S (σ k) := by
  intro P hP
  induction hP with
  | mv k => intro h k' hk; cases hk with
    | head => exact h
    | tail _ h' => exact nomatch h'
  | pc _ => intro _ k hk; exact nomatch hk
  | imp _ _ ihP ihQ => intro h k hk; cases h with
    | rel hne _ _ _ => exact (hne rfl).elim
    | imp ha hb => exact (gor _ _ hk).elim (ihP ha k) (ihQ hb k)

/-- An instance of a propositional schema with a formula for every metavariable is a formula. -/
theorem fm_inst (S : Sig) (σ : Nat → Tm) : ∀ (P : Pat), PProp S P → (∀ k, k ∈ P.mvs → IsFm S (σ k)) → IsFm S (P.inst σ) := by
  intro P hP
  induction hP with
  | mv k => intro h; exact h k (List.Mem.head _)
  | pc hc => intro _; exact IsFm.con hc
  | imp _ _ ihP ihQ => intro h; exact IsFm.imp (ihP (fun k hk => h k (gl _ _ hk))) (ihQ (fun k hk => h k (gr _ _ hk)))

/-- Freedom of a variable is decided. -/
theorem free_dec (i : Nat) : ∀ (φ : Tm), Free i φ ∨ ¬ Free i φ
  | .var j => match Nat.decEq j i with
    | isTrue h => Or.inl (h ▸ Free.var)
    | isFalse h => Or.inr (fun hf => by cases hf; exact h rfl)
  | .con _ => Or.inr (fun hf => nomatch hf)
  | .app _ a b => match free_dec i a, free_dec i b with
    | Or.inl ha, _ => Or.inl (Free.appL ha)
    | _, Or.inl hb => Or.inl (Free.appR hb)
    | Or.inr ha, Or.inr hb => Or.inr (fun hf => by
        cases hf with
        | appL h => exact ha h
        | appR h => exact hb h)
  | .all m b => match Nat.decEq m i, free_dec i b with
    | isTrue h, _ => Or.inr (fun hf => by cases hf with | all hne _ => exact hne h)
    | isFalse h, Or.inl hb => Or.inl (Free.all h hb)
    | isFalse _, Or.inr hb => Or.inr (fun hf => by cases hf with | all _ h' => exact hb h')

/-- Where the variable is not free, the substitution changes nothing. -/
theorem sub_same (i : Nat) (t : Tm) : ∀ {φ φ' : Tm}, Sub i t φ φ' → ¬ Free i φ → φ' = φ := by
  intro φ φ' h
  induction h with
  | hit => intro hn; exact (hn Free.var).elim
  | same _ => intro _; rfl
  | app _ _ iha ihb => intro hn; rw [iha (fun h => hn (Free.appL h)), ihb (fun h => hn (Free.appR h))]
  | all hm _ _ ih => intro hn; rw [ih (fun h => hn (Free.all hm h))]

/-- The substitution of an individual term in an individual term gives an individual term. -/
theorem sub_tm (S : Sig) (i : Nat) (t : Tm) (ht : IsTm S t) : ∀ {a a' : Tm}, Sub i t a a' → IsTm S a → IsTm S a' := by
  intro a a' h
  induction h with
  | hit => intro _; exact ht
  | same _ => intro h; exact h
  | app _ _ iha ihb => intro h; cases h with
    | app hne hr h1 h2 => exact IsTm.app hne hr (iha h1) (ihb h2)
  | all _ _ _ _ => intro h; exact nomatch h

/-- The substitution of an individual term in a formula gives a formula. -/
theorem sub_fm (S : Sig) (i : Nat) (t : Tm) (ht : IsTm S t) : ∀ {φ φ' : Tm}, Sub i t φ φ' → IsFm S φ → IsFm S φ' := by
  intro φ φ' h
  induction h with
  | hit => intro h; exact nomatch h
  | same _ => intro h; exact h
  | app sa sb iha ihb => intro h; cases h with
    | rel hne hr h1 h2 => exact IsFm.rel hne hr (sub_tm S i t ht sa h1) (sub_tm S i t ht sb h2)
    | imp h1 h2 => exact IsFm.imp (iha h1) (ihb h2)
  | all _ _ _ ih => intro h; cases h with
    | all hb => exact IsFm.all (ih hb)

/-- Where the variable is free in an individual term and the result is an individual term, the substituted term is
an individual term. -/
theorem sub_tm_tm (S : Sig) (i : Nat) (t : Tm) : ∀ {a a' : Tm}, Sub i t a a' → Free i a → IsTm S a → IsTm S a' → IsTm S t := by
  intro a a' h
  induction h with
  | hit => intro _ _ h'; exact h'
  | same hn => intro hf _ _; exact (hn hf).elim
  | app _ _ iha ihb => intro hf h h'; cases h with
    | app _ _ h1 h2 => cases h' with
      | app _ _ h1' h2' => cases hf with
        | appL hf => exact iha hf h1 h1'
        | appR hf => exact ihb hf h2 h2'
  | all _ _ _ _ => intro _ h _; exact nomatch h

/-- 29:C24 — where the variable is free in a formula and the result of the substitution is a formula, the substituted
term is an individual term. -/
theorem sub_fm_tm (S : Sig) (i : Nat) (t : Tm) : ∀ {φ φ' : Tm}, Sub i t φ φ' → Free i φ → IsFm S φ → IsFm S φ' → IsTm S t := by
  intro φ φ' h
  induction h with
  | hit => intro _ h _; exact nomatch h
  | same hn => intro hf _ _; exact (hn hf).elim
  | app sa sb iha ihb => intro hf h h'; cases h with
    | rel hne _ h1 h2 => cases h' with
      | rel _ _ h1' h2' => cases hf with
        | appL hf => exact sub_tm_tm S i t sa hf h1 h1'
        | appR hf => exact sub_tm_tm S i t sb hf h2 h2'
      | imp _ _ => exact (hne rfl).elim
    | imp h1 h2 => cases h' with
      | rel hne' _ _ _ => exact (hne' rfl).elim
      | imp h1' h2' => cases hf with
        | appL hf => exact iha hf h1 h1'
        | appR hf => exact ihb hf h2 h2'
  | all _ _ _ ih => intro hf h h'; cases h with
    | all hb => cases h' with
      | all hb' => cases hf with
        | all _ hf => exact ih hf hb hb'

/-! ### The two sorts as conditions on the table -/

/-- The name `n` names an individual term: a condition on the table alone. `IsVar A d n j`: `j` next-variable arrows
lead from the datum `d` to `n`. -/
inductive TmT (S : Sig) (A : List Arrow) (d : Nat) : Nat → Prop where
  | var {n j : Nat} : IsVar A d n j → TmT S A d n
  | con {c n : Nat} : S.prop c = false → (⟨c, [], n⟩ : Arrow) ∈ A → TmT S A d n
  | app {l a b n : Nat} : l ≠ 0 → S.rel l = false → (⟨l + 1, [a, b], n⟩ : Arrow) ∈ A → TmT S A d a → TmT S A d b →
      TmT S A d n

/-- The name `n` names a formula: a condition on the table alone. -/
inductive FmT (S : Sig) (A : List Arrow) (d : Nat) : Nat → Prop where
  | con {c n : Nat} : S.prop c = true → (⟨c, [], n⟩ : Arrow) ∈ A → FmT S A d n
  | rel {l a b n : Nat} : l ≠ 0 → S.rel l = true → (⟨l + 1, [a, b], n⟩ : Arrow) ∈ A → TmT S A d a → TmT S A d b →
      FmT S A d n
  | imp {a b n : Nat} : (⟨1, [a, b], n⟩ : Arrow) ∈ A → FmT S A d a → FmT S A d b → FmT S A d n
  | all {x j b n : Nat} : IsVar A d x j → (⟨0, [x, b], n⟩ : Arrow) ∈ A → FmT S A d b → FmT S A d n

/-- 29:C24 — "the name names an individual term" is certified by positive arrows. -/
theorem tmT_den (S : Sig) (T : Trace) (U : Universe) (e : Nat → Nat) (hp : Passes T U e) (den : Nat → Tm)
    (hr : Reads U den) (d : Nat) (hd : den (e d) = .var 0) : ∀ (n : Nat), TmT S T.arrows d n → IsTm S (den (e n)) := by
  intro n h
  induction h with
  | var hv => rw [isVar_den T U e hp den hr d hd _ _ hv]; exact IsTm.var _
  | con hc hm => rw [hr.con _ _ ((hp.2.2 _ hm).2.2)]; exact IsTm.con hc
  | app hne hl hm _ _ iha ihb => rw [hr.app _ _ _ _ ((hp.2.2 _ hm).2.2)]; exact IsTm.app hne hl iha ihb

/-- 29:C24 — "the name names a formula" is certified by positive arrows. -/
theorem fmT_den (S : Sig) (T : Trace) (U : Universe) (e : Nat → Nat) (hp : Passes T U e) (den : Nat → Tm)
    (hr : Reads U den) (d : Nat) (hd : den (e d) = .var 0) : ∀ (n : Nat), FmT S T.arrows d n → IsFm S (den (e n)) := by
  intro n h
  induction h with
  | con hc hm => rw [hr.con _ _ ((hp.2.2 _ hm).2.2)]; exact IsFm.con hc
  | rel hne hl hm ha hb =>
    rw [hr.app _ _ _ _ ((hp.2.2 _ hm).2.2)]
    exact IsFm.rel hne hl (tmT_den S T U e hp den hr d hd _ ha) (tmT_den S T U e hp den hr d hd _ hb)
  | imp hm _ _ iha ihb => rw [hr.app 0 _ _ _ ((hp.2.2 _ hm).2.2)]; exact IsFm.imp iha ihb
  | all hv hm _ ihb =>
    rw [hr.all _ _ _ ((hp.2.2 _ hm).2.2) _ (isVar_den T U e hp den hr d hd _ _ hv)]; exact IsFm.all ihb

/-- 29:C26 — the record fixes the named individual terms: two universes that form the expressions, each with the
datum read as `var 0`, give a name that names an individual term one expression. -/
theorem tmT_fixed (S : Sig) (T : Trace) (U V : Universe) (e f : Nat → Nat) (hu : Passes T U e) (hv : Passes T V f)
    (u v : Nat → Tm) (ru : Reads U u) (rv : Reads V v) (d : Nat) (du : u (e d) = .var 0) (dv : v (f d) = .var 0) :
    ∀ (n : Nat), TmT S T.arrows d n → u (e n) = v (f n) := by
  intro n h
  induction h with
  | var a => exact (isVar_den T U e hu u ru d du _ _ a).trans (isVar_den T V f hv v rv d dv _ _ a).symm
  | con _ a => exact (ru.con _ _ (hu.2.2 _ a).2.2).trans (rv.con _ _ (hv.2.2 _ a).2.2).symm
  | app _ _ a _ _ l r => rw [ru.app _ _ _ _ (hu.2.2 _ a).2.2, rv.app _ _ _ _ (hv.2.2 _ a).2.2, l, r]

/-- 29:C26 — the record fixes the named formulas, under the same hypotheses. -/
theorem fmT_fixed (S : Sig) (T : Trace) (U V : Universe) (e f : Nat → Nat) (hu : Passes T U e) (hv : Passes T V f)
    (u v : Nat → Tm) (ru : Reads U u) (rv : Reads V v) (d : Nat) (du : u (e d) = .var 0) (dv : v (f d) = .var 0) :
    ∀ (n : Nat), FmT S T.arrows d n → u (e n) = v (f n) := by
  intro n h
  induction h with
  | con _ a => exact (ru.con _ _ (hu.2.2 _ a).2.2).trans (rv.con _ _ (hv.2.2 _ a).2.2).symm
  | rel _ _ a l r =>
    rw [ru.app _ _ _ _ (hu.2.2 _ a).2.2, rv.app _ _ _ _ (hv.2.2 _ a).2.2,
      tmT_fixed S T U V e f hu hv u v ru rv d du dv _ l, tmT_fixed S T U V e f hu hv u v ru rv d du dv _ r]
  | imp a _ _ l r => rw [ru.app 0 _ _ _ (hu.2.2 _ a).2.2, rv.app 0 _ _ _ (hv.2.2 _ a).2.2, l, r]
  | all x a _ b =>
    rw [ru.all _ _ _ (hu.2.2 _ a).2.2 _ (isVar_den T U e hu u ru d du _ _ x),
      rv.all _ _ _ (hv.2.2 _ a).2.2 _ (isVar_den T V f hv v rv d dv _ _ x), b]

/-! ### The calculus of first-order logic -/

/-- Derivability in the Hilbert calculus of first-order logic over the signature: the hypotheses are formulas, the
metavariables of a schema take formulas, and the instantiation takes an individual term that is free for the variable. -/
inductive ProvF (S : Sig) (Ax : List Pat) (Γ : Tm → Prop) : Tm → Prop where
  | hyp {φ : Tm} : Γ φ → IsFm S φ → ProvF S Ax Γ φ
  | ax (P : Pat) (σ : Nat → Tm) : P ∈ Ax → (∀ k, k ∈ P.mvs → IsFm S (σ k)) → ProvF S Ax Γ (P.inst σ)
  | mp {φ ψ : Tm} : ProvF S Ax Γ (timp φ ψ) → ProvF S Ax Γ φ → ProvF S Ax Γ ψ
  | inst (i : Nat) (t φ φ' : Tm) : IsFm S φ → IsTm S t → Sub i t φ φ' → ProvF S Ax Γ (timp (tall i φ) φ')
  | dist (i : Nat) (φ ψ : Tm) : IsFm S φ → IsFm S ψ → ¬ Free i φ →
      ProvF S Ax Γ (timp (tall i (timp φ ψ)) (timp φ (tall i ψ)))
  | gen (i : Nat) {φ : Tm} : ProvF S Ax Γ φ → ProvF S Ax Γ (tall i φ)

/-- 29:C25 — the calculus derives formulas only, when its schemas are propositional. -/
theorem provF_fm (S : Sig) (Ax : List Pat) (hAx : ∀ P, P ∈ Ax → PProp S P) (Γ : Tm → Prop) :
    ∀ {φ : Tm}, ProvF S Ax Γ φ → IsFm S φ := by
  intro φ h
  induction h with
  | hyp _ hf => exact hf
  | ax P σ hP hσ => exact fm_inst S σ P (hAx P hP) hσ
  | mp _ _ ih _ => cases ih with
    | rel hne _ _ _ => exact (hne rfl).elim
    | imp _ hb => exact hb
  | inst i t φ φ' hf ht hs => exact IsFm.imp (IsFm.all hf) (sub_fm S i t ht hs hf)
  | dist i φ ψ hf hg _ => exact IsFm.imp (IsFm.all (IsFm.imp hf hg)) (IsFm.imp hf (IsFm.all hg))
  | gen i _ ih => exact IsFm.all ih

/-! ### Names within the table -/

/-- The names that a justification cites. A schema assignment is cited on the metavariables of its schema. -/
def Just.names : Just → List Nat
  | .hyp => []
  | .ax P σ => P.mvs.map σ
  | .mp a c => [a, c]
  | .inst x _ tn phi phi' q => [x, tn, phi, phi', q]
  | .dist x _ phi psi pq ap aq r => [x, phi, psi, pq, ap, aq, r]
  | .gen x _ phi => [x, phi]

/-- The names of a certificate lie within a table of `t` names: the datum, the hypothesis names, the names of the lines
and the names that the justifications cite. -/
def Within (t d : Nat) (H : List Nat) (ls : List (Nat × Just)) : Prop :=
  d < t ∧ (∀ h, h ∈ H → h < t) ∧ ∀ p, p ∈ ls → p.1 < t ∧ ∀ n, n ∈ p.2.names → n < t

/-- 29:C25 — being an instance of a schema reads the assignment on the metavariables of the schema alone. -/
theorem instT_congr (A : List Arrow) (σ σ' : Nat → Nat) : ∀ (P : Pat) (n : Nat), (∀ k, k ∈ P.mvs → σ k = σ' k) →
    InstT A σ P n → InstT A σ' P n := by
  intro P n hk h
  induction h with
  | mv k => rw [hk k (List.Mem.head _)]; exact InstT.mv k
  | pc hm => exact InstT.pc hm
  | papp hm _ _ ihP ihQ => exact InstT.papp hm (ihP (fun k h => hk k (gl _ _ h))) (ihQ (fun k h => hk k (gr _ _ h)))

/-- A certificate is valid for first-order logic: it is valid, its names lie within the table, and its hypotheses and
its lines name formulas. A condition on the record alone; an instance cites `P.mvs.map σ` and no other name
(`instT_congr`). -/
def ValidF (S : Sig) (Ax : List Pat) (H : List Nat) (A : List Arrow) (d t : Nat) (ls : List (Nat × Just)) : Prop :=
  Valid Ax H A d [] ls ∧ Within t d H ls ∧ (∀ h, h ∈ H → FmT S A d h) ∧ ∀ p, p ∈ ls → FmT S A d p.1

/-- 29:C26 — the record fixes the content of a certificate that is valid for first-order logic: its hypothesis names
and its line names name the same formulas in every universe that forms the expressions with the datum read as `var 0`. -/
theorem validF_fixed (S : Sig) (Ax : List Pat) (T : Trace) (U V : Universe) (e f : Nat → Nat) (hu : Passes T U e)
    (hv : Passes T V f) (u v : Nat → Tm) (ru : Reads U u) (rv : Reads V v) (d : Nat) (du : u (e d) = .var 0)
    (dv : v (f d) = .var 0) (H : List Nat) (ls : List (Nat × Just)) (h : ValidF S Ax H T.arrows d T.t ls) :
    (∀ n, n ∈ H → u (e n) = v (f n)) ∧ ∀ p, p ∈ ls → u (e p.1) = v (f p.1) :=
  ⟨fun n hn => fmT_fixed S T U V e f hu hv u v ru rv d du dv n (h.2.2.1 n hn),
    fun p hp => fmT_fixed S T U V e f hu hv u v ru rv d du dv p.1 (h.2.2.2 p hp)⟩

/-- The lines of a valid certificate whose lines name formulas are derivable in first-order logic. -/
theorem soundF_lines (S : Sig) (Ax : List Pat) (hAx : ∀ P, P ∈ Ax → PProp S P) (T : Trace) (U : Universe)
    (e : Nat → Nat) (hp : Passes T U e) (den : Nat → Tm) (hr : Reads U den) (d : Nat) (hd : den (e d) = .var 0)
    (H : List Nat) (Γ : Tm → Prop) (hH : ∀ h, h ∈ H → Γ (den (e h))) :
    ∀ (ls : List (Nat × Just)) (done : List Nat), (∀ m, m ∈ done → ProvF S Ax Γ (den (e m))) →
      Valid Ax H T.arrows d done ls → (∀ p, p ∈ ls → FmT S T.arrows d p.1) →
      ∀ m, m ∈ ls.map (fun p => p.1) → ProvF S Ax Γ (den (e m))
  | [], _, _, _, _, _, hm => nomatch hm
  | (n, j) :: ls, done, hdone, hv, hf, m, hm => by
    have arrow : ∀ x y z, impA x y z ∈ T.arrows → den (e z) = timp (den (e x)) (den (e y)) :=
      fun x y z h => hr.app 0 (e x) (e y) (e z) (hp.2.2 (impA x y z) h).2.2
    have var : ∀ x i, IsVar T.arrows d x i → den (e x) = .var i := isVar_den T U e hp den hr d hd
    have qarrow : ∀ x y z i, IsVar T.arrows d x i → allA x y z ∈ T.arrows → den (e z) = tall i (den (e y)) :=
      fun x y z i hx h => hr.all (e x) (e y) (e z) (hp.2.2 (allA x y z) h).2.2 i (var x i hx)
    have fm : IsFm S (den (e n)) := fmT_den S T U e hp den hr d hd n (hf (n, j) (List.Mem.head _))
    have hn : ProvF S Ax Γ (den (e n)) := by
      cases j with
      | hyp => exact ProvF.hyp (hH n hv.1) fm
      | ax P σ =>
        rw [instT_den T U e hp den hr σ P n hv.1.2] at fm ⊢
        exact ProvF.ax P _ hv.1.1 (inst_fm S _ P (hAx P hv.1.1) fm)
      | mp a c =>
        have h1 := arrow a n c hv.1.2.2
        have pc := hdone c hv.1.2.1
        rw [h1] at pc
        exact ProvF.mp pc (hdone a hv.1.1)
      | inst x i tn phi phi' q =>
        have sub := subT_den T U e hp den hr d hd i tn phi phi' hv.1.2.2.1
        rw [arrow q phi' n hv.1.2.2.2, qarrow x phi q i hv.1.1 hv.1.2.1] at fm ⊢
        cases fm with
        | rel hne _ _ _ => exact (hne rfl).elim
        | imp h1 h2 => cases h1 with
          | all hφ => cases free_dec i (den (e phi)) with
            | inl hfr => exact ProvF.inst i _ _ _ hφ (sub_fm_tm S i _ sub hfr hφ h2) sub
            | inr hnf =>
              rw [sub_same i _ sub hnf]
              exact ProvF.inst i (.var i) _ _ hφ (IsTm.var i) (Sub.same hnf)
      | dist x i phi psi pq ap aq r =>
        rw [arrow ap r n hv.1.2.2.2.2.2.2, arrow phi aq r hv.1.2.2.2.2.2.1, qarrow x psi aq i hv.1.1 hv.1.2.2.2.2.1,
          qarrow x pq ap i hv.1.1 hv.1.2.2.2.1, arrow phi psi pq hv.1.2.2.1] at fm ⊢
        cases fm with
        | rel hne _ _ _ => exact (hne rfl).elim
        | imp h1 _ => cases h1 with
          | all h3 => cases h3 with
            | rel hne _ _ _ => exact (hne rfl).elim
            | imp hφ hψ => exact ProvF.dist i _ _ hφ hψ (noFree_den T U e hp den hr d hd i phi hv.1.2.1)
      | gen x i phi =>
        rw [qarrow x phi n i hv.1.1 hv.1.2.2]
        exact ProvF.gen i (hdone phi hv.1.2.1)
    have hdone' : ∀ m, m ∈ n :: done → ProvF S Ax Γ (den (e m)) := fun m hm' => by
      cases hm' with
      | head => exact hn
      | tail _ h' => exact hdone m h'
    cases hm with
    | head => exact hn
    | tail _ h' =>
      exact soundF_lines S Ax hAx T U e hp den hr d hd H Γ hH ls (n :: done) hdone' hv.2
        (fun p hp' => hf p (List.Mem.tail _ hp')) m h'

theorem mem_map_of {α β : Type} (f : α → β) (x : α) : ∀ (l : List α), x ∈ l → f x ∈ l.map f
  | _ :: _, .head _ => List.Mem.head _
  | _ :: l, .tail _ h' => List.Mem.tail _ (mem_map_of f x l h')

/-- 29:C25 — soundness for first-order logic: let a certificate be valid for first-order logic on a table that
passes in a universe that forms the terms, with the datum read as `var 0`, and let the schemas be propositional. Then
every line names a formula that first-order logic derives from the formulas that the hypothesis names name. -/
theorem soundF (S : Sig) (Ax : List Pat) (hAx : ∀ P, P ∈ Ax → PProp S P) (T : Trace) (U : Universe)
    (e : Nat → Nat) (hp : Passes T U e) (den : Nat → Tm) (hr : Reads U den) (d : Nat) (hd : den (e d) = .var 0)
    (H : List Nat) (ls : List (Nat × Just)) (hv : ValidF S Ax H T.arrows d T.t ls) :
    ∀ m, m ∈ ls.map (fun p => p.1) → ProvF S Ax (fun φ => φ ∈ H.map (fun h => den (e h))) (den (e m)) :=
  soundF_lines S Ax hAx T U e hp den hr d hd H _ (fun h hh => mem_map_of (fun h => den (e h)) h H hh) ls []
    (fun _ hm => nomatch hm) hv.1 hv.2.2.2

/-! ### Every derivation of first-order logic has a certificate that is valid for first-order logic -/

/-- A derivation of first-order logic as data: the tree of its steps. -/
inductive DerF (S : Sig) (Ax : List Pat) (Γ : Tm → Prop) : Tm → Type where
  | hyp {φ : Tm} : Γ φ → IsFm S φ → DerF S Ax Γ φ
  | ax (P : Pat) (σ : Nat → Tm) : P ∈ Ax → (∀ k, k ∈ P.mvs → IsFm S (σ k)) → DerF S Ax Γ (P.inst σ)
  | mp {φ ψ : Tm} : DerF S Ax Γ (timp φ ψ) → DerF S Ax Γ φ → DerF S Ax Γ ψ
  | inst (i : Nat) (t φ φ' : Tm) : IsFm S φ → IsTm S t → Sub i t φ φ' → DerF S Ax Γ (timp (tall i φ) φ')
  | dist (i : Nat) (φ ψ : Tm) : IsFm S φ → IsFm S ψ → ¬ Free i φ →
      DerF S Ax Γ (timp (tall i (timp φ ψ)) (timp φ (tall i ψ)))
  | gen (i : Nat) {φ : Tm} : DerF S Ax Γ φ → DerF S Ax Γ (tall i φ)

/-- The same steps as a derivation of the calculus of `Theme/Derivation.lean`. -/
def DerF.toDer {S : Sig} {Ax : List Pat} {Γ : Tm → Prop} : ∀ {φ : Tm}, DerF S Ax Γ φ → Der Ax Γ φ
  | _, .hyp h _ => Der.hyp h
  | _, .ax P σ h _ => Der.ax P σ h
  | _, .mp d1 d2 => Der.mp d1.toDer d2.toDer
  | _, .inst i t a a' _ _ h => Der.inst i t a a' h
  | _, .dist i a b _ _ h => Der.dist i a b h
  | _, .gen i d => Der.gen i d.toDer
/-- 29:C25 — a derivation of first-order logic as data derives its formula. -/
theorem derF_provF {S : Sig} {Ax : List Pat} {Γ : Tm → Prop} : ∀ {φ : Tm}, DerF S Ax Γ φ → ProvF S Ax Γ φ
  | _, .hyp h hf => ProvF.hyp h hf
  | _, .ax P σ h hσ => ProvF.ax P σ h hσ
  | _, .mp d1 d2 => ProvF.mp (derF_provF d1) (derF_provF d2)
  | _, .inst i t a a' hf ht h => ProvF.inst i t a a' hf ht h
  | _, .dist i a b hf hg h => ProvF.dist i a b hf hg h
  | _, .gen i d => ProvF.gen i (derF_provF d)
theorem lt_nil (t : Nat) : ∀ n, n ∈ ([] : List Nat) → n < t := fun _ h => nomatch h
theorem lt_cons {t a : Nat} {l : List Nat} (h : a < t) (hl : ∀ n, n ∈ l → n < t) : ∀ n, n ∈ a :: l → n < t
  | _, .head _ => h
  | n, .tail _ h' => hl n h'
theorem one {α : Type} {x : α} (Q : α → Prop) (h : Q x) : ∀ p, p ∈ [x] → Q p
  | _, .head _ => h
  | _, .tail _ h' => nomatch h'
theorem map_lt (f : Nat → Nat) (t : Nat) : ∀ (l : List Nat), (∀ k, k ∈ l → f k < t) → ∀ n, n ∈ l.map f → n < t
  | k :: _, hk, _, .head _ => hk k (List.Mem.head _)
  | _ :: l, hk, n, .tail _ h' => map_lt f t l (fun k' hk' => hk k' (List.Mem.tail _ hk')) n h'

/-- A line of a certificate names a formula, and its names lie within a table of `t` names. -/
abbrev Good (Sg : Sig) (A : List Arrow) (dn t : Nat) (p : Nat × Just) : Prop :=
  FmT Sg A dn p.1 ∧ p.1 < t ∧ ∀ n, n ∈ p.2.names → n < t

section FrameF
variable (Sg : Sig) (S : Tm → Prop) (nm : Tm → Nat) (A : List Arrow)
  (hS : ∀ τ, S τ → τ ≠ .var 0 → (∀ x, x ∈ argsOf τ → S x) ∧ arrOf nm τ ∈ A)
include hS
theorem tmT_of : ∀ (τ : Tm), IsTm Sg τ → S τ → TmT Sg A (nm (.var 0)) (nm τ) := by
  intro τ h
  induction h with
  | var j => intro h; exact TmT.var (isVar_of S nm A hS j h)
  | con hc => intro h; exact TmT.con hc (fr_con S nm A hS _ h)
  | app hne hr _ _ iha ihb =>
    intro h
    have f := fr_app S nm A hS _ _ _ h
    exact TmT.app hne hr f.2.2 (iha f.1) (ihb f.2.1)
theorem fmT_of : ∀ (φ : Tm), IsFm Sg φ → S φ → FmT Sg A (nm (.var 0)) (nm φ) := by
  intro φ h
  induction h with
  | con hc => intro h; exact FmT.con hc (fr_con S nm A hS _ h)
  | rel hne hr ha hb =>
    intro h
    have f := fr_app S nm A hS _ _ _ h
    exact FmT.rel hne hr f.2.2 (tmT_of Sg S nm A hS _ ha f.1) (tmT_of Sg S nm A hS _ hb f.2.1)
  | imp _ _ iha ihb =>
    intro h
    have f := fr_app S nm A hS 0 _ _ h
    exact FmT.imp f.2.2 (iha f.1) (ihb f.2.1)
  | all _ ih =>
    intro h
    have f := fr_all S nm A hS _ _ h
    exact FmT.all (isVar_of S nm A hS _ f.1) f.2.2 (ih f.2.1)
theorem slot_mem (σ : Nat → Tm) : ∀ (P : Pat), S (P.inst σ) → ∀ k, k ∈ P.mvs → S (σ k)
  | .mv _, h, _, hk => by
    cases hk with
    | head => exact h
    | tail _ h' => exact nomatch h'
  | .pc _, _, _, hk => nomatch hk
  | .papp l P Q, h, k, hk => (gor _ _ hk).elim (slot_mem σ P (fr_app S nm A hS l _ _ h).1 k)
      (slot_mem σ Q (fr_app S nm A hS l _ _ h).2.1 k)

/-- The certificate of a derivation of first-order logic: every line names a formula, and every name lies within the
table. -/
theorem cert_ok (Ax : List Pat) (hAx : ∀ P, P ∈ Ax → PProp Sg P) (Γ : Tm → Prop) (t : Nat) (hlt : ∀ φ, S φ → nm φ < t) :
    ∀ {φ : Tm} (d : DerF Sg Ax Γ φ), (∀ τ, τ ∈ d.toDer.terms → S τ) →
      ∀ p, p ∈ d.toDer.cert nm → Good Sg A (nm (.var 0)) t p
  | φ, .hyp _ hf, hT => one (Good Sg A (nm (.var 0)) t) ⟨fmT_of Sg S nm A hS φ hf (hT φ (List.Mem.head _)), hlt φ (hT φ (List.Mem.head _)), lt_nil t⟩
  | _, .ax P σ hP hσ, hT => one (Good Sg A (nm (.var 0)) t) ⟨fmT_of Sg S nm A hS _ (fm_inst Sg σ P (hAx P hP) hσ) (hT _ (List.Mem.head _)),
      hlt _ (hT _ (List.Mem.head _)),
      map_lt (fun k => nm (σ k)) t P.mvs (fun k hk => hlt _ (slot_mem S nm A hS σ P (hT _ (List.Mem.head _)) k hk))⟩
  | ψ, @DerF.mp _ _ _ φ _ d1 d2, hT => fun p hp =>
      (gor _ _ hp).elim (cert_ok Ax hAx Γ t hlt d1 (fun τ h => hT τ (List.Mem.tail _ (gl _ _ h))) p)
        (fun hp2 => (gor _ _ hp2).elim (cert_ok Ax hAx Γ t hlt d2 (fun τ h => hT τ (List.Mem.tail _ (gr _ _ h))) p)
          (one (x := (nm ψ, Just.mp (nm φ) (nm (timp φ ψ)))) (Good Sg A (nm (.var 0)) t) ⟨fmT_of Sg S nm A hS ψ
              (match provF_fm Sg Ax hAx Γ (derF_provF d1) with
                | .imp _ hb => hb
                | .rel hne _ _ _ => (hne rfl).elim) (hT ψ (List.Mem.head _)),
            hlt ψ (hT ψ (List.Mem.head _)),
            lt_cons (hlt φ (hT φ (List.Mem.tail _ (gr _ _ d2.toDer.concl_mem))))
              (lt_cons (hlt _ (hT _ (List.Mem.tail _ (gl _ _ d1.toDer.concl_mem)))) (lt_nil t))⟩ p))
  | _, .inst i tm a a' hf ht hs, hT =>
      have sL := hT (timp (tall i a) a') (List.Mem.head _)
      have fa := fr_app S nm A hS 0 _ _ sL
      have fq := fr_all S nm A hS i a fa.1
      one (Good Sg A (nm (.var 0)) t) ⟨fmT_of Sg S nm A hS _ (IsFm.imp (IsFm.all hf) (sub_fm Sg i tm ht hs hf)) sL, hlt _ sL,
        lt_cons (hlt _ fq.1) (lt_cons (hlt _ (hT tm (List.Mem.tail _ (List.Mem.head _)))) (lt_cons (hlt _ fq.2.1)
          (lt_cons (hlt _ fa.2.1) (lt_cons (hlt _ fa.1) (lt_nil t)))))⟩
  | _, .dist i a b hf hg _, hT =>
      have sL := hT (timp (tall i (timp a b)) (timp a (tall i b))) (List.Mem.head _)
      have f0 := fr_app S nm A hS 0 _ _ sL
      have fX := fr_all S nm A hS i _ f0.1
      have fab := fr_app S nm A hS 0 _ _ fX.2.1
      have fY := fr_app S nm A hS 0 _ _ f0.2.1
      one (Good Sg A (nm (.var 0)) t) ⟨fmT_of Sg S nm A hS _ (IsFm.imp (IsFm.all (IsFm.imp hf hg)) (IsFm.imp hf (IsFm.all hg))) sL, hlt _ sL,
        lt_cons (hlt _ fX.1) (lt_cons (hlt _ fab.1) (lt_cons (hlt _ fab.2.1) (lt_cons (hlt _ fX.2.1) (lt_cons (hlt _ f0.1)
          (lt_cons (hlt _ fY.2.1) (lt_cons (hlt _ f0.2.1) (lt_nil t)))))))⟩
  | _, @DerF.gen _ _ _ i a d, hT => fun p hp =>
      have sL := hT (tall i a) (List.Mem.head _)
      have fq := fr_all S nm A hS i a sL
      (gor _ _ hp).elim (cert_ok Ax hAx Γ t hlt d (fun τ h => hT τ (List.Mem.tail _ h)) p)
        (one (x := (nm (tall i a), Just.gen (nm (.var i)) i (nm a))) (Good Sg A (nm (.var 0)) t) ⟨fmT_of Sg S nm A hS _ (IsFm.all (provF_fm Sg Ax hAx Γ (derF_provF d))) sL, hlt _ sL,
          lt_cons (hlt _ fq.1) (lt_cons (hlt _ fq.2.1) (lt_nil t))⟩ p)

end FrameF

/-- 29:C25 — a derivation of first-order logic from a list `G` of formulas has a certificate that is valid for
first-order logic: the certificate of `certified`, on the table of the listed terms. Its names lie within the table,
and its hypotheses and its lines name formulas. -/
theorem certifiedF (Sg : Sig) (Ax : List Pat) (hAx : ∀ P, P ∈ Ax → PProp Sg P) (G : List Tm)
    (hG : ∀ g, g ∈ G → IsFm Sg g) (φ : Tm) (d : DerF Sg Ax (fun x => x ∈ G) φ) :
    ValidF Sg Ax (namesOf (d.toDer.list G) G) (arrs (d.toDer.list G) (d.toDer.list G)) (gidx (.var 0) (d.toDer.list G))
      (d.toDer.list G).length (d.toDer.cert (fun x => gidx x (d.toDer.list G))) := by
  have cF : Closed (d.toDer.list G) := closed_app _ _ (closed_subsL _) (closed_vars 0)
  have inF : ∀ τ, τ ∈ d.toDer.terms ++ G → τ ∈ d.toDer.list G := fun τ h => gl _ _ (mem_subsL τ _ h)
  have hS : ∀ τ, τ ∈ d.toDer.list G → τ ≠ .var 0 → (∀ x, x ∈ argsOf τ → x ∈ d.toDer.list G) ∧
      arrOf (fun x => gidx x (d.toDer.list G)) τ ∈ arrs (d.toDer.list G) (d.toDer.list G) :=
    fun τ hτ hne => ⟨cF τ hτ hne, arrs_mem _ τ hne _ hτ⟩
  have ck := cert_ok Sg (fun x => x ∈ d.toDer.list G) (fun x => gidx x (d.toDer.list G)) _ hS Ax hAx _
    (d.toDer.list G).length (fun x hx => gidx_lt x _ hx) d (fun τ h => inF τ (gl _ _ h))
  exact ⟨(certified Ax G φ d.toDer).2.2.2.2.1,
    ⟨gidx_lt _ _ (gr _ _ (self_vars 0)),
      fun h hh => match namesOf_spec _ h G hh with
        | ⟨g, hg, he⟩ => he ▸ gidx_lt g _ (inF g (gr _ _ hg)),
      fun p hp => (ck p hp).2⟩,
    fun h hh => match namesOf_spec _ h G hh with
      | ⟨g, hg, he⟩ => he ▸ fmT_of Sg (fun x => x ∈ d.toDer.list G) (fun x => gidx x (d.toDer.list G)) _ hS g (hG g hg)
          (inF g (gr _ _ hg)),
    fun p hp => (ck p hp).1⟩

end FRC.Derivation
