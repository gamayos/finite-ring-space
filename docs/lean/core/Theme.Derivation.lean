import FrcCore.Theme.Operations

/-!
# Derivations as formation tables (29-finitism, 11 December 2026)

Terms over a signature of constants and binary symbols, with a universal quantifier, are objects of a universe of
operations (`Theme/Operations.lean`). Three conditions of the Hilbert calculus of first-order logic are conditions on a
table of formation arrows: an instance of a schema, a variable that is not free, a substitution of a term that is free
for the variable. A derivation as data has an explicit certificate with a passing table, and a valid certificate with
a passing table entails derivability. No imports beyond the logic theme; no axioms.
-/

namespace FRC.Derivation

/-! ### Terms over a signature: variables, constants, binary symbols with labels, the universal quantifier

The label 0 is the implication; every other label is a symbol of the signature (membership, equality, a function
symbol). The next variable is formed by the operation 0 on one argument, the constant `c` by the operation `c` on no
argument, the quantification `all m b` by the operation 0 on the variable `var m` and the body `b`, and `app l a b`
by the operation `l + 1` on two arguments. The variable `var 0` is the datum. -/

inductive Tm where
  | var : Nat → Tm
  | con : Nat → Tm
  | app : Nat → Tm → Tm → Tm
  | all : Nat → Tm → Tm
deriving DecidableEq

/-- The variable of index `i` is free in the term. -/
inductive Free (i : Nat) : Tm → Prop where
  | var : Free i (.var i)
  | appL {l : Nat} {a b : Tm} : Free i a → Free i (.app l a b)
  | appR {l : Nat} {a b : Tm} : Free i b → Free i (.app l a b)
  | all {m : Nat} {b : Tm} : m ≠ i → Free i b → Free i (.all m b)

/-- The name `v` is the variable of index `j`: `j` arrows of the next-variable operation lead to it from the name `d`
of the datum. A condition on the table alone. -/
inductive IsVar (A : List Arrow) (d : Nat) : Nat → Nat → Prop where
  | zero : IsVar A d d 0
  | succ {v w j : Nat} : IsVar A d v j → (⟨0, [v], w⟩ : Arrow) ∈ A → IsVar A d w (j + 1)

/-- The formation tree of the name `n`, as the table asserts it, holds no free variable of index `i`: every variable
that it reaches outside a quantification of `var i` stands at another position of the chain. A condition on the table
alone. -/
inductive NoFree (A : List Arrow) (d i : Nat) : Nat → Prop where
  | var {n j : Nat} : IsVar A d n j → j ≠ i → NoFree A d i n
  | con {c n : Nat} : (⟨c, [], n⟩ : Arrow) ∈ A → NoFree A d i n
  | app {l a b n : Nat} : (⟨l + 1, [a, b], n⟩ : Arrow) ∈ A → NoFree A d i a → NoFree A d i b → NoFree A d i n
  | bound {x b n : Nat} : IsVar A d x i → (⟨0, [x, b], n⟩ : Arrow) ∈ A → NoFree A d i n
  | all {x j b n : Nat} : IsVar A d x j → j ≠ i → (⟨0, [x, b], n⟩ : Arrow) ∈ A → NoFree A d i b → NoFree A d i n

/-- How `den` reads the operations: the next variable, the constants, the quantifier, the binary symbols. -/
structure Reads (U : Universe) (den : Nat → Tm) : Prop where
  next : ∀ x z, U.form 0 [x] = some z → ∀ j, den x = .var j → den z = .var (j + 1)
  con : ∀ c z, U.form c [] = some z → den z = .con c
  all : ∀ x y z, U.form 0 [x, y] = some z → ∀ m, den x = .var m → den z = .all m (den y)
  app : ∀ l x y z, U.form (l + 1) [x, y] = some z → den z = .app l (den x) (den y)

/-- 29:C22 — a position in the chain of variables is certified by positive arrows: the name names `var j`. -/
theorem isVar_den (T : Trace) (U : Universe) (e : Nat → Nat) (hp : Passes T U e) (den : Nat → Tm)
    (hr : Reads U den) (d : Nat) (hd : den (e d) = .var 0) :
    ∀ (v j : Nat), IsVar T.arrows d v j → den (e v) = .var j := by
  intro v j h
  induction h with
  | zero => exact hd
  | succ _ ha ih => exact hr.next _ _ (hp.2.2 _ ha).2.2 _ ih

/-- 29:C22 — that a variable is not free is certified by positive arrows. -/
theorem noFree_den (T : Trace) (U : Universe) (e : Nat → Nat) (hp : Passes T U e) (den : Nat → Tm)
    (hr : Reads U den) (d : Nat) (hd : den (e d) = .var 0) (i : Nat) :
    ∀ (n : Nat), NoFree T.arrows d i n → ¬ Free i (den (e n)) := by
  intro n h
  induction h with
  | var hv hne =>
    rw [isVar_den T U e hp den hr d hd _ _ hv]
    exact fun h => by cases h; exact hne rfl
  | con ha => rw [hr.con _ _ (hp.2.2 _ ha).2.2]; exact fun h => nomatch h
  | app ha _ _ iha ihb =>
    rw [hr.app _ _ _ _ (hp.2.2 _ ha).2.2]
    exact fun h => by
      cases h with
      | appL h' => exact iha h'
      | appR h' => exact ihb h'
  | bound hv ha =>
    rw [hr.all _ _ _ (hp.2.2 _ ha).2.2 _ (isVar_den T U e hp den hr d hd _ _ hv)]
    exact fun h => by
      cases h with
      | all hne _ => exact hne rfl
  | all hv hne ha _ ih =>
    rw [hr.all _ _ _ (hp.2.2 _ ha).2.2 _ (isVar_den T U e hp den hr d hd _ _ hv)]
    exact fun h => by
      cases h with
      | all _ hb => exact ih hb

/-- `Sub i t φ φ'`: the term `t` is free for the variable of index `i` in `φ`, and `φ'` is `φ` with `t` in the place
of the free occurrences of that variable. -/
inductive Sub (i : Nat) (t : Tm) : Tm → Tm → Prop where
  | hit : Sub i t (.var i) t
  | same {φ : Tm} : ¬ Free i φ → Sub i t φ φ
  | app {l : Nat} {a b a' b' : Tm} : Sub i t a a' → Sub i t b b' → Sub i t (.app l a b) (.app l a' b')
  | all {m : Nat} {b b' : Tm} : m ≠ i → ¬ Free m t → Sub i t b b' → Sub i t (.all m b) (.all m b')

/-- The same relation as a condition on the table alone. -/
inductive SubT (A : List Arrow) (d i tn : Nat) : Nat → Nat → Prop where
  | hit {n : Nat} : IsVar A d n i → SubT A d i tn n tn
  | same {n : Nat} : NoFree A d i n → SubT A d i tn n n
  | app {l a b n a' b' n' : Nat} : (⟨l + 1, [a, b], n⟩ : Arrow) ∈ A → (⟨l + 1, [a', b'], n'⟩ : Arrow) ∈ A →
      SubT A d i tn a a' → SubT A d i tn b b' → SubT A d i tn n n'
  | all {x j b b' n n' : Nat} : IsVar A d x j → j ≠ i → NoFree A d j tn → (⟨0, [x, b], n⟩ : Arrow) ∈ A →
      (⟨0, [x, b'], n'⟩ : Arrow) ∈ A → SubT A d i tn b b' → SubT A d i tn n n'

/-- 29:C22 — the substitution of a term that is free for the variable is certified by positive arrows. -/
theorem subT_den (T : Trace) (U : Universe) (e : Nat → Nat) (hp : Passes T U e) (den : Nat → Tm)
    (hr : Reads U den) (d : Nat) (hd : den (e d) = .var 0) (i tn : Nat) :
    ∀ (n n' : Nat), SubT T.arrows d i tn n n' → Sub i (den (e tn)) (den (e n)) (den (e n')) := by
  intro n n' h
  induction h with
  | hit hv => rw [isVar_den T U e hp den hr d hd _ _ hv]; exact Sub.hit
  | same hnf => exact Sub.same (noFree_den T U e hp den hr d hd i _ hnf)
  | app h1 h2 _ _ ih1 ih2 =>
    rw [hr.app _ _ _ _ (hp.2.2 _ h1).2.2, hr.app _ _ _ _ (hp.2.2 _ h2).2.2]; exact Sub.app ih1 ih2
  | all hv hne hno h1 h2 _ ih =>
    rw [hr.all _ _ _ (hp.2.2 _ h1).2.2 _ (isVar_den T U e hp den hr d hd _ _ hv),
      hr.all _ _ _ (hp.2.2 _ h2).2.2 _ (isVar_den T U e hp den hr d hd _ _ hv)]
    exact Sub.all hne (noFree_den T U e hp den hr d hd _ _ hno) ih

/-! ### Axiom schemas as patterns -/

/-- A schema: a term with metavariables in the places of arbitrary terms. -/
inductive Pat where
  | mv : Nat → Pat
  | pc : Nat → Pat
  | papp : Nat → Pat → Pat → Pat

/-- The instance of a schema under an assignment of terms to its metavariables. -/
def Pat.inst (σ : Nat → Tm) : Pat → Tm
  | .mv k => σ k
  | .pc c => .con c
  | .papp l P Q => .app l (P.inst σ) (Q.inst σ)

/-- The name `n` names an instance of the schema `P` under the assignment `σ` of names: a condition on the table alone. -/
inductive InstT (A : List Arrow) (σ : Nat → Nat) : Pat → Nat → Prop where
  | mv (k : Nat) : InstT A σ (.mv k) (σ k)
  | pc {c n : Nat} : (⟨c, [], n⟩ : Arrow) ∈ A → InstT A σ (.pc c) n
  | papp {l a b n : Nat} {P Q : Pat} : (⟨l + 1, [a, b], n⟩ : Arrow) ∈ A → InstT A σ P a → InstT A σ Q b →
      InstT A σ (.papp l P Q) n

/-- 29:C22 — being an instance of a schema is certified by positive arrows. -/
theorem instT_den (T : Trace) (U : Universe) (e : Nat → Nat) (hp : Passes T U e) (den : Nat → Tm)
    (hr : Reads U den) (σ : Nat → Nat) :
    ∀ (P : Pat) (n : Nat), InstT T.arrows σ P n → den (e n) = P.inst (fun k => den (e (σ k))) := by
  intro P n h
  induction h with
  | mv k => rfl
  | pc h1 => exact hr.con _ _ (hp.2.2 _ h1).2.2
  | papp h1 _ _ ih1 ih2 => rw [hr.app _ _ _ _ (hp.2.2 _ h1).2.2, ih1, ih2]; rfl

/-! ### The Hilbert calculus of first-order logic over any signature and any finite list of axiom schemas -/

abbrev timp (a b : Tm) : Tm := .app 0 a b
abbrev tall (i : Nat) (b : Tm) : Tm := .all i b

/-- Derivability from the hypotheses `Γ` with the axiom schemas `Ax`: instances of the schemas, modus ponens, the
instantiation by a term that is free for the variable, the distribution of the quantifier over an implication in
whose antecedent the variable is not free, and generalisation. -/
inductive Prov (Ax : List Pat) (Γ : Tm → Prop) : Tm → Prop where
  | hyp {φ : Tm} : Γ φ → Prov Ax Γ φ
  | ax (P : Pat) (σ : Nat → Tm) : P ∈ Ax → Prov Ax Γ (P.inst σ)
  | mp {φ ψ : Tm} : Prov Ax Γ (timp φ ψ) → Prov Ax Γ φ → Prov Ax Γ ψ
  | inst (i : Nat) (t φ φ' : Tm) : Sub i t φ φ' → Prov Ax Γ (timp (tall i φ) φ')
  | dist (i : Nat) (φ ψ : Tm) : ¬ Free i φ → Prov Ax Γ (timp (tall i (timp φ ψ)) (timp φ (tall i ψ)))
  | gen (i : Nat) {φ : Tm} : Prov Ax Γ φ → Prov Ax Γ (tall i φ)

inductive Just where
  | hyp : Just
  | ax (P : Pat) (σ : Nat → Nat) : Just
  | mp (a c : Nat) : Just
  | inst (x i tn phi phi' q : Nat) : Just
  | dist (x i phi psi pq ap aq r : Nat) : Just
  | gen (x i phi : Nat) : Just

def impA (x y z : Nat) : Arrow := ⟨1, [x, y], z⟩
def allA (x b n : Nat) : Arrow := ⟨0, [x, b], n⟩

/-- The line named `n` is justified: a condition on the table, the hypothesis names and the earlier lines alone. -/
def OK (Ax : List Pat) (H : List Nat) (A : List Arrow) (d : Nat) (done : List Nat) (n : Nat) : Just → Prop
  | .hyp => n ∈ H
  | .ax P σ => P ∈ Ax ∧ InstT A σ P n
  | .mp a c => a ∈ done ∧ c ∈ done ∧ impA a n c ∈ A
  | .inst x i tn phi phi' q => IsVar A d x i ∧ allA x phi q ∈ A ∧ SubT A d i tn phi phi' ∧ impA q phi' n ∈ A
  | .dist x i phi psi pq ap aq r =>
      IsVar A d x i ∧ NoFree A d i phi ∧ impA phi psi pq ∈ A ∧ allA x pq ap ∈ A ∧ allA x psi aq ∈ A ∧
        impA phi aq r ∈ A ∧ impA ap r n ∈ A
  | .gen x i phi => IsVar A d x i ∧ phi ∈ done ∧ allA x phi n ∈ A

def Valid (Ax : List Pat) (H : List Nat) (A : List Arrow) (d : Nat) : List Nat → List (Nat × Just) → Prop
  | _, [] => True
  | done, (n, j) :: ls => OK Ax H A d done n j ∧ Valid Ax H A d (n :: done) ls

/-- 29:C23 — the encoding is sound: let the table of a valid certificate pass in a universe that reads the operations as
the formation of terms, and let `Γ` hold of the formulas that the hypothesis names name. Then every line names a
formula that is derivable from `Γ`. -/
theorem sound (Ax : List Pat) (T : Trace) (U : Universe) (e : Nat → Nat) (hp : Passes T U e) (den : Nat → Tm)
    (hr : Reads U den) (d : Nat) (hd : den (e d) = .var 0) (H : List Nat) (Γ : Tm → Prop)
    (hH : ∀ h, h ∈ H → Γ (den (e h))) :
    ∀ (ls : List (Nat × Just)) (done : List Nat), (∀ m, m ∈ done → Prov Ax Γ (den (e m))) →
      Valid Ax H T.arrows d done ls → ∀ m, m ∈ ls.map (fun p => p.1) → Prov Ax Γ (den (e m))
  | [], _, _, _, _, hm => nomatch hm
  | (n, j) :: ls, done, hdone, hv, m, hm => by
    have arrow : ∀ x y z, impA x y z ∈ T.arrows → den (e z) = timp (den (e x)) (den (e y)) :=
      fun x y z h => hr.app 0 (e x) (e y) (e z) (hp.2.2 (impA x y z) h).2.2
    have var : ∀ x i, IsVar T.arrows d x i → den (e x) = .var i := isVar_den T U e hp den hr d hd
    have qarrow : ∀ x y z i, IsVar T.arrows d x i → allA x y z ∈ T.arrows → den (e z) = tall i (den (e y)) :=
      fun x y z i hx h => hr.all (e x) (e y) (e z) (hp.2.2 (allA x y z) h).2.2 i (var x i hx)
    have hn : Prov Ax Γ (den (e n)) := by
      cases j with
      | hyp => exact Prov.hyp (hH n hv.1)
      | ax P σ =>
        rw [instT_den T U e hp den hr σ P n hv.1.2]
        exact Prov.ax P _ hv.1.1
      | mp a c =>
        have h1 := arrow a n c hv.1.2.2
        have pc := hdone c hv.1.2.1
        rw [h1] at pc
        exact Prov.mp pc (hdone a hv.1.1)
      | inst x i tn phi phi' q =>
        rw [arrow q phi' n hv.1.2.2.2, qarrow x phi q i hv.1.1 hv.1.2.1]
        exact Prov.inst i _ _ _ (subT_den T U e hp den hr d hd i tn phi phi' hv.1.2.2.1)
      | dist x i phi psi pq ap aq r =>
        rw [arrow ap r n hv.1.2.2.2.2.2.2, arrow phi aq r hv.1.2.2.2.2.2.1, qarrow x psi aq i hv.1.1 hv.1.2.2.2.2.1,
          qarrow x pq ap i hv.1.1 hv.1.2.2.2.1, arrow phi psi pq hv.1.2.2.1]
        exact Prov.dist i _ _ (noFree_den T U e hp den hr d hd i phi hv.1.2.1)
      | gen x i phi =>
        rw [qarrow x phi n i hv.1.1 hv.1.2.2]
        exact Prov.gen i (hdone phi hv.1.2.1)
    have hdone' : ∀ m, m ∈ n :: done → Prov Ax Γ (den (e m)) := fun m hm' => by
      cases hm' with
      | head => exact hn
      | tail _ h' => exact hdone m h'
    cases hm with
    | head => exact hn
    | tail _ h' => exact sound Ax T U e hp den hr d hd H Γ hH ls (n :: done) hdone' hv.2 m h'

/-! ### The converse -/

/-- The operation that forms a term, and the terms that it is formed from. The datum `var 0` is formed from none. -/
def opOf : Tm → Nat
  | .var _ => 0
  | .con c => c
  | .app l _ _ => l + 1
  | .all _ _ => 0

def argsOf : Tm → List Tm
  | .var 0 => []
  | .var (j + 1) => [.var j]
  | .con _ => []
  | .app _ a b => [a, b]
  | .all m b => [.var m, b]

/-- The formation arrow of a term, in the names `nm`. -/
def arrOf (nm : Tm → Nat) (τ : Tm) : Arrow := ⟨opOf τ, (argsOf τ).map nm, nm τ⟩

theorem succ_ne (j : Nat) : Tm.var (j + 1) ≠ Tm.var 0 := fun e => nomatch e

section Frame
variable (S : Tm → Prop) (nm : Tm → Nat) (A : List Arrow)
  (hS : ∀ τ, S τ → τ ≠ .var 0 → (∀ x, x ∈ argsOf τ → S x) ∧ arrOf nm τ ∈ A)
include hS

theorem fr_var (j : Nat) (h : S (.var (j + 1))) :
    S (.var j) ∧ (⟨0, [nm (.var j)], nm (.var (j + 1))⟩ : Arrow) ∈ A :=
  have f := hS _ h (succ_ne j)
  ⟨f.1 _ (List.Mem.head _), f.2⟩

theorem fr_con (c : Nat) (h : S (.con c)) : (⟨c, [], nm (.con c)⟩ : Arrow) ∈ A :=
  (hS _ h (fun e => nomatch e)).2

theorem fr_app (l : Nat) (a b : Tm) (h : S (.app l a b)) :
    S a ∧ S b ∧ (⟨l + 1, [nm a, nm b], nm (.app l a b)⟩ : Arrow) ∈ A :=
  have f := hS _ h (fun e => nomatch e)
  ⟨f.1 _ (List.Mem.head _), f.1 _ (List.Mem.tail _ (List.Mem.head _)), f.2⟩

theorem fr_all (m : Nat) (b : Tm) (h : S (.all m b)) :
    S (.var m) ∧ S b ∧ allA (nm (.var m)) (nm b) (nm (.all m b)) ∈ A :=
  have f := hS _ h (fun e => nomatch e)
  ⟨f.1 _ (List.Mem.head _), f.1 _ (List.Mem.tail _ (List.Mem.head _)), f.2⟩

theorem isVar_of : ∀ (j : Nat), S (.var j) → IsVar A (nm (.var 0)) (nm (.var j)) j
  | 0, _ => IsVar.zero
  | j + 1, h =>
    have f := fr_var S nm A hS j h
    IsVar.succ (isVar_of j f.1) f.2

theorem noFree_of (i : Nat) : ∀ (φ : Tm), S φ → ¬ Free i φ → NoFree A (nm (.var 0)) i (nm φ)
  | .var m, h, hn => NoFree.var (isVar_of S nm A hS m h) (fun e => hn (e ▸ Free.var))
  | .con c, h, _ => NoFree.con (fr_con S nm A hS c h)
  | .app l a b, h, hn =>
    have f := fr_app S nm A hS l a b h
    NoFree.app f.2.2 (noFree_of i a f.1 (fun o => hn (Free.appL o))) (noFree_of i b f.2.1 (fun o => hn (Free.appR o)))
  | .all m b, h, hn =>
    have f := fr_all S nm A hS m b h
    match Nat.decEq m i with
    | isTrue e => NoFree.bound (e ▸ isVar_of S nm A hS m f.1) f.2.2
    | isFalse ne => NoFree.all (isVar_of S nm A hS m f.1) ne f.2.2 (noFree_of i b f.2.1 (fun o => hn (Free.all ne o)))

theorem subT_of (i : Nat) (t : Tm) (ht : S t) :
    ∀ (φ φ' : Tm), Sub i t φ φ' → S φ → S φ' → SubT A (nm (.var 0)) i (nm t) (nm φ) (nm φ') := by
  intro φ φ' h
  induction h with
  | hit => intro h1 _; exact SubT.hit (isVar_of S nm A hS i h1)
  | same hnf => intro h1 _; exact SubT.same (noFree_of S nm A hS i _ h1 hnf)
  | app _ _ ih1 ih2 =>
    intro h1 h2
    have f1 := fr_app S nm A hS _ _ _ h1
    have f2 := fr_app S nm A hS _ _ _ h2
    exact SubT.app f1.2.2 f2.2.2 (ih1 f1.1 f2.1) (ih2 f1.2.1 f2.2.1)
  | all hne hno _ ih =>
    intro h1 h2
    have f1 := fr_all S nm A hS _ _ h1
    have f2 := fr_all S nm A hS _ _ h2
    exact SubT.all (isVar_of S nm A hS _ f1.1) hne (noFree_of S nm A hS _ t ht hno) f1.2.2 f2.2.2 (ih f1.2.1 f2.2.1)

theorem instT_of (σ : Nat → Tm) : ∀ (P : Pat), S (P.inst σ) → InstT A (fun k => nm (σ k)) P (nm (P.inst σ))
  | .mv k, _ => InstT.mv k
  | .pc c, h => InstT.pc (fr_con S nm A hS c h)
  | .papp l P Q, h =>
    have f := fr_app S nm A hS l _ _ h
    InstT.papp f.2.2 (instT_of σ P f.1) (instT_of σ Q f.2.1)

end Frame

/-- A derivation as data: the tree of its steps. -/
inductive Der (Ax : List Pat) (Γ : Tm → Prop) : Tm → Type where
  | hyp {φ : Tm} : Γ φ → Der Ax Γ φ
  | ax (P : Pat) (σ : Nat → Tm) : P ∈ Ax → Der Ax Γ (P.inst σ)
  | mp {φ ψ : Tm} : Der Ax Γ (timp φ ψ) → Der Ax Γ φ → Der Ax Γ ψ
  | inst (i : Nat) (t φ φ' : Tm) : Sub i t φ φ' → Der Ax Γ (timp (tall i φ) φ')
  | dist (i : Nat) (φ ψ : Tm) : ¬ Free i φ → Der Ax Γ (timp (tall i (timp φ ψ)) (timp φ (tall i ψ)))
  | gen (i : Nat) {φ : Tm} : Der Ax Γ φ → Der Ax Γ (tall i φ)

/-- 29:C23 — a derivation as data derives its formula. -/
theorem der_prov {Ax : List Pat} {Γ : Tm → Prop} : ∀ {φ : Tm}, Der Ax Γ φ → Prov Ax Γ φ
  | _, .hyp h => Prov.hyp h
  | _, .ax P σ h => Prov.ax P σ h
  | _, .mp d1 d2 => Prov.mp (der_prov d1) (der_prov d2)
  | _, .inst i t a a' h => Prov.inst i t a a' h
  | _, .dist i a b h => Prov.dist i a b h
  | _, .gen i d => Prov.gen i (der_prov d)

/-- The terms that the steps of a derivation form: the formula of each line, and each substituted term. -/
def Der.terms {Ax : List Pat} {Γ : Tm → Prop} : ∀ {φ : Tm}, Der Ax Γ φ → List Tm
  | φ, .hyp _ => [φ]
  | _, .ax P σ _ => [P.inst σ]
  | ψ, .mp d1 d2 => ψ :: (d1.terms ++ d2.terms)
  | _, .inst i t a a' _ => [timp (tall i a) a', t]
  | _, .dist i a b _ => [timp (tall i (timp a b)) (timp a (tall i b))]
  | _, @Der.gen _ _ i a d => tall i a :: d.terms

theorem Der.concl_mem {Ax : List Pat} {Γ : Tm → Prop} : ∀ {φ : Tm} (d : Der Ax Γ φ), φ ∈ d.terms
  | _, .hyp _ => List.Mem.head _
  | _, .ax _ _ _ => List.Mem.head _
  | _, .mp _ _ => List.Mem.head _
  | _, .inst _ _ _ _ _ => List.Mem.head _
  | _, .dist _ _ _ _ => List.Mem.head _
  | _, .gen _ _ => List.Mem.head _

/-- The certificate of a derivation in the names `nm`: one line for each step, in the order of the steps. -/
def Der.cert {Ax : List Pat} {Γ : Tm → Prop} (nm : Tm → Nat) : ∀ {φ : Tm}, Der Ax Γ φ → List (Nat × Just)
  | φ, .hyp _ => [(nm φ, Just.hyp)]
  | _, .ax P σ _ => [(nm (P.inst σ), Just.ax P (fun k => nm (σ k)))]
  | ψ, @Der.mp _ _ φ _ d1 d2 => d1.cert nm ++ (d2.cert nm ++ [(nm ψ, Just.mp (nm φ) (nm (timp φ ψ)))])
  | _, .inst i t a a' _ => [(nm (timp (tall i a) a'), Just.inst (nm (.var i)) i (nm t) (nm a) (nm a') (nm (tall i a)))]
  | _, .dist i a b _ => [(nm (timp (tall i (timp a b)) (timp a (tall i b))),
      Just.dist (nm (.var i)) i (nm a) (nm b) (nm (timp a b)) (nm (tall i (timp a b))) (nm (tall i b)) (nm (timp a (tall i b))))]
  | _, @Der.gen _ _ i a d => d.cert nm ++ [(nm (tall i a), Just.gen (nm (.var i)) i (nm a))]

theorem valid_append (Ax : List Pat) (H : List Nat) (A : List Arrow) (d : Nat) :
    ∀ (l1 l2 : List (Nat × Just)) (done : List Nat), Valid Ax H A d done l1 →
      (∀ done', (∀ m, m ∈ done → m ∈ done') → (∀ m, m ∈ l1.map (fun p => p.1) → m ∈ done') → Valid Ax H A d done' l2) →
      Valid Ax H A d done (l1 ++ l2)
  | [], _, done, _, h => h done (fun _ hm => hm) (fun _ hm => nomatch hm)
  | (n, j) :: l1, l2, done, hv, h =>
    ⟨hv.1, valid_append Ax H A d l1 l2 (n :: done) hv.2 (fun done' h1 h2 =>
      h done' (fun m hm => h1 m (List.Mem.tail _ hm)) (fun m hm => by
        cases hm with
        | head => exact h1 n (List.Mem.head _)
        | tail _ h' => exact h2 m h'))⟩

theorem gnr {β : Type} (m : Nat) : ∀ (l1 l2 : List (Nat × β)), m ∈ l2.map (fun p => p.1) → m ∈ (l1 ++ l2).map (fun p => p.1)
  | [], _, h => h
  | _ :: l1, l2, h => List.Mem.tail _ (gnr m l1 l2 h)

/-- The encoding is complete, with every part explicit: let `nm` name the terms of `S`, let the table `A` hold the
formation arrow of every named term, and let `H` hold the names of the named hypotheses. Then the certificate of a
derivation whose terms are named is valid on `A` after any earlier lines, and it has a line for the derived formula. -/
theorem complete (Ax : List Pat) (S Γ : Tm → Prop) (nm : Tm → Nat) (A : List Arrow) (H : List Nat)
    (hS : ∀ τ, S τ → τ ≠ .var 0 → (∀ x, x ∈ argsOf τ → S x) ∧ arrOf nm τ ∈ A)
    (hH : ∀ φ, Γ φ → S φ → nm φ ∈ H) :
    ∀ {φ : Tm} (d : Der Ax Γ φ), (∀ τ, τ ∈ d.terms → S τ) → ∀ (done : List Nat),
      Valid Ax H A (nm (.var 0)) done (d.cert nm) ∧ nm φ ∈ (d.cert nm).map (fun p => p.1)
  | φ, .hyp hg, hs, _ => ⟨⟨hH φ hg (hs φ (List.Mem.head _)), trivial⟩, List.Mem.head _⟩
  | _, .ax P σ hmem, hs, _ =>
    ⟨⟨⟨hmem, instT_of S nm A hS σ P (hs _ (List.Mem.head _))⟩, trivial⟩, List.Mem.head _⟩
  | ψ, @Der.mp _ _ φ _ d1 d2, hs, done =>
    have h1 := complete Ax S Γ nm A H hS hH d1 (fun τ h => hs τ (List.Mem.tail _ (gl _ _ h)))
    have h2 := complete Ax S Γ nm A H hS hH d2 (fun τ h => hs τ (List.Mem.tail _ (gr _ _ h)))
    have sφψ : S (timp φ ψ) := hs _ (List.Mem.tail _ (gl _ _ d1.concl_mem))
    ⟨valid_append Ax H A _ (d1.cert nm) _ done (h1 done).1 (fun done' _ g2 =>
        valid_append Ax H A _ (d2.cert nm) _ done' (h2 done').1 (fun _ k1 k2 =>
          ⟨⟨k2 _ (h2 done').2, k1 _ (g2 _ (h1 done).2), (fr_app S nm A hS 0 φ ψ sφψ).2.2⟩, trivial⟩)),
      gnr _ (d1.cert nm) _ (gnr _ (d2.cert nm) _ (List.Mem.head _))⟩
  | _, .inst i t a a' hsub, hs, _ =>
    have h0 := fr_app S nm A hS 0 _ _ (hs _ (List.Mem.head _))
    have hq := fr_all S nm A hS _ _ h0.1
    ⟨⟨⟨isVar_of S nm A hS i hq.1, hq.2.2,
        subT_of S nm A hS i t (hs t (List.Mem.tail _ (List.Mem.head _))) a a' hsub hq.2.1 h0.2.1, h0.2.2⟩, trivial⟩,
      List.Mem.head _⟩
  | _, .dist i a b hno, hs, _ =>
    have h0 := fr_app S nm A hS 0 _ _ (hs _ (List.Mem.head _))
    have hl := fr_all S nm A hS _ _ h0.1
    have hpq := fr_app S nm A hS 0 _ _ hl.2.1
    have hr := fr_app S nm A hS 0 _ _ h0.2.1
    have haq := fr_all S nm A hS _ _ hr.2.1
    ⟨⟨⟨isVar_of S nm A hS i hl.1, noFree_of S nm A hS i a hpq.1 hno, hpq.2.2, hl.2.2, haq.2.2, hr.2.2, h0.2.2⟩, trivial⟩,
      List.Mem.head _⟩
  | _, @Der.gen _ _ i a d, hs, done =>
    have h1 := complete Ax S Γ nm A H hS hH d (fun τ h => hs τ (List.Mem.tail _ h))
    have f := fr_all S nm A hS _ _ (hs _ (List.Mem.head _))
    ⟨valid_append Ax H A _ (d.cert nm) _ done (h1 done).1 (fun _ _ g2 =>
        ⟨⟨isVar_of S nm A hS i f.1, g2 _ (h1 done).2, f.2.2⟩, trivial⟩),
      gnr _ (d.cert nm) _ (List.Mem.head _)⟩

/-- The operation and the arguments determine a term other than the datum. -/
theorem tm_inj : ∀ (τ τ' : Tm), opOf τ = opOf τ' → argsOf τ = argsOf τ' → τ ≠ .var 0 → τ' ≠ .var 0 → τ = τ'
  | .var 0, _, _, _, h, _ => absurd rfl h
  | .var (_ + 1), .var 0, _, _, _, h => absurd rfl h
  | .con _, .var 0, _, _, _, h => absurd rfl h
  | .app _ _ _, .var 0, _, _, _, h => absurd rfl h
  | .all _ _, .var 0, _, _, _, h => absurd rfl h
  | .var (j + 1), .var (k + 1), _, h, _, _ => by
    have h' : [Tm.var j] = [Tm.var k] := h
    have e := (List.cons.inj h').1
    injection e with e'
    rw [e']
  | .var (j + 1), .con _, _, h, _, _ => have h' : [Tm.var j] = [] := h; nomatch h'
  | .var (j + 1), .app _ a b, _, h, _, _ => have h' : [Tm.var j] = [a, b] := h; nomatch (List.cons.inj h').2
  | .var (j + 1), .all m b, _, h, _, _ => have h' : [Tm.var j] = [Tm.var m, b] := h; nomatch (List.cons.inj h').2
  | .con _, .var (k + 1), _, h, _, _ => have h' : [] = [Tm.var k] := h; nomatch h'
  | .con c, .con c', h, _, _, _ => by
    have h' : c = c' := h
    rw [h']
  | .con _, .app _ a b, _, h, _, _ => have h' : [] = [a, b] := h; nomatch h'
  | .con _, .all m b, _, h, _, _ => have h' : [] = [Tm.var m, b] := h; nomatch h'
  | .app _ a b, .var (k + 1), _, h, _, _ => have h' : [a, b] = [Tm.var k] := h; nomatch (List.cons.inj h').2
  | .app _ a b, .con _, _, h, _, _ => have h' : [a, b] = [] := h; nomatch h'
  | .app l a b, .app l' a' b', h1, h, _, _ => by
    have h' : [a, b] = [a', b'] := h
    have h1' : l + 1 = l' + 1 := h1
    rw [(List.cons.inj h').1, (List.cons.inj (List.cons.inj h').2).1, Nat.succ.inj h1']
  | .app l _ _, .all _ _, h1, _, _, _ => have h1' : l + 1 = 0 := h1; nomatch h1'
  | .all m b, .var (k + 1), _, h, _, _ => have h' : [Tm.var m, b] = [Tm.var k] := h; nomatch (List.cons.inj h').2
  | .all m b, .con _, _, h, _, _ => have h' : [Tm.var m, b] = [] := h; nomatch h'
  | .all _ _, .app l _ _, h1, _, _, _ => have h1' : 0 = l + 1 := h1; nomatch h1'
  | .all m b, .all m' b', _, h, _, _ => by
    have h' : [Tm.var m, b] = [Tm.var m', b'] := h
    have e := (List.cons.inj h').1
    injection e with e'
    rw [e', (List.cons.inj (List.cons.inj h').2).1]

theorem nm_map_inj (S : Tm → Prop) (nm : Tm → Nat) (den : Nat → Tm) (hinv : ∀ φ, S φ → den (nm φ) = φ) :
    ∀ (l l' : List Tm), (∀ x, x ∈ l → S x) → (∀ x, x ∈ l' → S x) → l.map nm = l'.map nm → l = l'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => nomatch h
  | _ :: _, [], _, _, h => nomatch h
  | x :: xs, y :: ys, hl, hm, h => by
    have hh := List.cons.inj h
    have e1 : x = y := by
      rw [← hinv x (hl x (List.Mem.head _)), ← hinv y (hm y (List.Mem.head _)), hh.1]
    have e2 : xs = ys := nm_map_inj S nm den hinv xs ys (fun z hz => hl z (List.Mem.tail _ hz))
      (fun z hz => hm z (List.Mem.tail _ hz)) hh.2
    rw [e1, e2]

theorem mapS_lt (S : Tm → Prop) (nm : Tm → Nat) (t : Nat) (hlt : ∀ φ, S φ → nm φ < t) :
    ∀ (l : List Tm), (∀ x, x ∈ l → S x) → ∀ n, n ∈ l.map nm → n < t
  | [], _, _, h => nomatch h
  | x :: xs, hl, n, h => by
    cases h with
    | head => exact hlt x (hl x (List.Mem.head _))
    | tail _ h' => exact mapS_lt S nm t hlt xs (fun z hz => hl z (List.Mem.tail _ hz)) n h'

/-- The table of a naming passes in the universe of its own trace, and that universe reads the operations as the
formation of the next variable, of the constants, of the quantifications and of the binary symbols. -/
theorem frame_passes (S : Tm → Prop) (nm : Tm → Nat) (den : Nat → Tm) (A : List Arrow) (t : Nat)
    (hS : ∀ τ, S τ → τ ≠ .var 0 → ∀ x, x ∈ argsOf τ → S x)
    (hlt : ∀ φ, S φ → nm φ < t) (hinv : ∀ φ, S φ → den (nm φ) = φ)
    (hA : ∀ ar, ar ∈ A → ∃ τ, S τ ∧ τ ≠ .var 0 ∧ ar = arrOf nm τ) :
    Passes ⟨t, A⟩ (minimal ⟨t, A⟩) (fun i => i) ∧ Reads (minimal ⟨t, A⟩) den := by
  have key : ∀ τ τ', S τ → τ ≠ .var 0 → S τ' → τ' ≠ .var 0 → (arrOf nm τ).op = (arrOf nm τ').op →
      (arrOf nm τ).args = (arrOf nm τ').args → τ = τ' := fun τ τ' hs hne hs' hne' h1 h2 =>
    tm_inj τ τ' h1 (nm_map_inj S nm den hinv _ _ (hS τ hs hne) (hS τ' hs' hne') h2) hne hne'
  have spec : ∀ l args z, look l args A = some z →
      ∃ τ, S τ ∧ τ ≠ .var 0 ∧ opOf τ = l ∧ (argsOf τ).map nm = args ∧ nm τ = z := fun l args z h =>
    match look_spec l args A z h with
    | ⟨ar, har, h1, h2, h3⟩ =>
      match hA ar har with
      | ⟨τ, hs, hne, heq⟩ =>
        ⟨τ, hs, hne, by rw [heq] at h1; exact h1, by rw [heq] at h2; exact h2, by rw [heq] at h3; exact h3⟩
  refine ⟨⟨fun _ hi => hi, fun _ _ _ _ h => h, fun ar har => ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact match hA ar har with
      | ⟨τ, hs, hne, heq⟩ => by
        refine ⟨?_, ?_, ?_⟩
        · rw [heq]; exact mapS_lt S nm t hlt (argsOf τ) (hS τ hs hne)
        · rw [heq]; exact hlt τ hs
        · show look ar.op (ar.args.map fun i => i) A = some ar.out
          rw [map_id']
          exact match look_some ar A har with
            | ⟨r, hr⟩ =>
              match look_spec ar.op ar.args A r hr with
              | ⟨b2, hb2, h1, h2, h3⟩ =>
                match hA b2 hb2 with
                | ⟨τ2, hs2, hne2, heq2⟩ => by
                  have e : τ2 = τ := key τ2 τ hs2 hne2 hs hne (by rw [← heq2, ← heq]; exact h1)
                    (by rw [← heq2, ← heq]; exact h2)
                  have e' : b2 = ar := by rw [heq2, heq, e]
                  rw [hr, ← h3, e']
  · intro x z h j hj
    exact match spec 0 [x] z h with
      | ⟨τ, hs, hne, h1, h2, h3⟩ => by
        cases τ with
        | var k =>
          cases k with
          | zero => exact absurd rfl hne
          | succ k =>
            have sk : S (.var k) := hS _ hs hne _ (List.Mem.head _)
            have h2' : [nm (.var k)] = [x] := h2
            rw [← (List.cons.inj h2').1, hinv _ sk] at hj
            injection hj with hk
            rw [← h3, hinv _ hs, hk]
        | con c => have h2' : ([] : List Nat) = [x] := h2; exact nomatch h2'
        | app l a b => have h2' : [nm a, nm b] = [x] := h2; exact nomatch (List.cons.inj h2').2
        | all m b => have h2' : [nm (.var m), nm b] = [x] := h2; exact nomatch (List.cons.inj h2').2
  · intro c z h
    exact match spec c [] z h with
      | ⟨τ, hs, hne, h1, h2, h3⟩ => by
        cases τ with
        | var k =>
          cases k with
          | zero => exact absurd rfl hne
          | succ k => have h2' : [nm (.var k)] = [] := h2; exact nomatch h2'
        | con c' =>
          have h1' : c' = c := h1
          rw [← h3, hinv _ hs, h1']
        | app l a b => have h2' : [nm a, nm b] = [] := h2; exact nomatch h2'
        | all m b => have h2' : [nm (.var m), nm b] = [] := h2; exact nomatch h2'
  · intro x y z h m' hm
    exact match spec 0 [x, y] z h with
      | ⟨τ, hs, hne, h1, h2, h3⟩ => by
        cases τ with
        | var k =>
          cases k with
          | zero => exact absurd rfl hne
          | succ k => have h2' : [nm (.var k)] = [x, y] := h2; exact nomatch (List.cons.inj h2').2
        | con c' => have h2' : ([] : List Nat) = [x, y] := h2; exact nomatch h2'
        | app l a b => have h1' : l + 1 = 0 := h1; exact nomatch h1'
        | all m b =>
          have sv : S (.var m) := hS _ hs hne _ (List.Mem.head _)
          have sb : S b := hS _ hs hne _ (List.Mem.tail _ (List.Mem.head _))
          have h2' : [nm (.var m), nm b] = [x, y] := h2
          rw [← (List.cons.inj h2').1, hinv _ sv] at hm
          injection hm with hk
          rw [← (List.cons.inj (List.cons.inj h2').2).1, ← h3, hinv _ hs, hinv _ sb, hk]
  · intro l x y z h
    exact match spec (l + 1) [x, y] z h with
      | ⟨τ, hs, hne, h1, h2, h3⟩ => by
        cases τ with
        | var k =>
          cases k with
          | zero => exact absurd rfl hne
          | succ k => have h2' : [nm (.var k)] = [x, y] := h2; exact nomatch (List.cons.inj h2').2
        | con c' => have h2' : ([] : List Nat) = [x, y] := h2; exact nomatch h2'
        | app l' a b =>
          have sa : S a := hS _ hs hne _ (List.Mem.head _)
          have sb : S b := hS _ hs hne _ (List.Mem.tail _ (List.Mem.head _))
          have h2' : [nm a, nm b] = [x, y] := h2
          have h1' : l' + 1 = l + 1 := h1
          rw [← (List.cons.inj h2').1, ← (List.cons.inj (List.cons.inj h2').2).1, ← h3, hinv _ hs, hinv _ sa,
            hinv _ sb, Nat.succ.inj h1']
        | all m b => have h1' : 0 = l + 1 := h1; exact nomatch h1'

/-! ### The terms of a derivation as a closed list, its table, and the certificate -/

/-- The variables down to the datum. -/
def vars : Nat → List Tm
  | 0 => [.var 0]
  | j + 1 => .var (j + 1) :: vars j

/-- The subterms of a term, with the chain of variables down to the datum. -/
def subs : Tm → List Tm
  | .var j => vars j
  | .con c => [.con c]
  | .app l a b => .app l a b :: (subs a ++ subs b)
  | .all m b => .all m b :: (vars m ++ subs b)

def Closed (F : List Tm) : Prop := ∀ τ, τ ∈ F → τ ≠ .var 0 → ∀ x, x ∈ argsOf τ → x ∈ F

theorem self_vars : ∀ (j : Nat), Tm.var j ∈ vars j
  | 0 => List.Mem.head _
  | _ + 1 => List.Mem.head _

theorem closed_vars : ∀ (j : Nat), Closed (vars j)
  | 0 => fun τ h hne _ _ => by
    cases h with
    | head => exact absurd rfl hne
    | tail _ h' => exact nomatch h'
  | j + 1 => fun τ h hne x hx => by
    cases h with
    | head =>
      have hx' : x ∈ [Tm.var j] := hx
      cases hx' with
      | head => exact List.Mem.tail _ (self_vars j)
      | tail _ h' => exact nomatch h'
    | tail _ h' => exact List.Mem.tail _ (closed_vars j τ h' hne x hx)

theorem self_subs : ∀ (φ : Tm), φ ∈ subs φ
  | .var j => self_vars j
  | .con _ => List.Mem.head _
  | .app _ _ _ => List.Mem.head _
  | .all _ _ => List.Mem.head _

theorem closed_app (F G : List Tm) (hF : Closed F) (hG : Closed G) : Closed (F ++ G) := fun τ h hne x hx =>
  (gor F G h).elim (fun h1 => gl _ _ (hF τ h1 hne x hx)) (fun h1 => gr _ _ (hG τ h1 hne x hx))

theorem closed_bin (n a b : Tm) (La Lb : List Tm) (hn : argsOf n = [a, b]) (ha : a ∈ La) (hb : b ∈ Lb)
    (ca : Closed La) (cb : Closed Lb) : Closed (n :: (La ++ Lb)) := fun τ h hne x hx => by
  cases h with
  | head =>
    rw [hn] at hx
    cases hx with
    | head => exact List.Mem.tail _ (gl _ _ ha)
    | tail _ h' =>
      cases h' with
      | head => exact List.Mem.tail _ (gr _ _ hb)
      | tail _ h'' => exact nomatch h''
  | tail _ h' => exact List.Mem.tail _ (closed_app La Lb ca cb τ h' hne x hx)

theorem closed_subs : ∀ (φ : Tm), Closed (subs φ)
  | .var j => closed_vars j
  | .con _ => fun τ h _ x hx => by
    cases h with
    | head => exact nomatch hx
    | tail _ h' => exact nomatch h'
  | .app _ a b => closed_bin _ a b _ _ rfl (self_subs a) (self_subs b) (closed_subs a) (closed_subs b)
  | .all m b => closed_bin _ (.var m) b _ _ rfl (self_vars m) (self_subs b) (closed_vars m) (closed_subs b)

def subsL : List Tm → List Tm
  | [] => []
  | g :: r => subs g ++ subsL r

theorem closed_subsL : ∀ (G : List Tm), Closed (subsL G)
  | [] => fun _ h _ _ _ => nomatch h
  | g :: r => closed_app _ _ (closed_subs g) (closed_subsL r)

theorem mem_subsL (x : Tm) : ∀ (G : List Tm), x ∈ G → x ∈ subsL G
  | [], h => nomatch h
  | g :: r, h => by
    cases h with
    | head => exact gl _ _ (self_subs x)
    | tail _ h' => exact gr _ _ (mem_subsL x r h')

/-- The table of a list of terms: the formation arrow of every term of `L` other than the datum, in the names of `F`. -/
def arrs (F : List Tm) : List Tm → List Arrow
  | [] => []
  | τ :: r => if τ = .var 0 then arrs F r else arrOf (fun x => gidx x F) τ :: arrs F r

theorem arrs_mem (F : List Tm) (τ : Tm) (hne : τ ≠ .var 0) : ∀ (L : List Tm), τ ∈ L →
    arrOf (fun x => gidx x F) τ ∈ arrs F L
  | [], h => nomatch h
  | y :: r, h => by
    by_cases hc : y = .var 0
    · have e : arrs F (y :: r) = arrs F r :=
        (ite_eq_left hc : (if y = .var 0 then arrs F r else arrOf (fun x => gidx x F) y :: arrs F r) = arrs F r)
      have h' : τ ∈ r := by
        cases h with
        | head => exact absurd hc hne
        | tail _ h' => exact h'
      rw [e]; exact arrs_mem F τ hne r h'
    · have e : arrs F (y :: r) = arrOf (fun x => gidx x F) y :: arrs F r :=
        (ite_eq_right hc : (if y = .var 0 then arrs F r else arrOf (fun x => gidx x F) y :: arrs F r) = _)
      rw [e]
      cases h with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail _ (arrs_mem F τ hne r h')

theorem arrs_spec (F : List Tm) (ar : Arrow) : ∀ (L : List Tm), ar ∈ arrs F L →
    ∃ τ, τ ∈ L ∧ τ ≠ .var 0 ∧ ar = arrOf (fun x => gidx x F) τ
  | [], h => nomatch h
  | y :: r, h => by
    by_cases hc : y = .var 0
    · have e : arrs F (y :: r) = arrs F r :=
        (ite_eq_left hc : (if y = .var 0 then arrs F r else arrOf (fun x => gidx x F) y :: arrs F r) = arrs F r)
      rw [e] at h
      exact match arrs_spec F ar r h with
        | ⟨τ, hm, hne, he⟩ => ⟨τ, List.Mem.tail _ hm, hne, he⟩
    · have e : arrs F (y :: r) = arrOf (fun x => gidx x F) y :: arrs F r :=
        (ite_eq_right hc : (if y = .var 0 then arrs F r else arrOf (fun x => gidx x F) y :: arrs F r) = _)
      rw [e] at h
      cases h with
      | head => exact ⟨y, List.Mem.head _, hc, rfl⟩
      | tail _ h' =>
        exact match arrs_spec F ar r h' with
          | ⟨τ, hm, hne, he⟩ => ⟨τ, List.Mem.tail _ hm, hne, he⟩

def namesOf (F : List Tm) : List Tm → List Nat
  | [] => []
  | g :: r => gidx g F :: namesOf F r

theorem namesOf_mem (F : List Tm) (x : Tm) : ∀ (G : List Tm), x ∈ G → gidx x F ∈ namesOf F G
  | [], h => nomatch h
  | _ :: r, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (namesOf_mem F x r h')

theorem namesOf_spec (F : List Tm) (n : Nat) : ∀ (G : List Tm), n ∈ namesOf F G → ∃ g, g ∈ G ∧ n = gidx g F
  | [], h => nomatch h
  | g :: r, h => by
    cases h with
    | head => exact ⟨g, List.Mem.head _, rfl⟩
    | tail _ h' =>
      exact match namesOf_spec F n r h' with
        | ⟨g', hm, he⟩ => ⟨g', List.Mem.tail _ hm, he⟩

/-- The terms of a certificate: the subterms of the terms that the derivation forms and of the hypotheses, with the
variables down to the datum. -/
def Der.list {Ax : List Pat} {Γ : Tm → Prop} {φ : Tm} (G : List Tm) (d : Der Ax Γ φ) : List Tm :=
  subsL (d.terms ++ G) ++ vars 0

/-- 29:C23 — a derivation has a certificate, and every part of it is explicit. Let `d` be a derivation of `φ` from the
list `G` of hypotheses, let `F = d.list G` and let a term be named by its position in `F`. The table of `F` has
`F.length` names. It passes in the universe of its own trace, which reads the operations as the formation of terms,
and the name of the datum names `var 0`. The hypothesis names name members of `G`. The certificate of `d`, one line
for each step, is valid on the table, and one of its lines names `φ`. -/
theorem certified (Ax : List Pat) (G : List Tm) (φ : Tm) (d : Der Ax (fun x => x ∈ G) φ) :
    Passes ⟨(d.list G).length, arrs (d.list G) (d.list G)⟩ (minimal ⟨(d.list G).length, arrs (d.list G) (d.list G)⟩)
        (fun i => i) ∧
      Reads (minimal ⟨(d.list G).length, arrs (d.list G) (d.list G)⟩) (gnth (.var 0) (d.list G)) ∧
      gnth (.var 0) (d.list G) (gidx (.var 0) (d.list G)) = .var 0 ∧
      (∀ h, h ∈ namesOf (d.list G) G → gnth (.var 0) (d.list G) h ∈ G) ∧
      Valid Ax (namesOf (d.list G) G) (arrs (d.list G) (d.list G)) (gidx (.var 0) (d.list G)) []
        (d.cert (fun x => gidx x (d.list G))) ∧
      gidx φ (d.list G) ∈ (d.cert (fun x => gidx x (d.list G))).map (fun p => p.1) ∧
      gnth (.var 0) (d.list G) (gidx φ (d.list G)) = φ := by
  have cF : Closed (d.list G) := closed_app _ _ (closed_subsL _) (closed_vars 0)
  have inF : ∀ τ, τ ∈ d.terms ++ G → τ ∈ d.list G := fun τ h => gl _ _ (mem_subsL τ _ h)
  have fr := frame_passes (fun x => x ∈ d.list G) (fun x => gidx x (d.list G)) (gnth (.var 0) (d.list G))
    (arrs (d.list G) (d.list G)) (d.list G).length cF (fun x hx => gidx_lt x _ hx) (fun x hx => gnth_idx (.var 0) x _ hx)
    (fun ar har => arrs_spec _ ar _ har)
  have cp := complete Ax (fun x => x ∈ d.list G) (fun x => x ∈ G) (fun x => gidx x (d.list G)) (arrs (d.list G) (d.list G))
    (namesOf (d.list G) G) (fun τ hτ hne => ⟨cF τ hτ hne, arrs_mem _ τ hne _ hτ⟩)
    (fun x hx _ => namesOf_mem _ x G hx) d (fun τ h => inF τ (gl _ _ h)) []
  exact ⟨fr.1, fr.2, gnth_idx (Tm.var 0) (Tm.var 0) _ (gr _ _ (self_vars 0)),
    fun h hh => match namesOf_spec _ h G hh with
      | ⟨g, hg, he⟩ => by rw [he, gnth_idx (Tm.var 0) g _ (inF g (gr _ _ hg))]; exact hg,
    cp.1, cp.2, gnth_idx (Tm.var 0) φ _ (inF φ (gl _ _ d.concl_mem))⟩

end FRC.Derivation
