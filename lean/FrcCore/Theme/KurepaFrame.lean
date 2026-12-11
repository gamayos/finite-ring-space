import FrcCore.Theme.Logic
import FrcCore.Theme.KurepaStep

/-!
# FrcCore.Theme.KurepaFrame — Kurepa's statement as a bounded sentence (24-kurepa)

For a cardinality `ℓ = m + 1 ≥ 2`, `sentenceAt m` is a sentence of the `Δ₀` language of 5:B6 (`FRC.Logic.Form`):
"the walk of `ℓ` steps `f ↦ (n + 1) f`, `s ↦ s + f` on the residues below `ℓ`, from `f = 1`, `s = 0`, does not end
at `s = 0`". Each step is stated with its quotients, so that every term stays below `ℓ²` (`sentenceAt_bound`).
Over `ℕ` the sentence holds exactly when `ℓ` does not divide the left factorial `K ℓ` (`sentenceAt_sem`). By the
bounded stability of 5:B6 it has the same value in every frame `W_N` with `ℓ² ≤ N` (`sentence_frame`).
`windowSentence k` is the conjunction over the cardinalities `3, …, k + 3` (`window_frame`); true in such a frame,
it gives Kurepa's statement at `k + 3` (`window_kurepa`). A window whose check passes has its sentence true in
every frame of at least `(k + 3)²` states (`window_true`). At `ℓ = 2` the sentence is false (`frame_two`).
The sentence "`n` is prime" of the same language has every term at most `n²`; in a frame of more than `n²` states it
holds exactly when the count `n` is prime (`prime_frame`): a prime residue of a frame is a prime cardinality. Under
Kurepa's statement at `N`, the sentence of every prime count of at least three states up to `N` holds in every frame
that reaches its square (`residue_kurepa`). In a frame `W_N` with `N ≤ m` the numeral `m` has no value, so the
sentence of the cardinality `ℓ = m + 1` is false there, whatever the residue of `K ℓ` is: a frame holds the sentence of
no cardinality above itself (`sentence_beyond_frame`). No axioms.
-/

namespace FRC

namespace Kurepa

open FRC.Logic

/-! ### Booleans, bounds and arithmetic -/

theorem bnot_true : ∀ {b : Bool}, (!b) = true ↔ ¬ (b = true)
  | true => ⟨fun h => Bool.noConfusion h, fun h => absurd rfl h⟩
  | false => ⟨fun _ h => Bool.noConfusion h, fun _ => rfl⟩

theorem band_true : ∀ {a b : Bool}, (a && b) = true ↔ (a = true ∧ b = true)
  | true, true => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  | true, false => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.2⟩
  | false, _ => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.1⟩

theorem imp_bool : ∀ {a b : Bool}, (!(a && !b)) = true ↔ (a = true → b = true)
  | true, true => ⟨fun _ _ => rfl, fun _ => rfl⟩
  | true, false => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion (h rfl)⟩
  | false, _ => ⟨fun _ h => Bool.noConfusion h, fun _ => rfl⟩

theorem mx_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : mx a b ≤ c := by
  unfold mx
  match Nat.decLe a b with
  | isTrue h => rw [ite_eq_left h]; exact hb
  | isFalse h => rw [ite_eq_right h]; exact ha

theorem maxBelow_le {f : Nat → Nat} {M : Nat} : ∀ n, (∀ x, x < n → f x ≤ M) → maxBelow f n ≤ M
  | 0, _ => Nat.zero_le M
  | n + 1, h => mx_le (h n (Nat.lt_succ_self n)) (maxBelow_le n (fun x hx => h x (Nat.lt_succ_of_lt hx)))

theorem evalT_num (env : Nat → Nat) : ∀ n, evalT env (num n) = n
  | 0 => rfl
  | n + 1 => congrArg (fun x => x + 1) (evalT_num env n)

theorem boundT_num_le (env : Nat → Nat) : ∀ n, boundT env (num n) ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    show mx (mx (boundT env (num n)) 1) (evalT env (num n) + 1) ≤ n + 1
    rw [evalT_num]
    exact mx_le (mx_le (Nat.le_succ_of_le (boundT_num_le env n)) (Nat.succ_le_succ (Nat.zero_le n)))
      (Nat.le_refl _)

theorem bT_add {env : Nat → Nat} {s t : Term} {M : Nat} (hs : boundT env s ≤ M) (ht : boundT env t ≤ M)
    (h : evalT env s + evalT env t ≤ M) : boundT env (Term.add s t) ≤ M := mx_le (mx_le hs ht) h

theorem bT_mul {env : Nat → Nat} {s t : Term} {M : Nat} (hs : boundT env s ≤ M) (ht : boundT env t ≤ M)
    (h : evalT env s * evalT env t ≤ M) : boundT env (Term.mul s t) ≤ M := mx_le (mx_le hs ht) h

theorem bF_eq {env : Nat → Nat} {s t : Term} {M : Nat} (hs : boundT env s ≤ M) (ht : boundT env t ≤ M) :
    boundF env (Form.eq s t) ≤ M := mx_le hs ht

theorem bF_conj {env : Nat → Nat} {φ ψ : Form} {M : Nat} (hφ : boundF env φ ≤ M) (hψ : boundF env ψ ≤ M) :
    boundF env (Form.conj φ ψ) ≤ M := mx_le hφ hψ

theorem bF_ball {env : Nat → Nat} {t : Term} {φ : Form} {M : Nat} (ht : boundT env t ≤ M)
    (h : ∀ x, x < evalT env t + 1 → boundF (cons x env) φ ≤ M) : boundF env (Form.ball t φ) ≤ M :=
  mx_le ht (maxBelow_le _ h)

theorem mul_le_mul' {a b c d : Nat} (ha : a ≤ c) (hb : b ≤ d) : a * b ≤ c * d :=
  Nat.le_trans (Nat.mul_le_mul_left a hb)
    (by rw [Nat.mul_comm a d, Nat.mul_comm c d]; exact Nat.mul_le_mul_left d ha)

theorem le_mul_succ (m : Nat) : m ≤ m * (m + 1) := by
  have e := Nat.mul_le_mul_left m (Nat.succ_le_succ (Nat.zero_le m))
  rw [Nat.mul_one] at e
  exact e

theorem succ_le_mul_succ {m : Nat} (hm : 1 ≤ m) : m + 1 ≤ m * (m + 1) := by
  have e := Nat.mul_le_mul_left (m + 1) hm
  rw [Nat.mul_one, Nat.mul_comm (m + 1) m] at e
  exact e

theorem quot_lt {L c r x b : Nat} (h : x = L * c + r) (hx : x < L * b) : c < b :=
  match Nat.lt_or_ge c b with
  | .inl h' => h'
  | .inr h' =>
    absurd (Nat.lt_of_lt_of_le hx (Nat.le_trans (Nat.mul_le_mul_left L h')
      (by rw [h]; exact Nat.le_add_right (L * c) r : L * c ≤ x))) (Nat.lt_irrefl x)

theorem stepK_lt (m : Nat) : ∀ n, (stepK (m + 1) n).1 < m + 1 ∧ (stepK (m + 1) n).2 < m + 1
  | 0 => ⟨Nat.mod_lt 1 (Nat.zero_lt_succ m), Nat.zero_lt_succ m⟩
  | _ + 1 => ⟨Nat.mod_lt _ (Nat.zero_lt_succ m), Nat.mod_lt _ (Nat.zero_lt_succ m)⟩

/-! ### The sentence -/

/-- One step of the walk, in the context `s', f', e, c, s, f` (variables 0 to 5):
`(n + 1) f = c ℓ + f'` and `s + f = e ℓ + s'`, with `ℓ = m + 1`. -/
def stepCond (m n : Nat) : Form :=
  Form.conj
    (Form.eq (Term.mul (num (n + 1)) (Term.var 5)) (Term.add (Term.mul (Term.var 3) (num (m + 1))) (Term.var 1)))
    (Form.eq (Term.add (Term.var 4) (Term.var 5)) (Term.add (Term.mul (Term.var 2) (num (m + 1))) (Term.var 0)))

/-- The walk from the state `(f, s) = (n! mod ℓ, K n mod ℓ)` (variables 1 and 0), `r` steps on: "the last `s` is
not `0`". Each step quantifies the quotients `c ≤ m`, `e ≤ 1` and the next state `f', s' ≤ m`. -/
def walkF (m : Nat) : Nat → Nat → Form
  | 0, _ => Form.neg (Form.eq (Term.var 0) Term.zero)
  | r + 1, n => Form.ball (num m) (Form.ball Term.one (Form.ball (num m) (Form.ball (num m)
      (Form.neg (Form.conj (stepCond m n) (Form.neg (walkF m r (n + 1))))))))

/-- Kurepa's statement on the cardinality `ℓ = m + 1`, as a closed `Δ₀` sentence: from `f = 1`, `s = 0`, the walk
of `ℓ` steps does not end at `s = 0`. -/
def sentenceAt (m : Nat) : Form :=
  Form.ball Term.one (Form.ball Term.zero
    (Form.neg (Form.conj (Form.conj (Form.eq (Term.var 1) Term.one) (Form.eq (Term.var 0) Term.zero))
      (Form.neg (walkF m (m + 1) 0)))))

/-! ### The value over `ℕ` -/

theorem ball_iff (env : Nat → Nat) (t : Term) (φ : Form) :
    evalF env (Form.ball t φ) = true ↔ ∀ x, x < evalT env t + 1 → evalF (cons x env) φ = true :=
  allBelow_iff _ _

theorem neg_conj_neg_iff (env : Nat → Nat) (φ ψ : Form) :
    evalF env (Form.neg (Form.conj φ (Form.neg ψ))) = true ↔ (evalF env φ = true → evalF env ψ = true) :=
  imp_bool

theorem cond_iff (m n : Nat) (env : Nat → Nat) (c e f' s' : Nat) :
    evalF (cons s' (cons f' (cons e (cons c env)))) (stepCond m n) = true ↔
      ((n + 1) * env 1 = c * (m + 1) + f' ∧ env 0 + env 1 = e * (m + 1) + s') := by
  show (decide (evalT (cons s' (cons f' (cons e (cons c env)))) (num (n + 1)) * env 1 =
          c * evalT (cons s' (cons f' (cons e (cons c env)))) (num (m + 1)) + f') &&
        decide (env 0 + env 1 = e * evalT (cons s' (cons f' (cons e (cons c env)))) (num (m + 1)) + s')) = true ↔ _
  rw [evalT_num, evalT_num]
  exact ⟨fun h => ⟨of_decide_eq_true (band_true.mp h).1, of_decide_eq_true (band_true.mp h).2⟩,
    fun h => band_true.mpr ⟨decide_eq_true h.1, decide_eq_true h.2⟩⟩

theorem step_iff (m r n : Nat) (env : Nat → Nat) :
    evalF env (walkF m (r + 1) n) = true ↔
      ∀ c, c < m + 1 → ∀ e, e < 1 + 1 → ∀ f', f' < m + 1 → ∀ s', s' < m + 1 →
        evalF (cons s' (cons f' (cons e (cons c env)))) (stepCond m n) = true →
        evalF (cons s' (cons f' (cons e (cons c env)))) (walkF m r (n + 1)) = true :=
  ⟨fun h c hc e he f' hf s' hs =>
      (neg_conj_neg_iff _ _ _).mp
        ((ball_iff _ _ _).mp ((ball_iff _ _ _).mp ((ball_iff _ _ _).mp
          ((ball_iff _ _ _).mp h c (by rw [evalT_num]; exact hc)) e he)
          f' (by rw [evalT_num]; exact hf)) s' (by rw [evalT_num]; exact hs)),
   fun h => (ball_iff _ _ _).mpr (fun c hc => (ball_iff _ _ _).mpr (fun e he => (ball_iff _ _ _).mpr (fun f' hf =>
      (ball_iff _ _ _).mpr (fun s' hs => (neg_conj_neg_iff _ _ _).mpr
        (h c (by rw [evalT_num] at hc; exact hc) e he f' (by rw [evalT_num] at hf; exact hf)
          s' (by rw [evalT_num] at hs; exact hs))))))⟩

/-- The walk formula over `ℕ`: from the state after `n` steps, `r` further steps do not end at `0`. -/
theorem walkF_sem (m : Nat) : ∀ r n (env : Nat → Nat), n + r ≤ m + 1 →
    env 0 = (stepK (m + 1) n).2 → env 1 = (stepK (m + 1) n).1 →
    (evalF env (walkF m r n) = true ↔ (stepK (m + 1) (n + r)).2 ≠ 0)
  | 0, n, env, _, h0, _ => by
    show (!(decide (env 0 = 0))) = true ↔ (stepK (m + 1) n).2 ≠ 0
    rw [h0]
    exact bnot_true.trans ⟨fun h e => h (decide_eq_true e), fun h e => h (of_decide_eq_true e)⟩
  | r + 1, n, env, hnr, h0, h1 => by
    have hℓ : 0 < m + 1 := Nat.zero_lt_succ m
    have hlt := stepK_lt m n
    have hnm : n + 1 ≤ m + 1 := Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right n r)) hnr
    have hnr' : n + 1 + r ≤ m + 1 := by rw [Nat.succ_add]; exact hnr
    have hs1 : ((n + 1) * env 1) % (m + 1) = (stepK (m + 1) (n + 1)).1 :=
      congrArg (fun x => ((n + 1) * x) % (m + 1)) h1
    have hs2 : (env 0 + env 1) % (m + 1) = (stepK (m + 1) (n + 1)).2 :=
      (congrArg (fun x => (x + env 1) % (m + 1)) h0).trans
        (congrArg (fun x => ((stepK (m + 1) n).2 + x) % (m + 1)) h1)
    have hgoal : (stepK (m + 1) (n + (r + 1))).2 = (stepK (m + 1) (n + 1 + r)).2 :=
      congrArg (fun k => (stepK (m + 1) k).2) (Nat.succ_add n r).symm
    rw [hgoal]
    have hf1 : env 1 < m + 1 := by rw [h1]; exact hlt.1
    have hs0 : env 0 < m + 1 := by rw [h0]; exact hlt.2
    constructor
    · intro h
      obtain ⟨cq, hcq⟩ := FRC.Nat.mod_spec (m + 1) hℓ ((n + 1) * env 1)
      obtain ⟨eq', heq⟩ := FRC.Nat.mod_spec (m + 1) hℓ (env 0 + env 1)
      have hx1 : (n + 1) * env 1 < (m + 1) * (n + 1) := by
        rw [Nat.mul_comm (n + 1) (env 1)]
        exact FRC.Nat.mul_lt_mul_of_lt_of_pos hf1 (Nat.zero_lt_succ n)
      have hc : cq < m + 1 := Nat.lt_of_lt_of_le (quot_lt hcq hx1) hnm
      have hx2 : env 0 + env 1 < (m + 1) * (1 + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        exact Nat.add_lt_add hs0 hf1
      have he : eq' < 1 + 1 := quot_lt heq hx2
      have hW := (step_iff m r n env).mp h cq hc eq' he (((n + 1) * env 1) % (m + 1))
        (Nat.mod_lt _ hℓ) ((env 0 + env 1) % (m + 1)) (Nat.mod_lt _ hℓ)
        ((cond_iff m n env cq eq' _ _).mpr ⟨by rw [Nat.mul_comm cq (m + 1)]; exact hcq,
          by rw [Nat.mul_comm eq' (m + 1)]; exact heq⟩)
      exact (walkF_sem m r (n + 1) _ hnr' hs2 hs1).mp hW
    · intro hne
      apply (step_iff m r n env).mpr
      intro c _ e _ f' hf s' hs hcond
      have hc' := (cond_iff m n env c e f' s').mp hcond
      have ef : ((n + 1) * env 1) % (m + 1) = f' :=
        FRC.Nat.mod_unique hf (by rw [Nat.mul_comm (m + 1) c]; exact hc'.1)
      have es : (env 0 + env 1) % (m + 1) = s' :=
        FRC.Nat.mod_unique hs (by rw [Nat.mul_comm (m + 1) e]; exact hc'.2)
      exact (walkF_sem m r (n + 1) _ hnr' (es.symm.trans hs2) (ef.symm.trans hs1)).mpr hne

/-- Over `ℕ` the sentence holds exactly when `ℓ = m + 1` does not divide `K ℓ`. -/
theorem sentenceAt_sem (m : Nat) (hm : 1 ≤ m) (env : Nat → Nat) :
    evalF env (sentenceAt m) = true ↔ K (m + 1) % (m + 1) ≠ 0 := by
  have hℓ : 0 < m + 1 := Nat.zero_lt_succ m
  have hK : (stepK (m + 1) (0 + (m + 1))).2 = K (m + 1) % (m + 1) := by
    rw [Nat.zero_add]; exact congrArg Prod.snd (stepK_eq (m + 1) hℓ (m + 1))
  have h1 : (1 : Nat) = (stepK (m + 1) 0).1 := (FRC.Nat.mod_eq_of_lt (Nat.succ_lt_succ hm)).symm
  have hsem := fun (env' : Nat → Nat) (e0 : env' 0 = 0) (e1 : env' 1 = 1) =>
    walkF_sem m (m + 1) 0 env' (by rw [Nat.zero_add]; exact Nat.le_refl _) e0 (e1.trans h1)
  rw [← hK]
  constructor
  · intro h
    have hw := (neg_conj_neg_iff _ _ _).mp
      ((ball_iff _ _ _).mp ((ball_iff _ _ _).mp h 1 (Nat.lt_succ_self 1)) 0 (Nat.lt_succ_self 0))
      (band_true.mpr ⟨decide_eq_true rfl, decide_eq_true rfl⟩)
    exact (hsem _ rfl rfl).mp hw
  · intro hne
    apply (ball_iff _ _ _).mpr
    intro f _
    apply (ball_iff _ _ _).mpr
    intro s _
    apply (neg_conj_neg_iff _ _ _).mpr
    intro hinit
    have hi := band_true.mp hinit
    exact (hsem _ (of_decide_eq_true hi.2) (of_decide_eq_true hi.1)).mpr hne

/-! ### The bound -/

theorem walkF_bound (m : Nat) (hm : 1 ≤ m) : ∀ r n (env : Nat → Nat), n + r ≤ m + 1 →
    env 0 ≤ m → env 1 ≤ m → boundF env (walkF m r n) ≤ m * (m + 1) + m
  | 0, _, env, _, h0, _ => bF_eq (Nat.le_trans h0 (Nat.le_add_left m _)) (Nat.zero_le _)
  | r + 1, n, env, hnr, h0, h1 => by
    have hmM : m ≤ m * (m + 1) + m := Nat.le_add_left m _
    have hPM : m * (m + 1) ≤ m * (m + 1) + m := Nat.le_add_right _ m
    have hL : m + 1 ≤ m * (m + 1) + m := Nat.le_trans (succ_le_mul_succ hm) hPM
    have hnm : n + 1 ≤ m + 1 := Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right n r)) hnr
    have hnr' : n + 1 + r ≤ m + 1 := by rw [Nat.succ_add]; exact hnr
    have hnumL : ∀ env' : Nat → Nat, boundT env' (num (m + 1)) ≤ m * (m + 1) + m := fun env' =>
      Nat.le_trans (boundT_num_le env' (m + 1)) hL
    have hnumm : ∀ env' : Nat → Nat, boundT env' (num m) ≤ m * (m + 1) + m := fun env' =>
      Nat.le_trans (boundT_num_le env' m) hmM
    apply bF_ball (hnumm _)
    intro c hc
    rw [evalT_num] at hc
    have hc' : c ≤ m := Nat.le_of_lt_succ hc
    apply bF_ball (Nat.le_trans hm hmM)
    intro e he
    have he' : e ≤ 1 := Nat.le_of_lt_succ he
    apply bF_ball (hnumm _)
    intro f' hf
    rw [evalT_num] at hf
    have hf' : f' ≤ m := Nat.le_of_lt_succ hf
    apply bF_ball (hnumm _)
    intro s' hs
    rw [evalT_num] at hs
    have hs' : s' ≤ m := Nat.le_of_lt_succ hs
    have hcL : c * (m + 1) ≤ m * (m + 1) := mul_le_mul' hc' (Nat.le_refl _)
    have heL : e * (m + 1) ≤ m + 1 := by
      have x := Nat.mul_le_mul_left (m + 1) he'
      rw [Nat.mul_one, Nat.mul_comm (m + 1) e] at x
      exact x
    apply bF_conj
    · apply bF_conj
      · apply bF_eq
        · apply bT_mul (Nat.le_trans (boundT_num_le _ (n + 1)) (Nat.le_trans hnm hL)) (Nat.le_trans h1 hmM)
          rw [evalT_num]
          exact Nat.le_trans (mul_le_mul' hnm h1) (by rw [Nat.mul_comm (m + 1) m]; exact hPM)
        · apply bT_add _ (Nat.le_trans hf' hmM)
          · rw [show evalT (cons s' (cons f' (cons e (cons c env)))) (Term.mul (Term.var 3) (num (m + 1))) =
              c * evalT (cons s' (cons f' (cons e (cons c env)))) (num (m + 1)) from rfl, evalT_num]
            exact Nat.add_le_add hcL hf'
          · apply bT_mul (Nat.le_trans hc' hmM) (hnumL _)
            rw [evalT_num]
            exact Nat.le_trans hcL hPM
      · apply bF_eq
        · exact bT_add (Nat.le_trans h0 hmM) (Nat.le_trans h1 hmM)
            (Nat.add_le_add (Nat.le_trans h0 (le_mul_succ m)) h1)
        · apply bT_add _ (Nat.le_trans hs' hmM)
          · rw [show evalT (cons s' (cons f' (cons e (cons c env)))) (Term.mul (Term.var 2) (num (m + 1))) =
              e * evalT (cons s' (cons f' (cons e (cons c env)))) (num (m + 1)) from rfl, evalT_num]
            exact Nat.add_le_add (Nat.le_trans heL (succ_le_mul_succ hm)) hs'
          · apply bT_mul (Nat.le_trans he' (Nat.le_trans hm hmM)) (hnumL _)
            rw [evalT_num]
            exact Nat.le_trans heL hL
    · exact walkF_bound m hm r (n + 1) _ hnr' hs' hf'

/-- Every term of the sentence stays below `ℓ²`: at or below `m ℓ + m = ℓ² − 1`. -/
theorem sentenceAt_bound (m : Nat) (hm : 1 ≤ m) (env : Nat → Nat) :
    boundF env (sentenceAt m) ≤ m * (m + 1) + m := by
  have hmM : m ≤ m * (m + 1) + m := Nat.le_add_left m _
  have h1M : 1 ≤ m * (m + 1) + m := Nat.le_trans hm hmM
  apply bF_ball h1M
  intro f hf
  have hf' : f ≤ 1 := Nat.le_of_lt_succ hf
  apply bF_ball (Nat.zero_le _)
  intro s hs
  have hs' : s ≤ 0 := Nat.le_of_lt_succ hs
  apply bF_conj
  · exact bF_conj (bF_eq (Nat.le_trans hf' h1M) h1M) (bF_eq (Nat.le_trans hs' (Nat.zero_le _)) (Nat.zero_le _))
  · exact walkF_bound m hm (m + 1) 0 _ (by rw [Nat.zero_add]; exact Nat.le_refl _)
      (Nat.le_trans hs' (Nat.zero_le _)) (Nat.le_trans hf' hm)

/-- 24:G5: in every frame `W_N` with `ℓ² ≤ N` the sentence has its value over `ℕ`: it holds exactly when
`ℓ = m + 1` does not divide `K ℓ`. -/
theorem sentence_frame (m : Nat) (hm : 1 ≤ m) (N : Nat) (hN : (m + 1) * (m + 1) ≤ N) (env : Nat → Nat) :
    evalF? N env (sentenceAt m) = true ↔ K (m + 1) % (m + 1) ≠ 0 := by
  have hlt : boundF env (sentenceAt m) < N :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (sentenceAt_bound m hm env)) (by rw [Nat.succ_mul] at hN; exact hN)
  rw [stable N (sentenceAt m) env hlt]
  exact sentenceAt_sem m hm env

/-! ### The sentence of a window -/

/-- Kurepa's statement on the window of cardinalities `3, …, k + 3`: the conjunction of their sentences. -/
def windowSentence : Nat → Form
  | 0 => sentenceAt 2
  | k + 1 => Form.conj (sentenceAt (k + 3)) (windowSentence k)

/-- 24:G5, the general form: in every frame `W_N` with `(k + 3)² ≤ N` the sentence of the window holds exactly
when no cardinality `ℓ` of `3, …, k + 3` divides `K ℓ`. -/
theorem window_frame (N : Nat) (env : Nat → Nat) : ∀ k, (k + 3) * (k + 3) ≤ N →
    (evalF? N env (windowSentence k) = true ↔ ∀ m, 2 ≤ m → m ≤ k + 2 → K (m + 1) % (m + 1) ≠ 0)
  | 0, hN => (sentence_frame 2 (Nat.le_succ 1) N hN env).trans
      ⟨fun h m h2 hk => by rw [Nat.le_antisymm hk h2]; exact h, fun h => h 2 (Nat.le_refl 2) (Nat.le_refl 2)⟩
  | k + 1, hN => by
    have hN' : (k + 3) * (k + 3) ≤ N :=
      Nat.le_trans (mul_le_mul' (Nat.le_succ (k + 3)) (Nat.le_succ (k + 3))) hN
    have ih := window_frame N env k hN'
    have hk := sentence_frame (k + 3) (Nat.succ_le_succ (Nat.zero_le (k + 2))) N hN env
    show (evalF? N env (sentenceAt (k + 3)) && evalF? N env (windowSentence k)) = true ↔ _
    exact ⟨fun h m h2 hm =>
        match Nat.lt_or_eq_of_le hm with
        | .inl hlt => ih.mp (band_true.mp h).2 m h2 (Nat.le_of_lt_succ hlt)
        | .inr e => by rw [e]; exact hk.mp (band_true.mp h).1,
      fun h => band_true.mpr ⟨hk.mpr (h (k + 3) (Nat.le_add_left 2 (k + 1)) (Nat.le_refl _)),
        ih.mpr (fun m h2 hm => h m h2 (Nat.le_succ_of_le hm))⟩⟩

/-- 24:G5: The sentence of a window, true in a frame `W_N` with `(k + 3)² ≤ N`, gives Kurepa's statement at the largest
cardinality of the window. -/
theorem window_kurepa (N : Nat) (env : Nat → Nat) (k : Nat) (hN : (k + 3) * (k + 3) ≤ N)
    (h : evalF? N env (windowSentence k) = true) : KurepaAt (k + 3) :=
  fun q _ h3 hle hK =>
    match Nat.le.dest h3 with
    | ⟨j, hj⟩ =>
      have e : 2 + j + 1 = q := (Nat.add_right_comm 2 j 1).trans hj
      (window_frame N env k hN).mp h (2 + j) (Nat.le_add_right 2 j)
        (Nat.le_of_succ_le_succ (by show 2 + j + 1 ≤ k + 3; rw [e]; exact hle)) (by rw [e]; exact hK)

/-! ### The check of a window -/

theorem bor_true : ∀ {a b : Bool}, (a || b) = true → a = true ∨ b = true
  | true, _ => fun _ => Or.inl rfl
  | false, true => fun _ => Or.inr rfl
  | false, false => fun h => Bool.noConfusion h

theorem eq_false_of_not : ∀ {b : Bool}, ¬ (b = true) → b = false
  | true => fun h => absurd rfl h
  | false => fun _ => rfl

/-- The check of a window: for every `ℓ = m + 1` with `2 ≤ m < B` the walk does not end at `0`. -/
def winOK (B : Nat) : Bool :=
  allBelow (fun m => decide (m < 2) || !(decide ((stepK (m + 1) (m + 1)).2 = 0))) B

theorem check_ne (B : Nat) (hc : winOK B = true) : ∀ m, 2 ≤ m → m < B → K (m + 1) % (m + 1) ≠ 0 :=
  fun m hm hmB h0 =>
    match bor_true ((allBelow_iff _ B).mp hc m hmB) with
    | .inl h => absurd (Nat.lt_of_lt_of_le (of_decide_eq_true h) hm) (Nat.lt_irrefl m)
    | .inr h => bnot_true.mp h (decide_eq_true ((K_mod_of_step (Nat.zero_lt_succ m) rfl).symm.trans h0))

/-- A window whose check passes: its sentence holds in every frame `W_N` with `(k + 3)² ≤ N`. -/
theorem window_true (k N : Nat) (hN : (k + 3) * (k + 3) ≤ N) (hc : winOK (k + 3) = true) (env : Nat → Nat) :
    evalF? N env (windowSentence k) = true :=
  (window_frame N env k hN).mpr (fun m h2 hm => check_ne (k + 3) hc m h2 (Nat.lt_succ_of_le hm))

/-- 24:G5: The sentence is not vacuous: at the cardinality 2 it is false in every frame `W_N` with `4 ≤ N`,
because `K 2 = 2`. -/
theorem frame_two (N : Nat) (hN : 4 ≤ N) (env : Nat → Nat) : evalF? N env (sentenceAt 1) = false :=
  eq_false_of_not (fun h => (sentence_frame 1 (Nat.le_refl 1) N hN env).mp h rfl)

/-! ### A prime residue of a frame -/

/-- The inner formula of `FRC.Logic.prime 0`, under its two bounded quantifiers: variable `1` is `d`, variable `0`
is `e`, variable `2` is `x`, and the formula is `¬ (d · e = x ∧ d ≠ 1 ∧ d ≠ x)`. -/
def primeBody : Form :=
  Form.neg (Form.conj (Form.eq (Term.mul (Term.var 1) (Term.var 0)) (Term.var 2))
    (Form.conj (Form.neg (Form.eq (Term.var 1) Term.one)) (Form.neg (Form.eq (Term.var 1) (Term.var 2)))))

theorem prime_unfold : FRC.Logic.prime 0 =
    Form.conj (Form.lt Term.one (Term.var 0)) (Form.ball (Term.var 0) (Form.ball (Term.var 1) primeBody)) := rfl

theorem primeBody_iff (env : Nat → Nat) (d e : Nat) :
    evalF (cons e (cons d env)) primeBody = true ↔ ¬ (d * e = env 0 ∧ d ≠ 1 ∧ d ≠ env 0) := by
  show (!(decide (d * e = env 0) && ((!decide (d = 1)) && (!decide (d = env 0))))) = true ↔ _
  constructor
  · intro h hc
    exact (bnot_true.mp h) (band_true.mpr ⟨decide_eq_true hc.1,
      band_true.mpr ⟨bnot_true.mpr (fun hq => hc.2.1 (of_decide_eq_true hq)),
        bnot_true.mpr (fun hr => hc.2.2 (of_decide_eq_true hr))⟩⟩)
  · intro h
    exact bnot_true.mpr (fun hb => h ⟨of_decide_eq_true (band_true.mp hb).1,
      fun hq => (bnot_true.mp (band_true.mp (band_true.mp hb).2).1) (decide_eq_true hq),
      fun hr => (bnot_true.mp (band_true.mp (band_true.mp hb).2).2) (decide_eq_true hr)⟩)

/-- The sentence "variable `0` is prime" of the bounded language, over `ℕ`: it holds exactly when the value of the
variable is prime. -/
theorem prime_sem (env : Nat → Nat) : evalF env (FRC.Logic.prime 0) = true ↔ FRC.Nat.isPrime (env 0) := by
  rw [prime_unfold]
  show (decide (1 < env 0) && evalF env (Form.ball (Term.var 0) (Form.ball (Term.var 1) primeBody))) = true ↔ _
  constructor
  · intro h
    have h1 : 1 < env 0 := of_decide_eq_true (band_true.mp h).1
    have hb := (ball_iff env (Term.var 0) (Form.ball (Term.var 1) primeBody)).mp (band_true.mp h).2
    refine ⟨h1, fun d hd h2 hmod => ?_⟩
    have hdpos : 0 < d := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) h2
    match FRC.Nat.mod_spec d hdpos (env 0) with
    | ⟨q, hq⟩ =>
      rw [hmod, Nat.add_zero] at hq
      have hqle : q ≤ env 0 := by
        have : q ≤ d * q := Nat.le_mul_of_pos_left q hdpos
        rw [← hq] at this; exact this
      have hin := (ball_iff (cons d env) (Term.var 1) primeBody).mp
        (hb d (Nat.lt_succ_of_lt hd)) q (Nat.lt_succ_of_le hqle)
      exact (primeBody_iff env d q).mp hin ⟨hq.symm, fun h => absurd h2 (by rw [h]; exact Nat.lt_irrefl 1),
        Nat.ne_of_lt hd⟩
  · intro h
    refine band_true.mpr ⟨decide_eq_true h.1, (ball_iff env (Term.var 0) (Form.ball (Term.var 1) primeBody)).mpr
      (fun d hd => (ball_iff (cons d env) (Term.var 1) primeBody).mpr (fun e _ => (primeBody_iff env d e).mpr ?_))⟩
    intro hc
    have hdx : d < env 0 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hd) hc.2.2
    have hd0 : d ≠ 0 := fun h0 => by
      have hx : env 0 = 0 := by rw [← hc.1, h0, Nat.zero_mul]
      exact absurd h.1 (by rw [hx]; exact Nat.not_succ_le_zero 1)
    have hd2 : 2 ≤ d := by
      match d, hd0, hc.2.1 with
      | 0, h0, _ => exact absurd rfl h0
      | 1, _, h1 => exact absurd rfl h1
      | k + 2, _, _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))
    have hdpos : 0 < d := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd2
    have hmod : env 0 % d = 0 := by
      rw [← hc.1]
      have := FRC.Nat.add_mul_mod_self_left 0 e d hdpos
      rw [Nat.add_zero] at this
      rw [this]; exact FRC.Nat.mod_eq_of_lt hdpos
    exact h.2 d hdx hd2 hmod

/-- Every value that the evaluation of "variable `0` is prime" touches is at most the square of the variable. -/
theorem prime_bound (env : Nat → Nat) (h1 : 1 ≤ env 0) : boundF env (FRC.Logic.prime 0) ≤ env 0 * env 0 := by
  rw [prime_unfold]
  have hx : env 0 ≤ env 0 * env 0 := Nat.le_mul_of_pos_left (env 0) h1
  have h11 : 1 ≤ env 0 * env 0 := Nat.le_trans h1 hx
  refine bF_conj (mx_le h11 hx) (bF_ball hx (fun d hd => bF_ball hx (fun e he => ?_)))
  have hd' : d ≤ env 0 := Nat.le_of_lt_succ hd
  have he' : e ≤ env 0 := Nat.le_of_lt_succ he
  have hdd : d ≤ env 0 * env 0 := Nat.le_trans hd' hx
  have hee : e ≤ env 0 * env 0 := Nat.le_trans he' hx
  exact bF_conj (bF_eq (bT_mul hdd hee (mul_le_mul' hd' he')) hx) (bF_conj (bF_eq hdd h11) (bF_eq hdd hx))

/-- 24:G7: a prime residue is a prime cardinality: in every frame of more than `n²` states the sentence
"`n` is prime" of the bounded language has one value, and it holds exactly when the count `n` is prime. The largest
term of the sentence is `n²`, so the frame of a Subject of `p` states decides it for `n² < p`. -/
theorem prime_frame (N : Nat) (env : Nat → Nat) (h1 : 1 ≤ env 0) (hN : env 0 * env 0 < N) :
    evalF? N env (FRC.Logic.prime 0) = true ↔ FRC.Nat.isPrime (env 0) := by
  rw [stable N (FRC.Logic.prime 0) env (Nat.lt_of_le_of_lt (prime_bound env h1) hN)]
  exact prime_sem env

/-- 24:G8: Kurepa's hypothesis at the prime residues: let Kurepa's statement hold at `N`, and let `m + 1 ≤ N` be a
prime count of at least three states. Then its sentence holds in every frame of at least `(m + 1)²` states. A prime
residue of a Subject of `p` states has `(m + 1)² < p`, so the frame of the Subject holds the sentence. -/
theorem residue_kurepa {N : Nat} (h : KurepaAt N) (m : Nat) (hm : 2 ≤ m) (hp : FRC.Nat.isPrime (m + 1))
    (hle : m + 1 ≤ N) (P : Nat) (hP : (m + 1) * (m + 1) ≤ P) (env : Nat → Nat) :
    evalF? P env (sentenceAt m) = true :=
  (sentence_frame m (Nat.le_trans (Nat.le_succ 1) hm) P hP env).mpr (h (m + 1) hp (Nat.succ_le_succ hm) hle)

/-! ### The sentence of a cardinality above the frame -/

theorem frame_add_eq (N : Nat) (env : Nat → Nat) (s t : Term) :
    evalT? N env (Term.add s t) = (match evalT? N env s, evalT? N env t with
      | some a, some b => if a + b < N then some (a + b) else none
      | some _, none => none
      | none, some _ => none
      | none, none => none) := rfl

/-- A numeral that the frame does not reach has no value in the frame. -/
theorem num_none (N : Nat) (env : Nat → Nat) : ∀ k, N ≤ k → evalT? N env (num k) = none
  | 0, h => by
    show (if 0 < N then some 0 else none) = none
    exact ite_eq_right (Nat.not_lt.mpr h)
  | k + 1, h =>
    match Nat.lt_or_ge k N with
    | .inr hk =>
      have hA : evalT? N env (num k) = none := num_none N env k hk
      match hB : evalT? N env Term.one with
      | some b => by
        show evalT? N env (Term.add (num k) Term.one) = none
        rw [frame_add_eq, hA, hB]
      | none => by
        show evalT? N env (Term.add (num k) Term.one) = none
        rw [frame_add_eq, hA, hB]
    | .inl hk =>
      have hA : evalT? N env (num k) = some k := by
        have e := evalT_frame N env (num k) (Nat.lt_of_le_of_lt (boundT_num_le env k) hk)
        rw [evalT_num] at e
        exact e
      match Nat.lt_or_ge 1 N with
      | .inl h1 =>
        have hB : evalT? N env Term.one = some 1 := ite_eq_left h1
        by
          show evalT? N env (Term.add (num k) Term.one) = none
          rw [frame_add_eq, hA, hB]
          exact ite_eq_right (Nat.not_lt.mpr h)
      | .inr h1 =>
        have hB : evalT? N env Term.one = none := ite_eq_right (Nat.not_lt.mpr h1)
        by
          show evalT? N env (Term.add (num k) Term.one) = none
          rw [frame_add_eq, hA, hB]

/-- A bounded quantifier whose bound has no value in the frame is false in the frame. -/
theorem ball_none (N : Nat) (env : Nat → Nat) (t : Term) (φ : Form) (h : evalT? N env t = none) :
    evalF? N env (Form.ball t φ) = false := by
  show (match evalT? N env t with
    | some b => allBelow (fun x => evalF? N (cons x env) φ) (b + 1)
    | none => false) = false
  rw [h]

/-- The walk of the sentence, of at least one step, is false in a frame that does not reach `m`. -/
theorem walk_beyond (m N : Nat) (hN : N ≤ m) (r n : Nat) (env : Nat → Nat) :
    evalF? N env (walkF m (r + 1) n) = false :=
  ball_none N env (num m) _ (num_none N env m hN)

/-- 24:G5, beyond the frame: in a frame `W_N` with `N ≤ m` the sentence of the cardinality `ℓ = m + 1` is false,
whatever the residue of `K ℓ` modulo `ℓ` is. A frame holds the sentence of no cardinality above itself. -/
theorem sentence_beyond_frame (m N : Nat) (hN : N ≤ m) (env : Nat → Nat) :
    evalF? N env (sentenceAt m) = false :=
  match Nat.lt_or_ge 1 N with
  | .inr h1 => ball_none N env Term.one _ (ite_eq_right (Nat.not_lt.mpr h1))
  | .inl h1 => by
    have h0 : 0 < N := Nat.lt_trans (Nat.zero_lt_succ 0) h1
    have hW : evalF? N (cons 0 (cons 1 env)) (walkF m (m + 1) 0) = false := walk_beyond m N hN m 0 _
    have hone : evalT? N env Term.one = some 1 := ite_eq_left h1
    have hzero : evalT? N (cons 1 env) Term.zero = some 0 := ite_eq_left h0
    have inner : evalF? N (cons 0 (cons 1 env))
        (Form.neg (Form.conj (Form.conj (Form.eq (Term.var 1) Term.one) (Form.eq (Term.var 0) Term.zero))
          (Form.neg (walkF m (m + 1) 0)))) = false := by
      have e1 : evalF? N (cons 0 (cons 1 env)) (Form.eq (Term.var 1) Term.one) = true := by
        show (match evalT? N (cons 0 (cons 1 env)) (Term.var 1), evalT? N (cons 0 (cons 1 env)) Term.one with
          | some a, some b => decide (a = b)
          | some _, none => false
          | none, some _ => false
          | none, none => false) = true
        have a1 : evalT? N (cons 0 (cons 1 env)) (Term.var 1) = some 1 := ite_eq_left h1
        have a2 : evalT? N (cons 0 (cons 1 env)) Term.one = some 1 := ite_eq_left h1
        rw [a1, a2]
        rfl
      have e2 : evalF? N (cons 0 (cons 1 env)) (Form.eq (Term.var 0) Term.zero) = true := by
        show (match evalT? N (cons 0 (cons 1 env)) (Term.var 0), evalT? N (cons 0 (cons 1 env)) Term.zero with
          | some a, some b => decide (a = b)
          | some _, none => false
          | none, some _ => false
          | none, none => false) = true
        have a1 : evalT? N (cons 0 (cons 1 env)) (Term.var 0) = some 0 := ite_eq_left h0
        have a2 : evalT? N (cons 0 (cons 1 env)) Term.zero = some 0 := ite_eq_left h0
        rw [a1, a2]
        rfl
      show (!((evalF? N (cons 0 (cons 1 env)) (Form.eq (Term.var 1) Term.one) &&
          evalF? N (cons 0 (cons 1 env)) (Form.eq (Term.var 0) Term.zero)) &&
          !(evalF? N (cons 0 (cons 1 env)) (walkF m (m + 1) 0)))) = false
      rw [e1, e2, hW]
      rfl
    have mid : evalF? N (cons 1 env) (Form.ball Term.zero
        (Form.neg (Form.conj (Form.conj (Form.eq (Term.var 1) Term.one) (Form.eq (Term.var 0) Term.zero))
          (Form.neg (walkF m (m + 1) 0))))) = false := by
      show (match evalT? N (cons 1 env) Term.zero with
        | some b => allBelow (fun x => evalF? N (cons x (cons 1 env))
            (Form.neg (Form.conj (Form.conj (Form.eq (Term.var 1) Term.one) (Form.eq (Term.var 0) Term.zero))
              (Form.neg (walkF m (m + 1) 0))))) (b + 1)
        | none => false) = false
      rw [hzero]
      show (evalF? N (cons 0 (cons 1 env))
            (Form.neg (Form.conj (Form.conj (Form.eq (Term.var 1) Term.one) (Form.eq (Term.var 0) Term.zero))
              (Form.neg (walkF m (m + 1) 0)))) && true) = false
      rw [inner]
      rfl
    show (match evalT? N env Term.one with
      | some b => allBelow (fun x => evalF? N (cons x env) (Form.ball Term.zero
          (Form.neg (Form.conj (Form.conj (Form.eq (Term.var 1) Term.one) (Form.eq (Term.var 0) Term.zero))
            (Form.neg (walkF m (m + 1) 0)))))) (b + 1)
      | none => false) = false
    rw [hone]
    show (evalF? N (cons 1 env) (Form.ball Term.zero
          (Form.neg (Form.conj (Form.conj (Form.eq (Term.var 1) Term.one) (Form.eq (Term.var 0) Term.zero))
            (Form.neg (walkF m (m + 1) 0))))) &&
        allBelow (fun x => evalF? N (cons x env) (Form.ball Term.zero
          (Form.neg (Form.conj (Form.conj (Form.eq (Term.var 1) Term.one) (Form.eq (Term.var 0) Term.zero))
            (Form.neg (walkF m (m + 1) 0)))))) 1) = false
    rw [mid]
    rfl

end Kurepa

end FRC
