import FrcCore.Theme.KurepaPermCycle
import FrcCore.Theme.KurepaMirror

/-!
# FrcCore.Theme.KurepaPermRows — the counts of rows D1, D3, D5 and D7 (24-kurepa)

The permutations on `q + 1` states whose only fixed state is the last one number `der q` (24:D1). The permutations on `n ≥ 2`
states with no fixed state that are not a single cycle number `T n = der n - (n - 1)!`. On an odd prime shell
`p = q + 2`, `K p = 1 + T (p - 1)` (24:D3), and `p` divides `T p` (24:D5). On the shell of `N²` states,
`N K N = ((N - 1)! + 1) + T N` (24:D5). The permutations on `n` states number `n` times the single cycles (24:D7).
No axioms.
-/

namespace FRC

namespace Kurepa

/-- The indicator of a permutation on `q + 1` states whose only fixed state is the last one. -/
def onlyLast (q : Nat) (τ : List Nat) : Nat := ind (nth τ q) q * ind (fixes τ) 1

theorem only_last_ins {q : Nat} {σ : List Nat} (h : IsLaw q σ) :
    sumN (fun j => onlyLast q (insAt σ q j)) (q + 1) = ind (fixes σ) 0 := by
  have hz : sumN (fun j => onlyLast q (insAt σ q j)) q = 0 := sumN_zero q (fun j hj => by
    show ind (nth (insAt σ q j) q) q * ind (fixes (insAt σ q j)) 1 = 0
    rw [nth_ins_top h.1 (Nat.ne_of_lt hj), ind_ne (Nat.ne_of_lt (h.2.1 j hj)), Nat.zero_mul])
  show sumN (fun j => onlyLast q (insAt σ q j)) q + onlyLast q (insAt σ q q) = ind (fixes σ) 0
  rw [hz, Nat.zero_add]
  show ind (nth (insAt σ q q) q) q * ind (fixes (insAt σ q q)) 1 = ind (fixes σ) 0
  rw [nth_ins_self h.1 (Nat.le_refl q), ind_self, Nat.one_mul, fixes_ins_last h]
  exact ind_succ (fixes σ) 0

/-- 24:D1, the count: the permutations on `q + 1` states whose only fixed state is the last one number `der q`. -/
theorem count_only_last (q : Nat) : sumL (onlyLast q) (laws (q + 1)) = der q :=
  (sumL_lawsStep (onlyLast q) q (laws q)).trans
    ((sumL_congr (laws q) (fun σ m => only_last_ins (laws_sound q σ m))).trans (count_der q))

/-- The number of permutations on `n` states with no fixed state that are not a single cycle. -/
def T (n : Nat) : Nat := sumL (fun σ => ind (fixes σ) 0 * ind (sI σ) 0) (laws n)

theorem single_alg : ind 0 0 * ind 1 0 + 1 = ind 0 0 := by decide

theorem nonsingle_alg (x : Nat) : x * ind 0 0 + 0 = x := by
  rw [ind_self, Nat.mul_one, Nat.add_zero]

theorem der_split {n : Nat} {σ : List Nat} (h : IsLaw n σ) (hn : 2 ≤ n) :
    ind (fixes σ) 0 * ind (sI σ) 0 + sI σ = ind (fixes σ) 0 :=
  match decSingle n σ with
  | isTrue hs => by
    rw [sI_pos h.1 hs, single_no_fix h hn hs]
    exact single_alg
  | isFalse hs => by
    rw [sI_neg h.1 hs]
    exact nonsingle_alg _

/-- The permutations with no fixed state are the single cycles and the permutations of `T`, for `n ≥ 2`. -/
theorem T_add {n : Nat} (hn : 2 ≤ n) : T n + S n = der n :=
  ((sumL_add (fun σ => ind (fixes σ) 0 * ind (sI σ) 0) sI (laws n)).symm.trans
    (sumL_congr (laws n) (fun σ m => der_split (laws_sound n σ m) hn))).trans (count_der n)

/-- 24:D7: the permutations on `n + 1` states number `n + 1` times the single cycles. -/
theorem laws_per_single (n : Nat) : fact (n + 1) = (n + 1) * S (n + 1) :=
  congrArg (fun x => (n + 1) * x) (count_single n).symm

section shell

variable {p : Nat} [Pos p]

/-- 24:D1: on an odd cardinality `p = q + 1`, `K p` is congruent to the number of permutations on `p` states whose only
fixed state is the last one. -/
theorem left_factorial_counts_laws {q : Nat} (hq : q + 1 = p) (hodd : p % 2 = 1) :
    K p % p = sumL (onlyLast q) (laws (q + 1)) % p := by
  rw [count_only_last]
  exact left_factorial_count hq hodd

/-- 24:D3: on an odd prime shell `p = q + 2`, `K p = 1 + T (p - 1)`. -/
theorem left_factorial_shorter_cycles {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) :
    (Shell.ofNat (K p) : Shell p) = 1 + Shell.ofNat (T (q + 1)) := by
  have hq0 : 0 < q := by
    cases q with
    | zero =>
      have h : (0 + 2) % 2 = 1 := by rw [hq]; exact hodd
      exact absurd h (by decide)
    | succ q' => exact Nat.zero_lt_succ q'
  have hT : T (q + 1) + fact q = der (q + 1) :=
    (congrArg (fun x => T (q + 1) + x) (count_single q)).symm.trans (T_add (Nat.succ_le_succ hq0))
  have h1 : (Shell.ofNat (K p) : Shell p) = DS (q + 1) := left_factorial_is_derangement hq hodd
  rw [h1, ← der_eq (q + 1), ← hT, ← ofNat_add', ← factS_eq, factorial_sub_two hq hp hodd]
  exact Shell.add_comm _ _

/-- 24:D5: on an odd prime shell `p = q + 2`, `p` divides the number `T p` of permutations on `p` states with no fixed
state and a cycle shorter than `p`. -/
theorem shorter_cycles_divisible {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) :
    (Shell.ofNat (T (q + 2)) : Shell p) = 0 := by
  have hT : T (q + 2) + fact (q + 1) = der (q + 2) :=
    (congrArg (fun x => T (q + 2) + x) (count_single (q + 1))).symm.trans
      (T_add (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le q))))
  have e1 : (Shell.ofNat (der (q + 2)) : Shell p) = -1 :=
    (der_eq (q + 2)).trans (derangement_self (q := q + 1) hq hodd)
  have e2 : (Shell.ofNat (fact (q + 1)) : Shell p) = -1 := (factS_eq (q + 1)).symm.trans (wilson hq hp hodd)
  have e3 : (Shell.ofNat (T (q + 2)) : Shell p) + Shell.ofNat (fact (q + 1)) = Shell.ofNat (der (q + 2)) := by
    rw [ofNat_add', hT]
  rw [e2, e1] at e3
  exact Shell.add_right_cancel (e3.trans (Shell.zero_add (-1)).symm)

end shell

/-- 24:D5, the sum: on the shell of `N²` states, `N K N = ((N - 1)! + 1) + T N` for an odd `N ≥ 2`. With
`wilson_quotients` and `shorter_cycles_divisible`, each term on the right is `N` times a residue on a prime `N`:
the Wilson quotient `W` and the count `M`. -/
theorem wilson_quotient_count {N q : Nat} [Pos (N * N)] (hq : q + 1 = N) (hodd : N % 2 = 1) (hN : 2 ≤ N) :
    (Shell.ofNat N * Shell.ofNat (K N) : Shell (N * N)) = (factS q + 1) + Shell.ofNat (T N) := by
  have hS : S N = fact q := by rw [← hq]; exact count_single q
  have hT : T N + fact q = der N := by rw [← hS]; exact T_add hN
  have e : (DS N : Shell (N * N)) + -factS q = Shell.ofNat (T N) := by
    rw [← der_eq N, ← hT, ← ofNat_add', ← factS_eq, Shell.add_assoc, Shell.add_neg, Shell.add_zero]
  rw [wilson_quotient_sum hq hodd, e]

end Kurepa

end FRC
