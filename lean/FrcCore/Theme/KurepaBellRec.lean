import FrcCore.Theme.KurepaBell
import FrcCore.Theme.KurepaPermFix

/-!
# FrcCore.Theme.KurepaBellRec — the Bell triangle and the recurrence of the Bell numbers (24-kurepa)

The numbers `bell n` of `FrcCore.KurepaBell` are the first entries of the rows of the Bell triangle. This module
proves that they are the Bell numbers of the usual recurrence: `B 0 = 1` and `B (n + 1) = Σ_{j ≤ n} C(n, j) B j`,
with `C(n, j)` the entries of Pascal's triangle (`bell_zero`, `bell_rec`). The recurrence determines the sequence.
No axioms.
-/

namespace FRC

namespace Kurepa

/-- Pascal's triangle. -/
def choose : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero : ∀ n, choose n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem choose_lt : ∀ n k, n < k → choose n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    have h' : n < k := Nat.lt_of_succ_lt_succ h
    show choose n k + choose n (k + 1) = 0
    rw [choose_lt n k h', choose_lt n (k + 1) (Nat.lt_succ_of_lt h')]

theorem sumN_succ' (φ : Nat → Nat) : ∀ k, sumN φ (k + 1) = φ 0 + sumN (fun j => φ (j + 1)) k
  | 0 => Nat.zero_add (φ 0)
  | k + 1 => by
    show sumN φ (k + 1) + φ (k + 1) = φ 0 + (sumN (fun j => φ (j + 1)) k + φ (k + 1))
    rw [sumN_succ' φ k, Nat.add_assoc]

theorem sumN_add (φ ψ : Nat → Nat) : ∀ k, sumN (fun j => φ j + ψ j) k = sumN φ k + sumN ψ k
  | 0 => rfl
  | k + 1 => by
    show sumN (fun j => φ j + ψ j) k + (φ k + ψ k) = sumN φ k + φ k + (sumN ψ k + ψ k)
    rw [sumN_add φ ψ k, FRC.Nat.add_add_add_comm]

/-- Pascal's rule, summed against a sequence. -/
theorem pascal_sum (b : Nat → Nat) (k : Nat) :
    sumN (fun j => choose (k + 1) j * b j) (k + 2) =
      sumN (fun j => choose k j * b (j + 1)) (k + 1) + sumN (fun j => choose k j * b j) (k + 1) := by
  have e1 : sumN (fun j => choose (k + 1) j * b j) (k + 2) =
      choose (k + 1) 0 * b 0 + sumN (fun j => (choose k j + choose k (j + 1)) * b (j + 1)) (k + 1) :=
    sumN_succ' (fun j => choose (k + 1) j * b j) (k + 1)
  have hsplit : ∀ j, j < k + 1 → (choose k j + choose k (j + 1)) * b (j + 1) =
      choose k j * b (j + 1) + choose k (j + 1) * b (j + 1) := fun j _ => FRC.Nat.add_mul _ _ _
  have e2 : sumN (fun j => choose k (j + 1) * b (j + 1)) (k + 1) =
      sumN (fun j => choose k (j + 1) * b (j + 1)) k := by
    show sumN (fun j => choose k (j + 1) * b (j + 1)) k + choose k (k + 1) * b (k + 1) =
      sumN (fun j => choose k (j + 1) * b (j + 1)) k
    rw [choose_lt k (k + 1) (Nat.lt_succ_self k), Nat.zero_mul]
    rfl
  have e3 : sumN (fun j => choose k j * b j) (k + 1) =
      choose k 0 * b 0 + sumN (fun j => choose k (j + 1) * b (j + 1)) k :=
    sumN_succ' (fun j => choose k j * b j) k
  rw [e1, sumN_congr (k + 1) hsplit,
    sumN_add (fun j => choose k j * b (j + 1)) (fun j => choose k (j + 1) * b (j + 1)) (k + 1), e2, e3,
    choose_zero (k + 1), choose_zero k, Nat.one_mul]
  exact Nat.add_left_comm _ _ _

/-- The entries of the Bell triangle: `T (m + k, k) = Σ_{j ≤ k} C(k, j) B (m + j)`. -/
theorem bellRow_binom : ∀ k m, bellRow (m + k) k = sumN (fun j => choose k j * bell (m + j)) (k + 1)
  | 0, m => by
    show bell m = 0 + 1 * bell m
    rw [Nat.zero_add, Nat.one_mul]
  | k + 1, m => by
    have ih1 := bellRow_binom k (m + 1)
    have ih2 := bellRow_binom k m
    have e1 : bellRow (m + k + 1) k = sumN (fun j => choose k j * bell (m + (j + 1))) (k + 1) := by
      have hc : ∀ j, j < k + 1 → choose k j * bell (m + 1 + j) = choose k j * bell (m + (j + 1)) := fun j _ =>
        congrArg (fun t => choose k j * bell t) (Nat.add_right_comm m 1 j)
      have e0 : bellRow (m + 1 + k) k = bellRow (m + k + 1) k :=
        congrArg (fun t => bellRow t k) (Nat.add_right_comm m 1 k)
      exact e0.symm.trans (ih1.trans (sumN_congr (k + 1) hc))
    show bellRow (m + k + 1) k + bellRow (m + k) k = sumN (fun j => choose (k + 1) j * bell (m + j)) (k + 2)
    rw [e1, ih2]
    exact (pascal_sum (fun j => bell (m + j)) k).symm

theorem bell_zero : bell 0 = 1 := rfl

/-- 24:E2: The recurrence of the Bell numbers: `B (n + 1) = Σ_{j ≤ n} C(n, j) B j`. -/
theorem bell_rec (n : Nat) : bell (n + 1) = sumN (fun j => choose n j * bell j) (n + 1) := by
  have h := bellRow_binom n 0
  rw [Nat.zero_add] at h
  have hc : ∀ j, j < n + 1 → choose n j * bell (0 + j) = choose n j * bell j := fun j _ => by
    rw [Nat.zero_add]
  exact h.trans (sumN_congr (n + 1) hc)

end Kurepa

end FRC
