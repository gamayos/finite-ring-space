import FrcCore.Theme.KurepaPermFix

/-!
# FrcCore.Theme.KurepaPermDer — the permutations with no fixed state number `der n` (24-kurepa)

`L r k` is the number of ways to choose `k` states among `r + k`. The table of the fixed states has the closed
form `A (m + f) f = L m f * der m`: choose the fixed states, and let the other `m` states have none. At `f = 0`
the permutations on `n` states with no fixed state number `der n` (`count_der`). No axioms.
-/

namespace FRC

namespace Kurepa

/-- `L r k = C(r + k, k)`, by the sums of the previous row. -/
def L : Nat → Nat → Nat
  | 0 => fun _ => 1
  | r + 1 => fun k => sumN (L r) (k + 1)

theorem L_col : ∀ r, L r 0 = 1
  | 0 => rfl
  | r + 1 => (Nat.zero_add (L r 0)).trans (L_col r)

theorem L_one : ∀ k, L 1 k = k + 1
  | 0 => rfl
  | k + 1 => congrArg (fun m => m + 1) (L_one k)

theorem R1_step {r : Nat} (h1 : ∀ k, (k + 1) * L r (k + 1) = (r + k + 1) * L r k)
    (h2 : ∀ k, (r + 1) * L (r + 1) k = (r + k + 1) * L r k) (k : Nat) :
    (k + 1) * L (r + 1) (k + 1) = (r + 1 + k + 1) * L (r + 1) k := by
  show (k + 1) * (L (r + 1) k + L r (k + 1)) = (r + 1 + k + 1) * L (r + 1) k
  rw [Nat.mul_add, h1 k, ← h2 k, ← FRC.Nat.add_mul]
  exact congrArg (fun m => m * L (r + 1) k) (Nat.add_comm (k + 1) (r + 1))

theorem R2_step {r : Nat} (h1 : ∀ k, (k + 1) * L (r + 1) (k + 1) = (r + 1 + k + 1) * L (r + 1) k) :
    ∀ k, (r + 1 + 1) * L (r + 1 + 1) k = (r + 1 + k + 1) * L (r + 1) k
  | 0 => (congrArg (fun x => (r + 1 + 1) * x) (L_col (r + 1 + 1))).trans
      (congrArg (fun x => (r + 1 + 0 + 1) * x) (L_col (r + 1))).symm
  | k + 1 => by
    show (r + 1 + 1) * (L (r + 1 + 1) k + L (r + 1) (k + 1)) = (r + 1 + (k + 1) + 1) * L (r + 1) (k + 1)
    rw [Nat.mul_add, R2_step h1 k, ← h1 k, ← FRC.Nat.add_mul]
    exact congrArg (fun m => m * L (r + 1) (k + 1))
      ((Nat.add_comm (k + 1) (r + 1 + 1)).trans (Nat.add_right_comm (r + 1) 1 (k + 1)))

theorem R12 : ∀ r, (∀ k, (k + 1) * L r (k + 1) = (r + k + 1) * L r k) ∧
    (∀ k, (r + 1) * L (r + 1) k = (r + k + 1) * L r k)
  | 0 => ⟨fun k => by
      show (k + 1) * 1 = (0 + k + 1) * 1
      rw [Nat.zero_add],
    fun k => by
      show (0 + 1) * L 1 k = (0 + k + 1) * 1
      rw [L_one, Nat.zero_add, Nat.zero_add, Nat.one_mul, Nat.mul_one]⟩
  | r + 1 =>
    have h1 : ∀ k, (k + 1) * L (r + 1) (k + 1) = (r + 1 + k + 1) * L (r + 1) k :=
      fun k => R1_step (R12 r).1 (R12 r).2 k
    ⟨h1, R2_step h1⟩

/-- `(k + 1) C(r + k + 1, k + 1) = (r + 1) C(r + k + 1, k)`. -/
theorem absorb (r k : Nat) : (k + 1) * L r (k + 1) = (r + 1) * L (r + 1) k :=
  ((R12 r).1 k).trans ((R12 r).2 k).symm

theorem step_alg {a x p y n q f : Nat} (ts : a + f * x = p + (y + n * x)) (hn : q + f = n) :
    a = p + (y + q * x) := by
  rw [← hn, FRC.Nat.add_mul, ← Nat.add_assoc y (q * x) (f * x), ← Nat.add_assoc p (y + q * x) (f * x)] at ts
  exact FRC.Nat.add_right_cancel ts

theorem closed_alg {s lp q lq : Nat} (habs : s * lp = q * lq) (d0 d1 : Nat) :
    s * (lp * d0) + q * (lq * d1) = lq * (q * (d1 + d0)) := by
  rw [← FRC.Nat.mul_assoc s lp d0, habs, ← FRC.Nat.mul_assoc q lq d1, ← Nat.mul_add,
    FRC.Nat.mul_left_comm lq q (d1 + d0), ← FRC.Nat.mul_assoc q lq (d1 + d0), Nat.add_comm d0 d1]

theorem table_zero : ∀ m f, m + f = 0 → A 0 f = L m f * der m
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.succ_ne_zero _)
  | m + 1, _, h => absurd ((Nat.succ_add m _).symm.trans h) (Nat.succ_ne_zero _)

theorem table_succ (n : Nat) (ih : ∀ m f, m + f = n → A n f = L m f * der m) :
    ∀ m f, m + f = n + 1 → A (n + 1) f = L m f * der m
  | 0, f, h => by
    have ef : f = n + 1 := (Nat.zero_add f).symm.trans h
    have ts := table_step n (n + 1)
    rw [A_zero (Nat.lt_succ_self n), A_zero (Nat.lt_succ_of_lt (Nat.lt_succ_self n)), prev_succ,
      Nat.mul_zero, Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.add_zero, Nat.add_zero,
      ih 0 n (Nat.zero_add n)] at ts
    rw [ef]
    exact ts
  | 1, f, h => by
    have ef : f = n := Nat.succ.inj ((Nat.add_comm f 1).trans h)
    rw [ef]
    have hP : sumL (fun σ => ind (fixes σ + 1) n) (laws n) = 0 := by
      cases n with
      | zero => exact prev_zero 0
      | succ n' =>
        exact (prev_succ (n' + 1) n').trans ((ih 1 n' (Nat.add_comm 1 n')).trans (Nat.mul_zero _))
    have ts := table_step n n
    rw [hP, A_zero (Nat.lt_succ_self n), Nat.mul_zero, Nat.zero_add, Nat.zero_add] at ts
    exact (FRC.Nat.add_right_cancel (ts.trans (Nat.zero_add _).symm)).trans (Nat.mul_zero (L 1 n)).symm
  | m + 2, f, h => by
    have hn : m + 1 + f = n := Nat.succ.inj ((Nat.succ_add (m + 1) f).symm.trans h)
    have hY : m + (f + 1) = n := (Nat.add_right_comm m f 1).trans hn
    have hA : A (n + 1) f = sumL (fun σ => ind (fixes σ + 1) f) (laws n) +
        ((f + 1) * A n (f + 1) + (m + 1) * A n f) := step_alg (table_step n f) hn
    rw [ih (m + 1) f hn, ih m (f + 1) hY, closed_alg (absorb m f)] at hA
    cases f with
    | zero =>
      rw [prev_zero, Nat.zero_add, L_col (m + 1)] at hA
      rw [L_col (m + 2)]
      exact hA
    | succ f' =>
      have hP : m + 2 + f' = n := (Nat.succ_add (m + 1) f').trans hn
      rw [prev_succ, ih (m + 2) f' hP] at hA
      rw [hA]
      exact (FRC.Nat.add_mul _ _ _).symm

/-- The closed form of the table: the permutations on `m + f` states with `f` fixed states number `L m f * der m`. -/
theorem table : ∀ n m f, m + f = n → A n f = L m f * der m
  | 0 => table_zero
  | n + 1 => table_succ n (table n)

/-- 24:D1, the count: the permutations on `n` states with no fixed state number `der n`. -/
theorem count_der (n : Nat) : A n 0 = der n :=
  (table n n 0 (Nat.add_zero n)).trans ((congrArg (fun x => x * der n) (L_col n)).trans (Nat.one_mul _))

end Kurepa

end FRC
