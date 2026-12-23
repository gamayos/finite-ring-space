import FrcCore.Transform

/-!
# FrcCore.Theme.Defect — the internal defect on the exponent cycle (the fractal theme)

The seventh file of the fractal theme (42-fractal, 22 December 2026). On the exponent cycle of `n = p − 1 = 4κ` indices
the quarter-turn zoom is the shift by `κ`, `σ^κ = sk κ` with `sk s k j = [(j + s) mod n = k]`, and the shell transform
`𝖥 = i W` of 6-fourier has `𝖥² = J`, the reversal (`Transform.F_sq`). The trace of `J` is `2` (its diagonal is `1`
exactly at `k = 0` and `k = 2κ`), and the trace of `σ^{2κ}` is `0` (no index is moved to itself by half the cycle).
A conjugation preserves traces, so no invertible matrix `T` over `𝔽_p` has `T σ^κ = 𝖥 T` (row 42:C8,
`internal_defect`). No axioms.
-/

namespace FRC
namespace Shell
namespace Frame

variable {p : Nat} [Pos p] {κ : Nat} {g : Shell p}

/-- The product on the cycle, `(A B)_{kj} = Σ_{l<n} A_{kl} B_{lj}`, and the trace. -/
def cymul (n : Nat) (A B : Nat → Nat → Shell p) (k j : Nat) : Shell p := sumRange (fun l => A k l * B l j) n
def cytr (n : Nat) (A : Nat → Nat → Shell p) : Shell p := sumRange (fun k => A k k) n

/-- The shift by `s` on the cycle of `n` indices: `sk n s k j = [(j + s) mod n = k]`. -/
def sk (n s k j : Nat) : Shell p := if (j + s) % n = k then 1 else 0

theorem dsum_swap (f : Nat → Nat → Shell p) (m : Nat) : ∀ n,
    sumRange (fun i => sumRange (fun j => f i j) n) m = sumRange (fun j => sumRange (fun i => f i j) m) n
  | 0 => by rw [sumRange_zero]; exact sum_zero m (fun _ _ => sumRange_zero _)
  | n + 1 => by
    rw [sumRange_succ, ← dsum_swap f m n, ← sum_add]
    exact sum_congr m (fun i _ => sumRange_succ _ n)

theorem cymul_assoc (n : Nat) (A B C : Nat → Nat → Shell p) (k j : Nat) :
    cymul n (cymul n A B) C k j = cymul n A (cymul n B C) k j := by
  unfold cymul
  rw [sum_congr n (fun l _ => (sum_mul_right (fun t => A k t * B t l) (C l j) n).symm), dsum_swap]
  refine sum_congr n (fun t _ => ?_)
  rw [← sum_mul_left]
  exact sum_congr n (fun l _ => mul_assoc _ _ _)

theorem cymul_congr {n : Nat} {A A' B B' : Nat → Nat → Shell p} {k j : Nat}
    (hA : ∀ l, l < n → A k l = A' k l) (hB : ∀ l, l < n → B l j = B' l j) : cymul n A B k j = cymul n A' B' k j := by
  unfold cymul; exact sum_congr n (fun l hl => by rw [hA l hl, hB l hl])

/-- The trace is cyclic: `tr (A B) = tr (B A)`. -/
theorem cytr_comm (n : Nat) (A B : Nat → Nat → Shell p) : cytr n (cymul n A B) = cytr n (cymul n B A) := by
  unfold cytr cymul
  rw [dsum_swap]
  exact sum_congr n (fun l _ => sum_congr n (fun k _ => mul_comm _ _))

/-- `tr σ^{2κ} = 0`: half the cycle moves every index. -/
theorem cytr_half_shift (F : Frame p κ g) : cytr (p - 1) (sk (p - 1) (2 * κ) : Nat → Nat → Shell p) = 0 := by
  unfold cytr sk
  refine sum_zero (p - 1) (fun k hk => ite_eq_right (fun e => ?_))
  have hn := F.n_eq
  rw [hn] at hk e
  -- (k + 2κ) mod 4κ = k is impossible for k < 4κ
  exact match Nat.lt_or_ge k (2 * κ) with
    | Or.inl hlt => by
        have h1 : k + 2 * κ < 4 * κ := by
          have := Nat.add_lt_add_right hlt (2 * κ)
          rw [show 2 * κ + 2 * κ = 4 * κ from by rw [← Nat.add_mul]] at this; exact this
        rw [FRC.Nat.mod_eq_of_lt h1] at e
        have h2 : k + 2 * κ = k + 0 := by rw [Nat.add_zero]; exact e
        have h3 := FRC.Nat.add_left_cancel h2
        exact absurd h3 (Nat.ne_of_gt (Nat.mul_pos (by decide) F.cap_pos))
    | Or.inr hge => by
        have e1 : k + 2 * κ = (k - 2 * κ) + 4 * κ := by
          rw [show 4 * κ = 2 * κ + 2 * κ from by rw [← Nat.add_mul], ← Nat.add_assoc, FRC.Nat.sub_add_cancel hge]
        have h0 : 0 < 4 * κ := Nat.mul_pos (by decide) F.cap_pos
        rw [e1, Nat.add_comm, Nat.mul_comm 4 κ, show κ * 4 = 4 * κ from Nat.mul_comm κ 4,
          show 4 * κ + (k - 2 * κ) = 4 * κ * 1 + (k - 2 * κ) from by rw [Nat.mul_one],
          FRC.Nat.add_mul_mod_self_left _ _ _ h0] at e
        have h1 : k - 2 * κ < 4 * κ := Nat.lt_of_le_of_lt (Nat.sub_le k _) hk
        rw [FRC.Nat.mod_eq_of_lt h1] at e
        -- k − 2κ = k forces κ = 0
        have e2 : k - 2 * κ + 2 * κ = k + 2 * κ := by rw [e]
        rw [FRC.Nat.sub_add_cancel hge] at e2
        have h3 := FRC.Nat.add_left_cancel (show k + 0 = k + 2 * κ by rw [Nat.add_zero]; exact e2)
        exact absurd h3.symm (Nat.ne_of_gt (Nat.mul_pos (by decide) F.cap_pos))

/-- `tr J = 2`: the reversal fixes exactly the indices `0` and `2κ`. -/
theorem cytr_reversal (F : Frame p κ g) : cytr (p - 1) (J (p - 1) : Nat → Nat → Shell p) = (1 + 1 : Shell p) := by
  have hn := F.n_pos
  unfold cytr
  have e : ∀ k, k < p - 1 → (J (p - 1) k k : Shell p) = (if k = 0 then 1 else 0) + (if k = 2 * κ then 1 else 0) := by
    intro k hk
    have hr := rev_lt hn k
    rw [J_eq hk hk]
    exact match Nat.decEq k 0 with
      | isTrue e0 => by
          have h2 : k ≠ 2 * κ := by rw [e0]; exact Nat.ne_of_lt (F.two_kappa_pos)
          rw [e0, rev_zero _ hn, ite_eq_left rfl, ite_eq_right (show ¬ (0 = 2 * κ) from fun h => h2 (by rw [e0]; exact h)),
            add_zero]
      | isFalse e0 => by
          rw [ite_eq_right e0, zero_add, rev_of_pos hk (Nat.pos_of_ne_zero e0)]
          -- k = n − k ⟺ k = 2κ
          exact match Nat.decEq k (2 * κ) with
            | isTrue e2 => by
                rw [ite_eq_left e2, ite_eq_left (by rw [e2, ← F.four_kappa, FRC.Nat.add_sub_cancel])]
            | isFalse e2 => by
                rw [ite_eq_right e2, ite_eq_right (fun e3 => e2 (by
                  have e4 : k + k = k + (p - 1 - k) := by rw [← e3]
                  rw [FRC.Nat.add_sub_of_le (Nat.le_of_lt hk), ← F.four_kappa, ← Nat.two_mul, ← Nat.two_mul] at e4
                  exact Nat.eq_of_mul_eq_mul_left (by decide) e4))]
  rw [sum_congr (p - 1) e, sum_add, sum_eq_single hn (fun l _ hl => ite_eq_right hl), ite_eq_left rfl,
    sum_eq_single (F.two_kappa_lt) (fun l _ hl => ite_eq_right hl), ite_eq_left rfl]

/-- 42:C8 — the internal defect: no invertible `T` over `𝔽_p` on the exponent cycle has `T σ^κ = 𝖥 T`. -/
theorem internal_defect (F : Frame p κ g) :
    ¬ ∃ T Ti : Nat → Nat → Shell p,
      (∀ k j, k < p - 1 → j < p - 1 → cymul (p - 1) Ti T k j = if k = j then 1 else 0) ∧
      (∀ k j, k < p - 1 → j < p - 1 → cymul (p - 1) T Ti k j = if k = j then 1 else 0) ∧
      (∀ k j, k < p - 1 → j < p - 1 → cymul (p - 1) T (sk (p - 1) κ) k j = cymul (p - 1) (Fmat g κ) T k j) := by
  intro ⟨T, Ti, hTiT, hTTi, hconj⟩
  have hn := F.n_pos
  let n := p - 1
  -- σ^κ σ^κ = σ^{2κ} on the range
  have hss : ∀ k j, k < n → j < n → cymul n (sk n κ) (sk n κ) k j = (sk n (2 * κ) k j : Shell p) := by
    intro k j hk hj
    unfold cymul
    have hl : (j + κ) % n < n := Nat.mod_lt _ hn
    rw [sum_eq_single hl (fun l _ hne => by
      show sk n κ k l * sk n κ l j = 0
      rw [show (sk n κ l j : Shell p) = 0 from ite_eq_right (fun e => hne e.symm), mul_zero])]
    unfold sk
    rw [ite_eq_left rfl, mul_one, FRC.Nat.mod_add_mod _ _ _ hn, Nat.add_assoc, ← Nat.two_mul]
  -- 𝖥² T = T σ^{2κ} on the range
  have h2 : ∀ k j, k < n → j < n →
      cymul n (cymul n (Fmat g κ) (Fmat g κ)) T k j = cymul n T (sk n (2 * κ)) k j := by
    intro k j hk hj
    rw [cymul_assoc, cymul_congr (fun l _ => rfl) (fun l hl => (hconj l j hl hj).symm), ← cymul_assoc,
      cymul_congr (fun l hl => (hconj k l hk hl).symm) (fun l _ => rfl), cymul_assoc,
      cymul_congr (fun l _ => rfl) (fun l hl => hss l j hl hj)]
  -- tr 𝖥² = tr (T σ^{2κ} Ti) = tr (σ^{2κ} Ti T) = tr σ^{2κ}
  have htr : cytr n (cymul n (Fmat g κ) (Fmat g κ)) = cytr n (sk n (2 * κ)) := by
    have e1 : ∀ k, k < n → cymul n (Fmat g κ) (Fmat g κ) k k = cymul n (cymul n T (sk n (2 * κ))) Ti k k := by
      intro k hk
      have e2 : cymul n (cymul n (cymul n (Fmat g κ) (Fmat g κ)) T) Ti k k = cymul n (Fmat g κ) (Fmat g κ) k k := by
        rw [cymul_assoc n (cymul n (Fmat g κ) (Fmat g κ)) T Ti k k,
          cymul_congr (A := cymul n (Fmat g κ) (Fmat g κ)) (A' := cymul n (Fmat g κ) (Fmat g κ)) (B := cymul n T Ti)
            (B' := fun l j => if l = j then (1 : Shell p) else 0) (fun l _ => rfl) (fun l hl => hTTi l k hl hk)]
        unfold cymul
        rw [sum_eq_single hk (fun l _ hne => by
          show _ * (if l = k then (1 : Shell p) else 0) = 0; rw [ite_eq_right hne, mul_zero])]
        show _ * (if k = k then (1 : Shell p) else 0) = _
        rw [ite_eq_left rfl, mul_one]
      rw [← e2]
      exact cymul_congr (fun l hl => h2 k l hk hl) (fun l _ => rfl)
    unfold cytr
    rw [sum_congr n e1]
    show cytr n (cymul n (cymul n T (sk n (2 * κ))) Ti) = cytr n (sk n (2 * κ))
    rw [show cytr n (cymul n (cymul n T (sk n (2 * κ))) Ti) = cytr n (cymul n T (cymul n (sk n (2 * κ)) Ti)) from
      sum_congr n (fun k _ => cymul_assoc n T _ Ti k k), cytr_comm, ]
    unfold cytr
    refine sum_congr n (fun k hk => ?_)
    rw [cymul_assoc n (sk n (2 * κ)) Ti T k k,
      cymul_congr (A := sk n (2 * κ)) (A' := sk n (2 * κ)) (B := cymul n Ti T)
        (B' := fun l j => if l = j then (1 : Shell p) else 0) (fun l _ => rfl) (fun l hl => hTiT l k hl hk)]
    unfold cymul
    rw [sum_eq_single hk (fun l _ hne => by
      show _ * (if l = k then (1 : Shell p) else 0) = 0; rw [ite_eq_right hne, mul_zero])]
    show _ * (if k = k then (1 : Shell p) else 0) = _
    rw [ite_eq_left rfl, mul_one]
  have hJ : cytr n (cymul n (Fmat g κ) (Fmat g κ)) = cytr n (J n) := by
    unfold cytr; exact sum_congr n (fun k _ => F.F_sq k k)
  rw [hJ, cytr_reversal F, cytr_half_shift F] at htr
  exact F.two_ne_zero (by rw [two_eq_one_add_one]; exact htr)

end Frame
end Shell
end FRC
