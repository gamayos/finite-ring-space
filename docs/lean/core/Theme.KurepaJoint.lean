import FrcCore.Theme.KurepaCycles

/-!
# FrcCore.Theme.KurepaJoint — two cycles that advance together (24-kurepa)

Two cycles of `a` and of `b` states advance together. The pair returns after `k` steps exactly when `L` divides
`k`, and `a b = L g`: the pairs fall into `g` cycles of `L` states, with `g` the greatest common divisor of `a`
and `b` (24:C8). A count has a proper divisor exactly when a walk of one part splits it (24:C6). No axioms.
-/

namespace FRC

namespace Kurepa

/-- 24:C8: two cycles of `a` and `b` states that advance together fall into `g` cycles of `L` states each, with
`a b = L g` and `g` the greatest common divisor of `a` and `b`. -/
theorem joint_cycles {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    ∃ L g, a * b = L * g ∧ (∀ k, (k % a = 0 ∧ k % b = 0) ↔ k % L = 0) ∧ a % g = 0 ∧ b % g = 0 ∧
      (∀ d, 0 < d → a % d = 0 → b % d = 0 → g % d = 0) := by
  obtain ⟨k₀, g, hbg, h0, hret, hag, huniv⟩ := walk_cycles (N := b) (s := a) hb
  have hg0 : 0 < g := by
    cases g with
    | zero => rw [Nat.mul_zero] at hbg; exact absurd hbg (Nat.ne_of_gt hb)
    | succ g => exact Nat.zero_lt_succ g
  have hL0 : 0 < a * k₀ := Nat.mul_pos ha h0
  refine ⟨a * k₀, g, ?_, ?_, hag, ?_, fun d hd had hbd => huniv d hd hbd had⟩
  · rw [hbg, ← FRC.Nat.mul_assoc]
  · intro k
    constructor
    · intro hk
      obtain ⟨j, hj⟩ := FRC.Nat.mod_spec a ha k
      rw [hk.1, Nat.add_zero] at hj
      have hjb : (j * a) % b = 0 := by
        rw [Nat.mul_comm, ← hj]; exact hk.2
      have hjk : j % k₀ = 0 := (hret j).mp hjb
      obtain ⟨c, hc⟩ := FRC.Nat.mod_spec k₀ h0 j
      rw [hjk, Nat.add_zero] at hc
      rw [hj, hc, ← FRC.Nat.mul_assoc]
      exact mul_self_mod (a * k₀) c hL0
    · intro hk
      obtain ⟨c, hc⟩ := FRC.Nat.mod_spec (a * k₀) hL0 k
      rw [hk, Nat.add_zero] at hc
      constructor
      · rw [hc, FRC.Nat.mul_assoc]; exact mul_self_mod a (k₀ * c) ha
      · have e : k = k₀ * c * a := by rw [hc, FRC.Nat.mul_assoc, Nat.mul_comm]
        rw [e]; exact (hret (k₀ * c)).mpr (mul_self_mod k₀ c h0)
  · rw [hbg, Nat.mul_comm]; exact mul_self_mod g k₀ hg0

/-- 24:C9: two cycles advance together, and the second has `s` states. It is back at its start `y` after `t` steps
exactly when `s` divides `t`. So the first cycle, read at the returns of the second, moves by the step `s`: the walk with
the step `s` is the return map of the joint advance. -/
theorem joint_return {s : Nat} (hs : 0 < s) (y t : Nat) : (y + t) % s = y % s ↔ t % s = 0 := by
  constructor
  · intro h
    have hr : t % s < s := FRC.Nat.mod_lt' t hs
    have ha : y % s < s := FRC.Nat.mod_lt' y hs
    rw [FRC.Nat.add_mod y t s hs] at h
    cases Nat.lt_or_ge (y % s + t % s) s with
    | inl hlt =>
      rw [FRC.Nat.mod_eq_of_lt hlt] at h
      exact FRC.Nat.add_left_cancel (h.trans (Nat.add_zero _).symm)
    | inr hge =>
      rw [FRC.Nat.mod_eq_sub_mod hs hge] at h
      have hlt2 : y % s + t % s - s < s := FRC.Nat.sub_lt_of_lt_add (Nat.add_lt_add ha hr) hge
      rw [FRC.Nat.mod_eq_of_lt hlt2] at h
      have e : y % s + t % s = y % s + s := by
        have h3 := FRC.Nat.sub_add_cancel hge
        rw [h] at h3; exact h3.symm
      exact absurd (FRC.Nat.add_left_cancel e) (Nat.ne_of_lt hr)
  · intro h
    rw [FRC.Nat.add_mod y t s hs, h, Nat.add_zero, FRC.Nat.mod_mod y s hs]

/-- 24:C6 (3): a count `N ≥ 2` has a divisor `d` with `1 < d < N`, the number of members of a proper subgroup of
the cycle of `N` residues, exactly when some walk with a step `k!`, `k < N`, is not a single cycle. -/
theorem subgroup_iff_split {N : Nat} (hN : 2 ≤ N) :
    (∃ d, 2 ≤ d ∧ d < N ∧ N % d = 0) ↔
      (∃ k, k < N ∧ ¬ ∀ j, 0 < j → j < N → (j * fact k) % N ≠ 0) := by
  have hN0 : 0 < N := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hN
  constructor
  · intro h
    obtain ⟨d, hd2, hdN, hNd⟩ := h
    refine ⟨d, hdN, fun hs => ?_⟩
    exact (walk_single_cycle hN0).mp hs d hd2 hNd
      (fact_mod (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd2) d (Nat.le_refl d))
  · intro h
    obtain ⟨k, hk, hns⟩ := h
    obtain ⟨q, _, hq, hNq⟩ := prime_factor N N (Nat.le_refl N) hN
    have hqN : q ≤ N := le_of_mod_zero hN0 hNq
    cases Nat.lt_or_eq_of_le hqN with
    | inl hlt => exact ⟨q, hq.1, hlt, hNq⟩
    | inr heq =>
      have hp : FRC.Nat.isPrime N := by rw [← heq]; exact hq
      exact (hns ((prime_iff_single_cycles hN).mp hp k hk)).elim

end Kurepa

end FRC
