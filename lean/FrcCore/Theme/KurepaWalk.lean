import FrcCore.Theme.KurepaMoments

/-!
# FrcCore.Theme.KurepaWalk — the cycles of a walk (24-kurepa)

The walk with step `s` on a system of `N` states returns to its start after `k` steps exactly when `N` divides
`k s`. The walk is a single cycle, with no return before `N` steps, exactly when `N` and `s` share no divisor
from `2` on (24:C1). The coefficients of 24:E3 (ii) at `k` and at `p - 1 - k` have the product `(-1)^(k+1)`
(24:E3 (iii)). No axioms.
-/

namespace FRC

namespace Kurepa

theorem mul_self_mod (N t : Nat) (hN : 0 < N) : (N * t) % N = 0 :=
  FRC.Nat.add_mul_mod_self_left 0 t N hN

/-- 24:C1: the walk with step `s` on `N` states is a single cycle exactly when `N` and `s` share no divisor
from `2` on. -/
theorem walk_single_cycle {N s : Nat} (hN : 0 < N) :
    (∀ k, 0 < k → k < N → (k * s) % N ≠ 0) ↔ (∀ d, 2 ≤ d → N % d = 0 → s % d ≠ 0) := by
  constructor
  · intro hw d hd hNd hsd
    have hd0 : 0 < d := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd
    obtain ⟨a, ha⟩ := FRC.Nat.mod_spec d hd0 N
    obtain ⟨t, ht⟩ := FRC.Nat.mod_spec d hd0 s
    rw [hNd, Nat.add_zero] at ha
    rw [hsd, Nat.add_zero] at ht
    have ha0 : 0 < a := by
      cases a with
      | zero => rw [Nat.mul_zero] at ha; exact absurd ha (Nat.ne_of_gt hN)
      | succ a => exact Nat.zero_lt_succ a
    have haN : a < N := by
      have h := FRC.Nat.mul_lt_mul_of_lt_of_pos (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hd) ha0
      rw [Nat.one_mul] at h
      rw [ha]; exact h
    apply hw a ha0 haN
    have e : a * s = N * t := by
      rw [ht, ha, FRC.Nat.mul_left_comm a d t, ← FRC.Nat.mul_assoc d a t]
    rw [e]; exact mul_self_mod N t hN
  · intro hc k hk0 hkN hks
    cases least_or_none (fun m => 0 < m ∧ (m * s) % N = 0) (fun _ => inferInstance) (k + 1) with
    | inl hnone => exact hnone k (Nat.lt_succ_self k) ⟨hk0, hks⟩
    | inr hex =>
      obtain ⟨k₀, hk₀lt, ⟨hk₀pos, hk₀s⟩, hmin⟩ := hex
      have hk₀le : k₀ ≤ k := Nat.le_of_lt_succ hk₀lt
      obtain ⟨a, ha⟩ := FRC.Nat.mod_spec k₀ hk₀pos N
      have hr : N % k₀ = 0 := by
        cases Nat.eq_zero_or_pos (N % k₀) with
        | inl h => exact h
        | inr hpos =>
          have hrlt : N % k₀ < k₀ := Nat.mod_lt N hk₀pos
          have hrs : (N % k₀ * s) % N = 0 := by
            apply FRC.Nat.mod_eq_zero_of_add hN (a := k₀ * a * s)
            · rw [← FRC.Nat.add_mul, ← ha]; exact mul_self_mod N s hN
            · have e : k₀ * a * s = k₀ * s * a := by
                rw [FRC.Nat.mul_assoc, Nat.mul_comm a s, ← FRC.Nat.mul_assoc]
              rw [e]; exact FRC.Nat.mul_mod_eq_zero_left hN hk₀s
          exact absurd (show 0 < N % k₀ ∧ (N % k₀ * s) % N = 0 from ⟨hpos, hrs⟩) (hmin (N % k₀) hrlt)
      rw [hr, Nat.add_zero] at ha
      have ha2 : 2 ≤ a := by
        cases a with
        | zero => rw [Nat.mul_zero] at ha; exact absurd ha (Nat.ne_of_gt hN)
        | succ a' =>
          cases a' with
          | zero =>
            have e : N = k₀ := ha.trans (Nat.mul_one k₀)
            exact absurd (Nat.lt_of_le_of_lt hk₀le hkN) (by rw [e]; exact Nat.lt_irrefl k₀)
          | succ a'' => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le a''))
      obtain ⟨t, ht⟩ := FRC.Nat.mod_spec N hN (k₀ * s)
      rw [hk₀s, Nat.add_zero] at ht
      have hs : s = a * t := by
        apply Nat.eq_of_mul_eq_mul_left hk₀pos
        rw [ht, ha, FRC.Nat.mul_assoc]
      have ha0 : 0 < a := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) ha2
      apply hc a ha2
      · rw [ha, Nat.mul_comm k₀ a]; exact mul_self_mod a k₀ ha0
      · rw [hs]; exact mul_self_mod a t ha0

variable {p : Nat} [Pos p]

/-- 24:E3 (iii): the coefficients `(-1)^k c k` at `k` and at `p - 1 - k` have the product `(-1)^(k+1)`. -/
theorem coefficient_reflection {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1)
    (c : Nat → Shell p) (hc : ∀ j, j < p → factS j * c j = 1) {k m : Nat} (h : k + m = q + 1) :
    ((-1 : Shell p) ^ k * c k) * ((-1 : Shell p) ^ m * c m) = (-1) ^ (k + 1) := by
  have e1 : (-1 : Shell p) ^ k * c k = -factS m := by
    rw [inv_fact hq hp hodd c hc h, ← Shell.mul_assoc, ← Shell.mul_assoc, neg_one_pow_double, Shell.one_mul,
      Shell.neg_one_mul]
  have e2 : (-1 : Shell p) ^ m * c m = -factS k := by
    rw [inv_fact hq hp hodd c hc ((Nat.add_comm m k).trans h), ← Shell.mul_assoc, ← Shell.mul_assoc,
      neg_one_pow_double, Shell.one_mul, Shell.neg_one_mul]
  rw [e1, e2, Shell.neg_mul_neg, Shell.mul_comm]
  exact wilson_reflection hq hp hodd k m h

end Kurepa

end FRC
