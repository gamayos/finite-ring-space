import FrcCore.Theme.KurepaCycles

/-!
# FrcCore.Theme.KurepaHalf — Kurepa's statement as single cycles (24-kurepa)

Kurepa's statement at `N` holds exactly when the walk with the step `K m / 2`, written `half (K m)`, is a single cycle on every system
of `2 ≤ m ≤ N` states (24:C5). No axioms.
-/

namespace FRC

namespace Kurepa

theorem mod_two_of_mod_four {x : Nat} (h : x % 4 = 2) : x % 2 = 0 := by
  obtain ⟨c, hc⟩ := FRC.Nat.mod_spec 4 (Nat.zero_lt_succ 3) x
  rw [h] at hc
  have e4 : 4 * c = 2 * (2 * c) := FRC.Nat.mul_assoc 2 2 c
  rw [hc, e4]
  exact FRC.Nat.add_mul_mod_self_left 2 (2 * c) 2 (Nat.zero_lt_succ 1)

/-- The half of a count, by recursion: `half n = n / 2`. -/
def half : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => half n + 1

theorem half_spec : ∀ x, x % 2 = 0 → x = 2 * half x
  | 0, _ => rfl
  | 1, h => absurd h (by decide)
  | n + 2, h => by
    have h' : n % 2 = 0 := by
      have e := FRC.Nat.add_mul_mod_self_left n 1 2 (Nat.zero_lt_succ 1)
      rw [Nat.add_comm] at e
      exact e.symm.trans h
    exact congrArg (fun y => y + 2) (half_spec n h')

theorem half_odd {x : Nat} (h : x % 4 = 2) : (half x) % 2 ≠ 0 := fun h2 => by
  obtain ⟨e, he⟩ := FRC.Nat.mod_spec 2 (Nat.zero_lt_succ 1) (half x)
  rw [h2, Nat.add_zero] at he
  have hx := half_spec x (mod_two_of_mod_four h)
  rw [he] at hx
  have h4 : x % 4 = 0 := by
    have e4 : 2 * (2 * e) = 4 * e := (FRC.Nat.mul_assoc 2 2 e).symm
    rw [hx, e4]
    exact mul_self_mod 4 e (Nat.zero_lt_succ 3)
  rw [h] at h4
  exact absurd h4 (by decide)

/-- 24:C3: `K m` is even from `m = 2` on. -/
theorem K_even : ∀ m, 2 ≤ m → K m % 2 = 0
  | 0, h => absurd h (by decide)
  | 1, h => absurd h (by decide)
  | 2, _ => rfl
  | 3, _ => rfl
  | n + 4, _ => mod_two_of_mod_four (K_mod_four n)

theorem half_even_absurd : ∀ m, 2 ≤ m → m % 2 = 0 → (half (K m)) % 2 = 0 → False
  | 0, h, _, _ => absurd h (by decide)
  | 1, h, _, _ => absurd h (by decide)
  | 2, _, _, hs => absurd hs (by decide)
  | 3, _, hm, _ => absurd hm (by decide)
  | n + 4, _, _, hs => half_odd (K_mod_four n) hs

/-- 24:C5: Kurepa's statement at `N` holds exactly when the walk with the step `K m / 2`, written `half (K m)`, is a single cycle on
every system of `2 ≤ m ≤ N` states. -/
theorem kurepa_iff_half_walks (N : Nat) :
    KurepaAt N ↔ ∀ m, 2 ≤ m → m ≤ N → ∀ j, 0 < j → j < m → (j * (half (K m))) % m ≠ 0 := by
  constructor
  · intro hK m hm2 hmN
    have hm0 : 0 < m := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm2
    apply (walk_single_cycle hm0).mpr
    intro d hd hmd hsd
    obtain ⟨q, _, hq, hdq⟩ := prime_factor d d (Nat.le_refl d) hd
    have hq0 : 0 < q := prime_pos hq
    have hd0 : 0 < d := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd
    have hmq : m % q = 0 := mod_trans hq0 hd0 hmd hdq
    have hsq : (half (K m)) % q = 0 := mod_trans hq0 hd0 hsd hdq
    cases Nat.lt_or_ge q 3 with
    | inl hlt =>
      have hq2 : q = 2 := Nat.le_antisymm (Nat.le_of_lt_succ hlt) hq.1
      rw [hq2] at hmq hsq
      exact half_even_absurd m hm2 hmq hsq
    | inr hge =>
      have hKq : K m % q = 0 := by
        rw [half_spec (K m) (K_even m hm2), Nat.mul_comm]
        exact FRC.Nat.mul_mod_eq_zero_left hq0 hsq
      exact (kurepa_iff_systems N).mp hK m hm0 hmN q hq hge hmq hKq
  · intro hw
    apply (kurepa_iff_systems N).mpr
    intro m hm0 hmN q hq h3 hmq hKq
    have hqm : q ≤ m := le_of_mod_zero hm0 hmq
    have hm2 : 2 ≤ m := Nat.le_trans (Nat.le_trans (Nat.le_succ 2) h3) hqm
    have hsq : (half (K m)) % q = 0 := by
      have h2 : (2 * (half (K m))) % q = 0 := by
        rw [← half_spec (K m) (K_even m hm2)]; exact hKq
      cases FRC.Nat.prime_mul_mod hq h2 with
      | inl h =>
        exact absurd h (by
          rw [FRC.Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) h3)]; decide)
      | inr h => exact h
    exact (walk_single_cycle hm0).mp (hw m hm2 hmN) q hq.1 hmq hsq

end Kurepa

end FRC
