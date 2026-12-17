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

/-! ### Coherence by frames (24:B4, 24:C11)

The unit of a frame of a system of `N` states is a count that shares no divisor from `2` on with `N`. A system is
coherent when the rescalings by the counts of the permutations of its parts are reversible: `k!` on the system for every
`k < N`, and `K m / 2` on the system of `m` states for every `2 ≤ m ≤ N` (24:B4). A rescaling is reversible exactly when
its count is the unit of a frame (`reversible_iff_unit`), and coherence is then primality with Kurepa's statement
(24:C11). -/

/-- 24:B4: the count `c` is the unit of a frame of the system of `N` states, a count coprime to `N` (the frame of a system,
Section 2 of the paper; 24:C10). -/
def FrameUnit (N c : Nat) : Prop := ∀ d, 2 ≤ d → N % d = 0 → c % d ≠ 0

/-- 24:B4, by units: a system of `N ≥ 3` states whose counts of the permutations of its parts are units of frames:
`k!` on the system for every `k < N`, and `K m / 2` on the system of `m` states for every `2 ≤ m ≤ N`. For even `N ≥ 4`
both sides of `coherent_iff_units` fail, so the equivalence holds for every `N`. -/
def CoherentUnits (N : Nat) : Prop :=
  3 ≤ N ∧ (∀ k, k < N → FrameUnit N (fact k)) ∧ (∀ m, 2 ≤ m → m ≤ N → FrameUnit m (half (K m)))

/-- **24:C11, coherence by frames.** A system of `N` states is coherent by frames exactly when `N` is at least three and
prime, and Kurepa's statement holds at `N`. -/
theorem coherent_iff_units (N : Nat) : CoherentUnits N ↔ Coherent N := by
  constructor
  · intro ⟨h3, hk, hm⟩
    have h2 : 2 ≤ N := Nat.le_trans (Nat.le_succ 2) h3
    refine ⟨h3, (prime_iff_parts h2).mpr hk, (kurepa_iff_half_walks N).mpr ?_⟩
    intro m hm2 hmN
    exact (walk_single_cycle (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm2)).mpr (hm m hm2 hmN)
  · intro ⟨h3, hp, hK⟩
    have h2 : 2 ≤ N := Nat.le_trans (Nat.le_succ 2) h3
    refine ⟨h3, (prime_iff_parts h2).mp hp, ?_⟩
    intro m hm2 hmN
    exact (walk_single_cycle (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm2)).mp ((kurepa_iff_half_walks N).mp hK m hm2 hmN)

/-! ### Coherence by reversibility (24:B4, 24:C11)

The rescaling `x ↦ c x + b` takes the state `x` steps from the origin to the state that the walk with step `c` reaches
from `b` after `x` steps. It sends no two states to the same state exactly when that walk visits every state, so exactly
when `c` is the unit of a frame (Section 2 of the paper; 24:C1). -/

/-- 24:B4: the rescaling `x ↦ c x + b` of the system of `N` states is reversible: for every residue `b` it sends no
two states to the same state. -/
def Reversible (N c : Nat) : Prop :=
  ∀ b x y, x < N → y < N → (c * x + b) % N = (c * y + b) % N → x = y

theorem reversible_of_le {N c b x y : Nat} (hN : 0 < N)
    (hw : ∀ k, 0 < k → k < N → (k * c) % N ≠ 0) (hx : x < N) (hyx : y ≤ x)
    (h : (c * x + b) % N = (c * y + b) % N) : x = y := by
  have hj : y + (x - y) = x := FRC.Nat.add_sub_of_le hyx
  have e : c * x + b = (c * y + b) + c * (x - y) := by
    rw [Nat.add_right_comm, ← Nat.left_distrib, hj]
  rw [e] at h
  have h0 : (c * (x - y)) % N = 0 := mod_cancel_left hN h
  cases Nat.eq_zero_or_pos (x - y) with
  | inl hz => rw [hz, Nat.add_zero] at hj; exact hj.symm
  | inr hpos =>
    have hlt : x - y < N := Nat.lt_of_le_of_lt (Nat.sub_le x y) hx
    have h1 : ((x - y) * c) % N = 0 := by rw [Nat.mul_comm]; exact h0
    exact absurd h1 (hw (x - y) hpos hlt)

/-- **24:B4, a reversible rescaling.** The rescaling `x ↦ c x + b` of the system of `N` states is reversible exactly
when `c` is the unit of a frame. -/
theorem reversible_iff_unit {N c : Nat} (hN : 0 < N) : Reversible N c ↔ FrameUnit N c := by
  refine Iff.trans ?_ (walk_single_cycle hN)
  constructor
  · intro hr k hk0 hkN hks
    have e : (c * k + 0) % N = (c * 0 + 0) % N := by
      rw [Nat.add_zero, Nat.add_zero, Nat.mul_zero, Nat.mul_comm c k, hks, FRC.Nat.mod_eq_of_lt hN]
    exact Nat.ne_of_gt hk0 (hr 0 k 0 hkN hN e)
  · intro hw b x y hx hy h
    match Nat.lt_or_ge x y with
    | Or.inl hxy => exact (reversible_of_le hN hw hy (Nat.le_of_lt hxy) h.symm).symm
    | Or.inr hyx => exact reversible_of_le hN hw hx hyx h

/-- 24:B4: a system of `N ≥ 3` states is coherent when the rescalings by the counts of the permutations of its parts
are reversible: by `k!` on the system for every `k < N`, and by `K m / 2` on the system of `m` states for every
`2 ≤ m ≤ N`. -/
def CoherentRev (N : Nat) : Prop :=
  3 ≤ N ∧ (∀ k, k < N → Reversible N (fact k)) ∧ (∀ m, 2 ≤ m → m ≤ N → Reversible m (half (K m)))

theorem coherent_rev_iff_units (N : Nat) : CoherentRev N ↔ CoherentUnits N := by
  constructor
  · intro ⟨h3, hk, hm⟩
    have hN : 0 < N := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) h3
    exact ⟨h3, fun k hkN => (reversible_iff_unit hN).mp (hk k hkN),
      fun m hm2 hmN => (reversible_iff_unit (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm2)).mp (hm m hm2 hmN)⟩
  · intro ⟨h3, hk, hm⟩
    have hN : 0 < N := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) h3
    exact ⟨h3, fun k hkN => (reversible_iff_unit hN).mpr (hk k hkN),
      fun m hm2 hmN => (reversible_iff_unit (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm2)).mpr (hm m hm2 hmN)⟩

/-- **24:C11, coherence by reversibility.** A system of `N` states is coherent exactly when `N` is at least three and
prime, and Kurepa's statement holds at `N`. -/
theorem coherent_reversible_iff (N : Nat) : CoherentRev N ↔ Coherent N :=
  (coherent_rev_iff_units N).trans (coherent_iff_units N)

end Kurepa

end FRC
