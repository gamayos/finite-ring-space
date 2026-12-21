import FrcCore.Theme.Subject

/-!
# FrcCore.Theme.Pair — the pair `(p, Ω)`: the window, the leak rate, the joint cycle, the tick arithmetic and the
covering parity theorem (the subject theme's second file; 38-s13, 12 October 2026)

The arithmetic of a Subject `p = 4κ + 1` hosted by a Carrier `Ω = 4S + 1`, from *The Light Cone of the Minimal Pair*
(tree `38-s13-20260801`), on the naturals and on the shell:

* **38:A2** the tower congruence `4a − κb = 1` has a solution for every odd `κ` (`tower_solvable`), with the unit
  solution `(1, 1)` exactly at `κ = 3` (`tower_unit`);
* **38:A8, 38:B2** the capacity clause: `4k < p` exactly when `k ≤ κ`, and the sum of two such heights does not wrap,
  `k₁ + k₂ ≤ 2κ < 4κ` (`window`, `window_sum`);
* **38:C10, 38:X1** the per-chronon drift rate `(κ/S)/(p − 1) = 1/(4S) = 1/(Ω − 1)`, `κ`-free, as integer
  identities (`leak_rate`);
* **38:C14** the joint cycle of a `κ`-odd pair (`S = 2m` even): for `ℓ` a common multiple of `κ = 2a + 1` and `m` with
  `ℓ/m` odd, the shell is home and the Carrier reads the half at `4ℓ` steps, both home at `8ℓ` (`joint_cycle`); on
  frames, `g^{4ℓ} = 1` and `h^{4ℓ} = −1` (`joint_cycle_frame`), and the joint returns (`joint_return_iff`,
  `joint_return_eight`);
* **38:C1, 38:C4** the flow law as a count on the cycle, home at the row's own clock (`tick`, `tick_home`,
  `retarded_flow`); the half-turn of the cycle and of the spinor clock (`half_turn`, `spinor_half`);
* **38:A12, 38:A13, 38:D3** the quarter roots on a prime field (`quarter_roots`), the spinor dichotomy with the
  witnesses of the fold congruence bounded (`spinor_dichotomy`, `fold_bounded`) and the closing of the tower
  (`tower_closes`);
* **38:P2** registration on the past cone: the retarded label and its periodic lift (`past_cone_label`,
  `past_cone_label_mod`); the class of a label free of the rung and the ratio of two rows are in `Theme/Sky.lean`;
* **38:D12** the covering parity theorem: the steps of the proof in the paper, the tent fold `mt ≡ ±k (mod 2p)`
  (`tent_row_even`, `tent_row_odd`, `tent_row_of_plus`, `tent_row_of_minus`), the step modulo `2p` (`crt_odd`) and the
  parity count (`four_products_one_odd`); and an earlier proof through the reflection identity `⌊ab/p⌋ + ⌊(p − a)b/p⌋ = b − 1` on a prime shell
  (`reflection_identity`), the four candidate identities and the multiplicity `μ ∈ {1, 3}` with `μ = 3` exactly on the
  even rows and the position law of the odd sector (`covering_parity`), the quotients taken as the division
  algorithm's (`FRC.Nat.mod_spec`, `quot_unique`), the parities decided by the kernel on the eight-case table;
* the kernel-decided instance data at `(13, 233)` that 7-spacetime cites (`recurrence`, `flow_stations`, `two_faces`).
  The other instance declarations left the core on 21 December 2026: 38-s13 states its instance values as numerical
  rows, checked in python.

No prelude division lemma is used (they carry `propext`); the quotients are named by their defining equations. No axioms.
-/

namespace FRC.Pair

open FRC.Shell

/-! ## 38:A2 — the tower congruence -/

/-- 38:A2 — the tower congruence `4a − κb = 1` is solvable for every odd `κ`: `(a, b) = ((3κ + 1)/4, 3)` for
`κ ≡ 1 (mod 4)` and `((κ + 1)/4, 1)` for `κ ≡ 3 (mod 4)` — the instances `(1, 1)` at `κ = 3`, `(4, 3)` at `κ = 5`,
`(2, 1)` at `κ = 7`. -/
theorem tower_solvable (κ : Nat) (hκ : κ % 2 = 1) : ∃ a b : Nat, 4 * a = κ * b + 1 := by
  obtain ⟨q, hq⟩ := FRC.Nat.mod_spec 4 (by decide) κ
  have hr : κ % 4 = 1 ∨ κ % 4 = 3 := by
    have h2 : (4 * q + κ % 4) % 2 = 1 := by rw [← hq]; exact hκ
    have e4 : 4 * q = 2 * (2 * q) := by rw [← FRC.Nat.mul_assoc]
    rw [e4, FRC.Nat.add_mul_mod_self_left (κ % 4) (2 * q) 2 (by decide)] at h2
    have key : ∀ r, r < 4 → r % 2 = 1 → r = 1 ∨ r = 3 := by decide
    exact key _ (Nat.mod_lt κ (by decide)) h2
  match hr with
  | .inl h1 =>
    refine ⟨3 * q + 1, 3, ?_⟩
    rw [hq, h1]
    calc 4 * (3 * q + 1) = 4 * (3 * q) + 4 := Nat.mul_add 4 (3 * q) 1
      _ = 4 * q * 3 + 4 := by rw [Nat.mul_comm 3 q, ← FRC.Nat.mul_assoc]
      _ = (4 * q + 1) * 3 + 1 := by rw [FRC.Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  | .inr h3 =>
    refine ⟨q + 1, 1, ?_⟩
    rw [hq, h3, Nat.mul_one, Nat.mul_add, Nat.mul_one]

/-! ## 38:A8, 38:B2 — the resolvable window -/

/-- 38:A8, 38:B2 — the capacity clause: `4k < p = 4κ + 1` exactly when `k ≤ κ`; the window `|k̂| ≤ κ`, and the
radial ladder's `κ` shells. -/
theorem window (κ k : Nat) : 4 * k < 4 * κ + 1 ↔ k ≤ κ :=
  ⟨fun h => Nat.le_of_mul_le_mul_left (Nat.le_of_lt_succ h) (by decide : 0 < 4),
   fun h => Nat.lt_succ_of_le (Nat.mul_le_mul_left 4 h)⟩

/-- 38:A8 — the sum of two heights does not wrap: two heights of magnitude at most `κ` sum to at most `2κ`, strictly
inside one period `4κ = p − 1`. -/
theorem window_sum {κ k₁ k₂ : Nat} (hκ : 0 < κ) (h₁ : k₁ ≤ κ) (h₂ : k₂ ≤ κ) :
    k₁ + k₂ ≤ 2 * κ ∧ 2 * κ < 4 * κ := by
  refine ⟨by rw [Nat.two_mul]; exact Nat.add_le_add h₁ h₂, ?_⟩
  have e : 4 * κ = 2 * κ + 2 * κ := FRC.Nat.add_mul 2 2 κ
  rw [e]; exact Nat.lt_add_of_pos_right (Nat.mul_pos (by decide) hκ)

/-! ## 38:C10 — the per-chronon leak rate -/

/-- 7:A21, 7:A24, 7:A25, 7:F1, 38:C7, 38:C10, 38:X1 — the leak rate per chronon is `κ`-free: `(κ/S)/(p − 1) = 1/(4S) = 1/(Ω − 1)`, as the integer
identities `κ · 4S = S · (p − 1)`, `4S = Ω − 1`, and the temporal face on the cover `2(Ω − 1) = 8S`. -/
theorem leak_rate {p Ω κ S : Nat} (hp : p = 4 * κ + 1) (hΩ : Ω = 4 * S + 1) :
    κ * (4 * S) = S * (p - 1) ∧ 4 * S = Ω - 1 ∧ 2 * (Ω - 1) = 8 * S := by
  have e1 : p - 1 = 4 * κ := by rw [hp]; exact FRC.Nat.add_sub_cancel (4 * κ) 1
  have e2 : Ω - 1 = 4 * S := by rw [hΩ]; exact FRC.Nat.add_sub_cancel (4 * S) 1
  refine ⟨?_, e2.symm, ?_⟩
  · rw [e1]
    calc κ * (4 * S) = 4 * S * κ := Nat.mul_comm κ (4 * S)
      _ = 4 * (S * κ) := FRC.Nat.mul_assoc 4 S κ
      _ = S * (4 * κ) := FRC.Nat.mul_left_comm 4 S κ
  · rw [e2, ← FRC.Nat.mul_assoc]

/-- A multiple of the modulus is `0` modulo it. -/
theorem mod_mul_self (p q : Nat) (hp : 0 < p) : (p * q) % p = 0 :=
  FRC.Nat.mod_unique hp (Nat.add_zero (p * q)).symm

/-! ## 38:C14 — the joint cycle -/

/-- 7:A25, 38:C14 — the joint cycle of a `κ`-odd pair with `S` even: `κ = 2a + 1`, `S = 2m`, `ℓ` a common multiple
of `2a + 1` and `m` with `ℓ/m` odd (`ℓ = (2a + 1)(2u + 1) = m(2v + 1)`). At `4ℓ` ticks the shell is home (`4ℓ ≡ 0 mod 4κ`)
and the Carrier reads the half (`4ℓ ≡ 4m = (Ω − 1)/2 mod 8m`); at `8ℓ` both are home. At the instance `ℓ = 87 = 3 · 29`. -/
theorem joint_cycle {a m u v ℓ : Nat} (hm : 0 < m) (hu : ℓ = (2 * a + 1) * (2 * u + 1)) (hv : ℓ = m * (2 * v + 1)) :
    (4 * ℓ) % (4 * (2 * a + 1)) = 0 ∧ (4 * ℓ) % (8 * m) = 4 * m ∧
    (8 * ℓ) % (4 * (2 * a + 1)) = 0 ∧ (8 * ℓ) % (8 * m) = 0 := by
  have ha0 : 0 < 4 * (2 * a + 1) := Nat.mul_pos (by decide) (Nat.zero_lt_succ _)
  have hb0 : 0 < 8 * m := Nat.mul_pos (by decide) hm
  have hb4 : 4 * m < 8 * m := Nat.mul_lt_mul_of_pos_right (by decide : 4 < 8) hm
  -- `4ℓ = (4(2a + 1)) (2u + 1)` and `8ℓ = (4(2a + 1)) (2(2u + 1))`
  have e1 : 4 * ℓ = 4 * (2 * a + 1) * (2 * u + 1) := by rw [hu, FRC.Nat.mul_assoc]
  have e3 : 8 * ℓ = 4 * (2 * a + 1) * (2 * (2 * u + 1)) := by
    rw [hu]
    calc 8 * ((2 * a + 1) * (2 * u + 1)) = 4 * (2 * ((2 * a + 1) * (2 * u + 1))) := FRC.Nat.mul_assoc 4 2 _
      _ = 4 * ((2 * a + 1) * (2 * (2 * u + 1))) := by rw [FRC.Nat.mul_left_comm 2 (2 * a + 1)]
      _ = 4 * (2 * a + 1) * (2 * (2 * u + 1)) := (FRC.Nat.mul_assoc 4 _ _).symm
  -- `4ℓ = 8m v + 4m` and `8ℓ = (8m) (2v + 1)`
  have e2 : 4 * ℓ = 8 * m * v + 4 * m := by
    rw [hv]
    calc 4 * (m * (2 * v + 1)) = 4 * (m * (2 * v) + m) := by rw [Nat.mul_add, Nat.mul_one]
      _ = 4 * (m * (2 * v)) + 4 * m := Nat.mul_add 4 _ _
      _ = 4 * (2 * (m * v)) + 4 * m := by rw [FRC.Nat.mul_left_comm m 2 v]
      _ = 4 * 2 * (m * v) + 4 * m := by rw [FRC.Nat.mul_assoc 4 2]
      _ = 8 * m * v + 4 * m := by rw [← FRC.Nat.mul_assoc 8]
  have e4 : 8 * ℓ = 8 * m * (2 * v + 1) := by rw [hv, FRC.Nat.mul_assoc]
  refine ⟨by rw [e1, mod_mul_self _ _ ha0], FRC.Nat.mod_unique hb4 e2, by rw [e3, mod_mul_self _ _ ha0],
    by rw [e4, mod_mul_self _ _ hb0]⟩

/-- 7:A25, 38:C14 on the frames: a Subject frame of odd capacity `κ = 2a + 1` and a Carrier frame of even capacity `S = 2m`
return together — at `4ℓ` the Subject's drive is home, `g^{4ℓ} = 1`, and the Carrier's reads the half, `h^{4ℓ} = −1`
(the sign event); at `8ℓ` both are home. -/
theorem joint_cycle_frame {p Ω : Nat} [Pos p] [Pos Ω] {a m : Nat} {g : Shell p} {h : Shell Ω}
    (F : Frame p (2 * a + 1) g) (G : Frame Ω (2 * m) h) (hm : 0 < m) {u v ℓ : Nat}
    (hu : ℓ = (2 * a + 1) * (2 * u + 1)) (hv : ℓ = m * (2 * v + 1)) :
    g ^ (4 * ℓ) = 1 ∧ h ^ (4 * ℓ) = -1 ∧ g ^ (8 * ℓ) = 1 ∧ h ^ (8 * ℓ) = 1 := by
  obtain ⟨c1, c2, c3, c4⟩ := joint_cycle hm hu hv
  have eS : Ω - 1 = 8 * m := by
    rw [G.n_eq]; show 4 * (2 * m) = 8 * m
    rw [← FRC.Nat.mul_assoc]
  have eH : 2 * (2 * m) = 4 * m := by rw [← FRC.Nat.mul_assoc]
  refine ⟨F.pow_eq_one_of_mod (by rw [F.n_eq]; exact c1), ?_, F.pow_eq_one_of_mod (by rw [F.n_eq]; exact c3),
    G.pow_eq_one_of_mod (by rw [eS]; exact c4)⟩
  rw [G.pow_mod, eS, c2, ← eH]; exact G.half_period

/-- 7:A25, 38:C14 — the joint returns are exactly the common multiples of the two periods, so the least is `lcm(p − 1, Ω − 1)`;
for `κ` odd and `S = 2m` even it is `8ℓ`, `ℓ` the least common multiple of `κ` and `m` (`joint_return_eight`), whose
cofactor over `m` is odd (`joint_cycle_frame`). -/
theorem joint_return_iff {p Ω : Nat} [Pos p] [Pos Ω] {κ S : Nat} {g : Shell p} {h : Shell Ω}
    (F : Frame p κ g) (G : Frame Ω S h) (n : Nat) :
    g ^ n = 1 ∧ h ^ n = 1 ↔ n % (p - 1) = 0 ∧ n % (Ω - 1) = 0 :=
  ⟨fun ⟨hg, hh⟩ => ⟨F.mod_eq_zero_of_pow_eq_one hg, G.mod_eq_zero_of_pow_eq_one hh⟩,
   fun ⟨hg, hh⟩ => ⟨F.pow_eq_one_of_mod hg, G.pow_eq_one_of_mod hh⟩⟩

/-- 7:A25, 38:C14 — every common multiple of the periods `4κ` (`κ = 2a + 1` odd) and `8m` (`S = 2m` even) is eight times a common
multiple of `κ` and `m`: with `joint_return_iff` the least joint return is `8ℓ`, `ℓ = lcm(κ, m)`, and its half `4ℓ` is
`joint_cycle_frame`'s sign event (`ℓ/m = κ/gcd(κ, m)` is odd). -/
theorem joint_return_eight {a m n : Nat} (hm : 0 < m) (h4 : n % (4 * (2 * a + 1)) = 0) (h8 : n % (8 * m) = 0) :
    ∃ k, n = 8 * k ∧ k % (2 * a + 1) = 0 ∧ k % m = 0 := by
  have ha0 : 0 < 4 * (2 * a + 1) := Nat.mul_pos (by decide) (Nat.zero_lt_succ _)
  have hb0 : 0 < 8 * m := Nat.mul_pos (by decide) hm
  obtain ⟨v, hv⟩ := FRC.Nat.mod_spec _ hb0 n
  obtain ⟨u, hu⟩ := FRC.Nat.mod_spec _ ha0 n
  rw [h8, Nat.add_zero] at hv
  rw [h4, Nat.add_zero] at hu
  refine ⟨m * v, by rw [hv, FRC.Nat.mul_assoc], ?_, mod_mul_self _ _ hm⟩
  have e : (2 * a + 1) * u = 2 * (m * v) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 4 by decide)
    calc 4 * ((2 * a + 1) * u) = 4 * (2 * a + 1) * u := (FRC.Nat.mul_assoc _ _ _).symm
      _ = 8 * m * v := hu.symm.trans hv
      _ = 4 * (2 * (m * v)) := by
        show 4 * 2 * m * v = 4 * (2 * (m * v))
        rw [FRC.Nat.mul_assoc (4 * 2), FRC.Nat.mul_assoc 4 2]
  obtain ⟨k, hk⟩ := FRC.Nat.mod_spec 2 (by decide) u
  rcases FRC.Nat.mod_two_cases u with h0 | h1
  · rw [h0, Nat.add_zero] at hk
    rw [hk, FRC.Nat.mul_left_comm] at e
    rw [← Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide) e]
    exact mod_mul_self _ _ (Nat.zero_lt_succ _)
  · rw [h1] at hk
    rw [hk, Nat.mul_add, Nat.mul_one, FRC.Nat.mul_left_comm, ← Nat.add_assoc, Nat.add_comm (2 * ((2 * a + 1) * k)) (2 * a),
      ← Nat.mul_add] at e
    -- `2 (a + (2a + 1) k) + 1 = 2 m'`: odd against even
    have h1' : (2 * (a + (2 * a + 1) * k) + 1) % 2 = 1 := FRC.Nat.mod_unique (by decide) rfl
    rw [e, mod_mul_self _ _ (by decide)] at h1'
    exact absurd h1' (by decide)

/-! ## 38:C1, 38:C4 — the tick arithmetic of the flow -/

/-- 38:C1 — the flow law as a tick count: on the cycle of `n` ticks, row `k` at clock `b` stands at
`(k − b) mod n`, read as `(k + (n − b mod n)) mod n`; the law `φ(k) = −(b_C − k)π/116` is this count in units of
`2π/232`. -/
def tick (n k b : Nat) : Nat := (k + (n - b % n)) % n

/-- 7:A26, 38:C1 — home: at the row's own clock the count is `0`. -/
theorem tick_home (n : Nat) (hn : 0 < n) (k : Nat) : tick n k k = 0 := by
  obtain ⟨q, hq⟩ := FRC.Nat.mod_spec n hn k
  have hle : k % n ≤ n := Nat.le_of_lt (FRC.Nat.mod_lt' k hn)
  have e : k + (n - k % n) = n * (q + 1) + 0 := by
    rw [Nat.add_zero, Nat.mul_add, Nat.mul_one]
    calc k + (n - k % n) = n * q + k % n + (n - k % n) := by rw [← hq]
      _ = n * q + (k % n + (n - k % n)) := Nat.add_assoc _ _ _
      _ = n * q + n := by rw [FRC.Nat.add_sub_of_le hle]
  exact FRC.Nat.mod_unique hn e

/-- The parity image: half a cycle on from the row's own clock the count is the half, `m` on `2m` ticks
(`116` on `C₂₃₂`: `b_C = 116 + k`). -/
theorem tick_half (m : Nat) (hm : 0 < m) (k : Nat) : tick (2 * m) k (k + m) = m := by
  have h2 : 0 < 2 * m := Nat.mul_pos (by decide) hm
  obtain ⟨q, hq⟩ := FRC.Nat.mod_spec (2 * m) h2 (k + m)
  have hle : (k + m) % (2 * m) ≤ 2 * m := Nat.le_of_lt (FRC.Nat.mod_lt' (k + m) h2)
  -- `tick + m ≡ 0`: `k + (2m − r) + m = (k + m) + (2m − r) = 2m q + r + (2m − r) = 2m (q + 1)`
  have e : k + (2 * m - (k + m) % (2 * m)) + m = 2 * m * (q + 1) + 0 := by
    rw [Nat.add_zero, Nat.mul_add, Nat.mul_one, Nat.add_right_comm]
    calc k + m + (2 * m - (k + m) % (2 * m))
        = 2 * m * q + (k + m) % (2 * m) + (2 * m - (k + m) % (2 * m)) := by rw [← hq]
      _ = 2 * m * q + ((k + m) % (2 * m) + (2 * m - (k + m) % (2 * m))) := Nat.add_assoc _ _ _
      _ = 2 * m * q + 2 * m := by rw [FRC.Nat.add_sub_of_le hle]
  have hz : (k + (2 * m - (k + m) % (2 * m)) + m) % (2 * m) = 0 := FRC.Nat.mod_unique h2 e
  -- the count `t < 2m` with `(t + m) % 2m = 0` is `m`
  unfold tick
  obtain ⟨s, hs⟩ := FRC.Nat.mod_spec (2 * m) h2 (k + (2 * m - (k + m) % (2 * m)))
  have ht := FRC.Nat.mod_lt' (k + (2 * m - (k + m) % (2 * m))) h2
  generalize (k + (2 * m - (k + m) % (2 * m))) % (2 * m) = t at hs ht hz
  generalize k + (2 * m - (k + m) % (2 * m)) = x at hs hz
  rw [hs, Nat.add_assoc, FRC.Nat.add_mul_mod_self_left _ _ _ h2] at hz
  obtain ⟨c, hc⟩ := FRC.Nat.mod_spec (2 * m) h2 (t + m)
  rw [hz, Nat.add_zero] at hc
  -- `t + m = 2m c` with `m ≤ t + m < 3m`: `c = 1`
  match c with
  | 0 => exact absurd (hc.trans (Nat.mul_zero _)) (Nat.ne_of_gt (Nat.lt_of_lt_of_le hm (Nat.le_add_left m t)))
  | 1 =>
    rw [Nat.mul_one, Nat.two_mul] at hc
    exact Nat.add_right_cancel hc
  | c + 2 =>
    have h3 : 2 * m * 2 ≤ 2 * m * (c + 2) := Nat.mul_le_mul_left _ (Nat.le_add_left 2 c)
    have hmle : m ≤ 2 * m := by rw [Nat.two_mul]; exact Nat.le_add_left m m
    have h4 : t + m < 2 * m * 2 := by
      rw [Nat.mul_comm (2 * m) 2, Nat.two_mul (2 * m)]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right ht m) (Nat.add_le_add_left hmle (2 * m))
    exact absurd (hc ▸ Nat.lt_of_lt_of_le h4 h3) (Nat.lt_irrefl _)

/-- 38:C4 — the half turn on the cycle of `2m` ticks is the point reflection: two half turns are the identity, the
reflection `x ↦ 2m − x` is the negation (`x + (2m − x) ≡ 0`), and the rim `m` is its own reflection (the rim kiss). -/
theorem half_turn (m : Nat) (hm : 0 < m) (x : Nat) :
    (x + m + m) % (2 * m) = x % (2 * m) ∧ (x + (2 * m - x % (2 * m))) % (2 * m) = 0 ∧
    (2 * m - m % (2 * m)) % (2 * m) = m % (2 * m) := by
  have h2 : 0 < 2 * m := Nat.mul_pos (by decide) hm
  have hm2 : m < 2 * m := by rw [Nat.two_mul]; exact Nat.lt_add_of_pos_right hm
  refine ⟨?_, tick_home (2 * m) h2 x, ?_⟩
  · rw [Nat.add_assoc, ← Nat.two_mul, FRC.Nat.add_mod x (2 * m) (2 * m) h2, FRC.Nat.mod_self _ h2, Nat.add_zero,
      FRC.Nat.mod_mod x _ h2]
  · rw [FRC.Nat.mod_eq_of_lt hm2]
    have e : 2 * m - m = m := by rw [Nat.two_mul]; exact FRC.Nat.add_sub_cancel m m
    rw [e, FRC.Nat.mod_eq_of_lt hm2]

/-! ## 38:D12 — the reflection identity and the covering parity theorem -/

/-- 38:D12 — the reflection identity on a prime shell: for `0 < a, b < p` the quotients of `ab` and `(p − a)b` by `p`
sum to `b − 1`, `⌊ab/p⌋ + ⌊(p − a)b/p⌋ + 1 = b`. The quotients are the division algorithm's: `ab = p q₁ + (ab mod p)`
and `(p − a)b = p q₂ + ((p − a)b mod p)` (`FRC.Nat.mod_spec` names them, `quot_unique` makes them unique). -/
theorem reflection_identity {p a b q₁ q₂ : Nat} (hp : FRC.Nat.isPrime p) (ha0 : 0 < a) (ha : a < p)
    (hb0 : 0 < b) (hb : b < p) (h₁ : a * b = p * q₁ + (a * b) % p)
    (h₂ : (p - a) * b = p * q₂ + ((p - a) * b) % p) : q₁ + q₂ + 1 = b := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hr1 := FRC.Nat.mod_lt' (a * b) hp0
  have hr2 := FRC.Nat.mod_lt' ((p - a) * b) hp0
  -- `ab mod p ≠ 0`: `p` prime, `a, b` nonzero residues
  have hne : (a * b) % p ≠ 0 := fun h0 =>
    match FRC.Nat.prime_mul_mod hp h0 with
    | .inl h => Nat.ne_of_gt ha0 (by rw [FRC.Nat.mod_eq_of_lt ha] at h; exact h)
    | .inr h => Nat.ne_of_gt hb0 (by rw [FRC.Nat.mod_eq_of_lt hb] at h; exact h)
  -- `pb = p (q₁ + q₂) + (r₁ + r₂)`
  have hsum : p * b = p * (q₁ + q₂) + ((a * b) % p + ((p - a) * b) % p) := by
    calc p * b = (a + (p - a)) * b := by rw [FRC.Nat.add_sub_of_le (Nat.le_of_lt ha)]
      _ = a * b + (p - a) * b := FRC.Nat.add_mul a (p - a) b
      _ = p * q₁ + (a * b) % p + (p * q₂ + ((p - a) * b) % p) := by rw [← h₁, ← h₂]
      _ = p * (q₁ + q₂) + ((a * b) % p + ((p - a) * b) % p) := by
        rw [Nat.mul_add, FRC.Nat.add_add_add_comm]
  -- the residues sum to `0` or `p`; not `0`
  have hmod : ((a * b) % p + ((p - a) * b) % p) % p = 0 := by
    have := FRC.Nat.add_mul_mod_self_left ((a * b) % p + ((p - a) * b) % p) (q₁ + q₂) p hp0
    rw [← hsum] at this
    rw [← this]; exact mod_mul_self p b hp0
  obtain ⟨c, hc⟩ := FRC.Nat.mod_spec p hp0 ((a * b) % p + ((p - a) * b) % p)
  rw [hmod, Nat.add_zero] at hc
  have hlt2 : (a * b) % p + ((p - a) * b) % p < p * 2 := by
    rw [Nat.mul_two]; exact Nat.add_lt_add hr1 hr2
  match c with
  | 0 =>
    rw [Nat.mul_zero] at hc
    exact absurd (Nat.eq_zero_of_le_zero (hc ▸ Nat.le_add_right _ _)) hne
  | 1 =>
    rw [Nat.mul_one] at hc
    rw [hc] at hsum
    have e : p * b = p * (q₁ + q₂ + 1) := by rw [hsum, Nat.mul_succ]
    exact (Nat.eq_of_mul_eq_mul_left hp0 e).symm
  | c + 2 =>
    have h3 : p * 2 ≤ p * (c + 2) := Nat.mul_le_mul_left p (Nat.le_add_left 2 c)
    exact absurd (hc ▸ Nat.lt_of_lt_of_le hlt2 h3) (Nat.lt_irrefl _)

/-- The multiplicity of a node from the wrap counts of its four candidate slots `(M, a)`, `(p − M, a)`, `(M, p − a)`,
`(p − M, p − a)`, which must be even, odd, odd, even in turn to land on the node's route. -/
def mu (A B C D : Nat) : Nat :=
  (if A % 2 = 0 then 1 else 0) + (if B % 2 = 1 then 1 else 0) + (if C % 2 = 1 then 1 else 0) +
    (if D % 2 = 0 then 1 else 0)

theorem mu_mod (A B C D : Nat) : mu A B C D = mu (A % 2) (B % 2) (C % 2) (D % 2) := by
  unfold mu
  rw [FRC.Nat.mod_mod A 2 (by decide), FRC.Nat.mod_mod B 2 (by decide), FRC.Nat.mod_mod C 2 (by decide),
    FRC.Nat.mod_mod D 2 (by decide)]

/-- 38:D12 — the eight-case parity table, decided by the kernel on the residues: with `x = ā`, `y = M̄`, `z = α = A mod 2`,
`u, v, t` the parities of `B, C, D` and `w = k̄`, the relations `k̄ = ā M̄ + α`, `A + B + 1 = a`, `A + C + 1 = M`,
`C + D + 1 = p − a` force `μ = 3` exactly when `k̄ = 0`, `μ ∈ {1, 3}`, and on an odd row the single match is a direct
slot (wrap `A` even or `B` odd, parameter `a`) exactly when `a` is odd. -/
theorem parity_table : ∀ x, x < 2 → ∀ y, y < 2 → ∀ z, z < 2 → ∀ u, u < 2 → ∀ v, v < 2 → ∀ t, t < 2 →
    ∀ w, w < 2 → (z + w) % 2 = (x * y) % 2 → (z + u + 1) % 2 = x → (z + v + 1) % 2 = y → (v + t + 1) % 2 = (1 + x) % 2 →
    (mu z u v t = 3 ↔ w = 0) ∧ (mu z u v t = 1 ∨ mu z u v t = 3) ∧ (w = 1 → (x = 1 ↔ (z = 0 ∨ u = 1))) := by
  decide

/-- Two residues mod 2 from a sum: `(s + x) % 2 = 1` with `s, x < 2` gives `s = (1 + x) % 2`. -/
theorem odd_sum_residue : ∀ s, s < 2 → ∀ x, x < 2 → (s + x) % 2 = 1 → s = (1 + x) % 2 := by decide

/-- 38:D12 — **the covering parity theorem** (Theorem *The covering parity theorem*, Lemma *The all-shell parity
table*). On an odd prime shell `p`, a node of shell `a` and row `k` (`0 < a, k < p`) with `M = k a⁻¹` (`aM ≡ k`,
`0 < M < p`) has the four candidate slots with wrap counts `A = ⌊aM/p⌋`, `B = ⌊(p − M)a/p⌋`, `C = ⌊M(p − a)/p⌋`,
`D = ⌊(p − M)(p − a)/p⌋`, the quotients of the division algorithm. Then the reflection identity four ways,
`A + B + 1 = a`, `A + C + 1 = M`, `C + D + 1 = p − a`, `B + D + 1 = p − M`; `aM = pA + k` exactly; and the multiplicity
`μ = mu A B C D` of the node satisfies `μ = 3` exactly when `k` is even, `μ ∈ {1, 3}` (so no node is missed), and on an
odd row the single match is direct (`A` even or `B` odd, parameter `a`) exactly when the shell `a` is odd. -/
theorem covering_parity {p a k M A B C D : Nat} (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1)
    (ha0 : 0 < a) (ha : a < p) (_hk0 : 0 < k) (hk : k < p) (hM0 : 0 < M) (hM : M < p)
    (hA : a * M = p * A + k)
    (hB : (p - M) * a = p * B + ((p - M) * a) % p)
    (hC : M * (p - a) = p * C + (M * (p - a)) % p)
    (hD : (p - M) * (p - a) = p * D + ((p - M) * (p - a)) % p) :
    (A + B + 1 = a ∧ A + C + 1 = M ∧ C + D + 1 = p - a ∧ B + D + 1 = p - M) ∧
    (mu A B C D = 3 ↔ k % 2 = 0) ∧ (mu A B C D = 1 ∨ mu A B C D = 3) ∧
    (k % 2 = 1 → (a % 2 = 1 ↔ (A % 2 = 0 ∨ B % 2 = 1))) := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hpa0 : 0 < p - a := FRC.Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact Nat.succ_le_of_lt ha)
  have hpa : p - a < p := Nat.sub_lt hp0 ha0
  have hpM0 : 0 < p - M := FRC.Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact Nat.succ_le_of_lt hM)
  have hpM : p - M < p := Nat.sub_lt hp0 hM0
  -- `A` is the quotient of `aM`: `aM mod p = k`
  have hA' : a * M = p * A + (a * M) % p := by rw [FRC.Nat.mod_unique hk hA]; exact hA
  have hMa : M * a = p * A + (M * a) % p := by rw [Nat.mul_comm M a]; exact hA'
  have hB' : (p - M) * a = p * B + ((p - M) * a) % p := hB
  have hCb : (p - a) * M = p * C + ((p - a) * M) % p := by rw [Nat.mul_comm (p - a) M]; exact hC
  have hDb : (p - a) * (p - M) = p * D + ((p - a) * (p - M)) % p := by
    rw [Nat.mul_comm (p - a) (p - M)]; exact hD
  have haM : a * (p - M) = p * B + (a * (p - M)) % p := by rw [Nat.mul_comm a (p - M)]; exact hB'
  have hMpa : M * (p - a) = p * C + (M * (p - a)) % p := hC
  have i1 : A + B + 1 = a := reflection_identity hp hM0 hM ha0 ha hMa hB'
  have i2 : A + C + 1 = M := reflection_identity hp ha0 ha hM0 hM hA' hCb
  have i3 : C + D + 1 = p - a := reflection_identity hp hM0 hM hpa0 hpa hMpa hD
  have i4 : B + D + 1 = p - M := reflection_identity hp ha0 ha hpM0 hpM haM hDb
  refine ⟨⟨i1, i2, i3, i4⟩, ?_⟩
  -- the parities: every relation read modulo `2`
  have two : 0 < 2 := by decide
  have r1 : (A % 2 + k % 2) % 2 = (a % 2 * (M % 2)) % 2 := by
    have e : (a * M) % 2 = (p * A + k) % 2 := by rw [hA]
    rw [FRC.Nat.mul_mod a M 2 two, FRC.Nat.add_mod (p * A) k 2 two, FRC.Nat.mul_mod p A 2 two, hodd, Nat.one_mul,
      FRC.Nat.mod_mod A 2 two] at e
    exact e.symm
  have r2 : (A % 2 + B % 2 + 1) % 2 = a % 2 := by
    rw [← i1, FRC.Nat.add_mod (A + B) 1 2 two, FRC.Nat.add_mod A B 2 two, FRC.Nat.mod_add_mod _ _ 2 two]
  have r3 : (A % 2 + C % 2 + 1) % 2 = M % 2 := by
    rw [← i2, FRC.Nat.add_mod (A + C) 1 2 two, FRC.Nat.add_mod A C 2 two, FRC.Nat.mod_add_mod _ _ 2 two]
  have r4 : (C % 2 + D % 2 + 1) % 2 = (1 + a % 2) % 2 := by
    have e : ((p - a) % 2 + a % 2) % 2 = 1 := by
      rw [← FRC.Nat.add_mod (p - a) a 2 two, FRC.Nat.sub_add_cancel (Nat.le_of_lt ha)]; exact hodd
    rw [← odd_sum_residue _ (FRC.Nat.mod_lt' (p - a) two) _ (FRC.Nat.mod_lt' a two) e, ← i3,
      FRC.Nat.add_mod (C + D) 1 2 two, FRC.Nat.add_mod C D 2 two, FRC.Nat.mod_add_mod _ _ 2 two]
  have t := parity_table (a % 2) (FRC.Nat.mod_lt' a two) (M % 2) (FRC.Nat.mod_lt' M two) (A % 2)
    (FRC.Nat.mod_lt' A two) (B % 2) (FRC.Nat.mod_lt' B two) (C % 2) (FRC.Nat.mod_lt' C two) (D % 2)
    (FRC.Nat.mod_lt' D two) (k % 2) (FRC.Nat.mod_lt' k two) r1 r2 r3 r4
  rw [mu_mod]
  exact t

/-! ## The instance (13, 233): the recurrence data, the flow stations and the two faces, decided by the kernel
(cited by 7-spacetime; 38-s13 states these values as numerical rows, checked in python) -/

/-- 7:A25 — the recurrence data at the instance: `696 = lcm(12, 232) = 58·12 = 3·232` is the least common
return, `1392 = 2·696` the spinor recurrence; the joint cycle's `ℓ = 87 = 3·29`: at `4ℓ = 348` the shell is home
(`348 ≡ 0 mod 12`) and the Carrier reads the half (`348 ≡ 116 mod 232`, `78³⁴⁸ = −1`), at `8ℓ = 696` both are home. -/
theorem recurrence :
    (696 : Nat) % 12 = 0 ∧ (696 : Nat) % 232 = 0 ∧ (696 : Nat) = 58 * 12 ∧ (696 : Nat) = 3 * 232 ∧
    (1392 : Nat) = 2 * 696 ∧ (∀ n, n < 696 → 0 < n → n % 12 = 0 → n % 232 ≠ 0) ∧
    (87 : Nat) = 3 * 29 ∧ (87 : Nat) = (2 * 1 + 1) * (2 * 14 + 1) ∧ (87 : Nat) = (2 * 14 + 1) * (2 * 1 + 1) ∧
    (4 * 87 : Nat) % 12 = 0 ∧ (4 * 87 : Nat) % 232 = 116 ∧ (2 : Shell 13) ^ 348 = 1 ∧ (78 : Shell 233) ^ 348 = -1 ∧
    (2 : Shell 13) ^ 696 = 1 ∧ (78 : Shell 233) ^ 696 = 1 := by decide +kernel

/-- 7:A26 — the flow law as tick counts on `C₂₃₂` (`tick`): row `k` is home at `b_C = k` and at its
parity image (`116`) at `b_C = 116 + k`, for every row; the count returns the row at every clock state. -/
theorem flow_stations :
    (∀ k, k < 232 → tick 232 k k = 0 ∧ tick 232 k (116 + k) = 116) ∧
    (∀ b, b < 232 → ∀ k, k < 13 → (tick 232 k b + b) % 232 = k) ∧ (116 : Nat) = 232 / 2 := by
  decide +kernel

/-- 7:A24 — the two faces at the instance: the angular face `12/232 = 3/58 = κ/S`, the temporal face
`12/464 = 3/116 = κ/(2S)`, their ratio `2`; the per-chronon rate `1/232` at `(13, 233)` and at `(5, 233)`. -/
theorem two_faces :
    (12 : Nat) * 58 = 3 * 232 ∧ (12 : Nat) * 116 = 3 * 464 ∧ (3 : Nat) * 116 = 2 * (3 * 58) ∧
    (3 : Nat) * (4 * 58) = 58 * (13 - 1) ∧ (1 : Nat) * (4 * 58) = 58 * (5 - 1) ∧ (4 : Nat) * 58 = 233 - 1 ∧
    (3 : Nat) * 58 = 174 := by decide +kernel

/-! ## The revision of 20 December 2026: 38:A2 (the unit tower), 38:A12, 38:A13, 38:C1, 38:C4, 38:D3, 38:P2 -/

section Revision
variable {p : Nat} [Pos p]

/-- 38:A2 (p38002) — the unit tower: `(a, b) = (1, 1)` solves `4a ≡ κb + 1 (mod 4κ)` exactly when `κ = 3`. -/
theorem tower_unit (κ : Nat) (hκ : 0 < κ) : 4 * 1 % (4 * κ) = (κ * 1 + 1) % (4 * κ) ↔ κ = 3 := by
  match κ, hκ with
  | 1, _ => decide
  | 2, _ => decide
  | k + 3, _ =>
    have e : 4 * (k + 3) = 4 * k + 12 := Nat.mul_add 4 k 3
    have h1 : 4 * 1 < 4 * (k + 3) := by rw [e]; exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 12 (4 * k))
    have h2 : (k + 3) * 1 + 1 < 4 * (k + 3) := by
      rw [e, Nat.mul_one, Nat.add_assoc]
      exact Nat.add_lt_add_of_le_of_lt (Nat.le_mul_of_pos_left k (by decide : 0 < 4)) (by decide : 3 + 1 < 12)
    rw [FRC.Nat.mod_eq_of_lt h1, FRC.Nat.mod_eq_of_lt h2, Nat.mul_one, Nat.mul_one]
    constructor
    · intro h
      have h0 : 0 + 4 = k + 4 := h
      rw [FRC.Nat.add_right_cancel h0.symm]
    · intro h
      have hk : k = 0 := FRC.Nat.add_right_cancel (h.trans (Nat.zero_add 3).symm)
      rw [hk]

/-- 38:A12 (p38056) — **the quarter roots** on a prime shell `p = 4κ + 1` with a primitive drive `g`: `ρ = g^κ` has
`ρ² = −1` and `ρ⁴ = 1`; the square roots of `−1` are exactly `ρ` and `−ρ`; the pair is inverse, `ρ · (−ρ) = 1`, and sums
to `0`. -/
theorem quarter_roots (hp : FRC.Nat.isPrime p) {κ : Nat} {g : Shell p} (F : Frame p κ g) :
    g ^ κ * g ^ κ = -1 ∧ (g ^ κ) ^ 4 = 1 ∧ (∀ x : Shell p, x * x = -1 ↔ x = g ^ κ ∨ x = -(g ^ κ)) ∧
    g ^ κ * -(g ^ κ) = 1 ∧ g ^ κ + -(g ^ κ) = 0 := by
  have hq : g ^ κ * g ^ κ = -1 := by rw [← pow_add, ← Nat.two_mul]; exact F.half_period
  refine ⟨hq, F.quarter_turn_order.2, fun x => ⟨fun hx => Prime.sq_eq_sq hp (hx.trans hq.symm), fun hx => ?_⟩, ?_, ?_⟩
  · match hx with
    | .inl e => rw [e, hq]
    | .inr e => rw [e, neg_mul_neg, hq]
  · rw [← mul_neg, hq, neg_neg]
  · exact add_neg _

/-- Reduction of `κ` modulo `16`: `κ = 16q + r`, so the residues of `κ` modulo `2`, `4`, `8` and `16` are those of
`r = κ % 16`. -/
theorem mod_of_mod16 (κ d m : Nat) (hd : 0 < d) (hdm : 16 = d * m) : κ % d = κ % 16 % d := by
  obtain ⟨q, hq⟩ := FRC.Nat.mod_spec 16 (by decide) κ
  calc κ % d = (16 * q + κ % 16) % d := by rw [← hq]
    _ = (d * (m * q) + κ % 16) % d := by rw [hdm, FRC.Nat.mul_assoc]
    _ = κ % 16 % d := FRC.Nat.add_mul_mod_self_left _ _ _ hd

/-- The fold congruence's ring identity: `3κ(4q₁ + r) + 4(κq₂ + s) = 4κ(3q₁ + q₂) + (3κr + 4s)`. -/
theorem fold_reduce_id (κ q1 r q2 s : Nat) :
    3 * κ * (4 * q1 + r) + 4 * (κ * q2 + s) = 4 * κ * (3 * q1 + q2) + (3 * κ * r + 4 * s) := by
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
  have e1 : 3 * κ * (4 * q1) = 4 * κ * (3 * q1) := by
    rw [← FRC.Nat.mul_assoc, ← FRC.Nat.mul_assoc, Nat.mul_comm 3 κ, Nat.mul_comm 4 κ, FRC.Nat.mul_assoc κ 3 4,
      FRC.Nat.mul_assoc κ 4 3, Nat.mul_comm 3 4]
  have e2 : 4 * (κ * q2) = 4 * κ * q2 := (FRC.Nat.mul_assoc 4 κ q2).symm
  rw [e1, e2, Nat.add_assoc (4 * κ * (3 * q1)), Nat.add_assoc (4 * κ * (3 * q1)),
    Nat.add_left_comm (3 * κ * r) (4 * κ * q2)]

/-- The witnesses of the fold congruence reduce to `r < 4` and `s < κ`: `r = b mod 4`, `s = a mod κ`, since
`3κ · 4 ≡ 0` and `4κ ≡ 0 (mod 4κ)`. -/
theorem fold_bounded (κ a b : Nat) (hκ : 0 < κ) (h : (3 * κ * b + 4 * a) % (4 * κ) = 1) :
    ∃ r s : Nat, r < 4 ∧ s < κ ∧ (3 * κ * r + 4 * s) % (4 * κ) = 1 := by
  obtain ⟨q1, h1⟩ := FRC.Nat.mod_spec 4 (by decide) b
  obtain ⟨q2, h2⟩ := FRC.Nat.mod_spec κ hκ a
  refine ⟨b % 4, a % κ, Nat.mod_lt _ (by decide), Nat.mod_lt _ hκ, ?_⟩
  have e : 3 * κ * b + 4 * a = 4 * κ * (3 * q1 + q2) + (3 * κ * (b % 4) + 4 * (a % κ)) := by
    have := fold_reduce_id κ q1 (b % 4) q2 (a % κ)
    rw [← h1, ← h2] at this
    exact this
  rw [e, FRC.Nat.add_mul_mod_self_left _ _ _ (Nat.mul_pos (by decide) hκ)] at h
  exact h

/-- 38:A13 (p38057) — **the spinor dichotomy** on the naturals, for a Carrier capacity `S ≡ 2 (mod 4)`: `κ` odd ⇔
Bézout for `4` and `κ`, `4a = κb + 1` (the drive cycle `C_{4κ}` splits as `C₄ × C_κ`) ⇔ `v₂(4κ) = 2` (`4κ ≡ 4 mod 8`) ⇔ the spinor cycle
`C_{8κ}` has the `2`-part `C₈` of `C_{4S}` (`8κ ≡ 8` and `4S ≡ 8 mod 16`) ⇔ the fold congruence `3κr + 4s ≡ 1 (mod 4κ)`
is solvable, with witnesses `r < 4` and `s < κ` (`fold_bounded`). -/
theorem spinor_dichotomy (κ S : Nat) (hκ : 0 < κ) (hS : S % 4 = 2) :
    (κ % 2 = 1 ↔ ∃ a b : Nat, 4 * a = κ * b + 1) ∧ (κ % 2 = 1 ↔ 4 * κ % 8 = 4) ∧
    (κ % 2 = 1 ↔ 8 * κ % 16 = 8 ∧ 4 * S % 16 = 8) ∧
    (κ % 2 = 1 ↔ ∃ r s : Nat, r < 4 ∧ s < κ ∧ (3 * κ * r + 4 * s) % (4 * κ) = 1) := by
  have r2 : κ % 2 = κ % 16 % 2 := mod_of_mod16 κ 2 8 (by decide) rfl
  have split2 : κ % 2 = 1 ∨ κ % 2 = 0 :=
    (show ∀ r, r < 2 → r = 1 ∨ r = 0 by decide) _ (Nat.mod_lt κ (by decide))
  have even_form : κ % 2 = 0 → ∃ m, κ = 2 * m := fun he => by
    obtain ⟨m, hm⟩ := FRC.Nat.mod_spec 2 (by decide) κ
    exact ⟨m, by rw [he, Nat.add_zero] at hm; exact hm⟩
  have m8 : 4 * κ % 8 = 4 * (κ % 16) % 8 := by
    rw [FRC.Nat.mul_mod 4 κ 8 (by decide), mod_of_mod16 κ 8 2 (by decide) rfl, ← FRC.Nat.mul_mod 4 _ 8 (by decide)]
  have m16 : 8 * κ % 16 = 8 * (κ % 16) % 16 := by
    rw [FRC.Nat.mul_mod 8 κ 16 (by decide), ← FRC.Nat.mul_mod 8 _ 16 (by decide)]
  have hS16 : 4 * S % 16 = 8 := by
    obtain ⟨q, hq⟩ := FRC.Nat.mod_spec 4 (by decide) S
    rw [hq, hS, Nat.mul_add, ← FRC.Nat.mul_assoc]
    exact FRC.Nat.add_mul_mod_self_left 8 q 16 (by decide)
  have hr : κ % 16 < 16 := Nat.mod_lt κ (by decide)
  have fin : ∀ r, r < 16 → (r % 2 = 1 ↔ 4 * r % 8 = 4) ∧ (r % 2 = 1 ↔ 8 * r % 16 = 8) := by decide
  obtain ⟨f2, f3⟩ := fin _ hr
  refine ⟨⟨tower_solvable κ, fun ⟨a, b, hab⟩ => ?_⟩, by rw [r2, m8]; exact f2, ?_, ?_⟩
  · match split2 with
    | .inl h1 => exact h1
    | .inr he =>
      exfalso
      obtain ⟨m, hm⟩ := even_form he
      have l : 4 * a % 2 = 0 := by
        have : 4 * a = 2 * (2 * a) := by rw [← FRC.Nat.mul_assoc]
        rw [this]; exact FRC.Nat.add_mul_mod_self_left 0 _ 2 (by decide)
      have r' : (κ * b + 1) % 2 = 1 := by
        rw [hm, FRC.Nat.mul_assoc]; exact FRC.Nat.add_mul_mod_self_left 1 _ 2 (by decide)
      rw [hab, r'] at l
      exact absurd l (by decide)
  · rw [r2, m16, hS16]; exact ⟨fun h => ⟨f3.1 h, rfl⟩, fun h => f3.2 h.1⟩
  · constructor
    · intro hodd
      obtain ⟨a, b, hab⟩ := tower_solvable κ hodd
      refine fold_bounded κ a b hκ ?_
      have e : 3 * κ * b + 4 * a = 4 * κ * b + 1 := by
        rw [hab, ← Nat.add_assoc, FRC.Nat.mul_assoc 3 κ b, FRC.Nat.mul_assoc 4 κ b]
        show 3 * (κ * b) + κ * b + 1 = (3 + 1) * (κ * b) + 1
        rw [FRC.Nat.add_mul, Nat.one_mul]
      rw [e, FRC.Nat.add_mul_mod_self_left 1 b (4 * κ) (Nat.mul_pos (by decide) hκ)]
      exact FRC.Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 4) (Nat.le_mul_of_pos_right 4 hκ))
    · intro ⟨r, s, _, _, h⟩
      match split2 with
      | .inl h1 => exact h1
      | .inr he =>
        exfalso
        obtain ⟨m, hm⟩ := even_form he
        obtain ⟨q, hq⟩ := FRC.Nat.mod_spec (4 * κ) (Nat.mul_pos (by decide) hκ) (3 * κ * r + 4 * s)
        rw [h] at hq
        have hx : (3 * κ * r + 4 * s) % 2 = 0 := by
          have : 3 * κ * r + 4 * s = 2 * (3 * m * r + 2 * s) := by
            rw [hm, Nat.mul_left_comm 3 2 m, Nat.mul_add, FRC.Nat.mul_assoc 2 (3 * m) r, ← FRC.Nat.mul_assoc 2 2 s]
          rw [this]; exact FRC.Nat.add_mul_mod_self_left 0 _ 2 (by decide)
        have h4 : 4 * κ * q + 1 = 2 * (2 * κ * q) + 1 := by rw [← FRC.Nat.mul_assoc, ← FRC.Nat.mul_assoc]
        rw [hq, h4, FRC.Nat.add_mul_mod_self_left 1 _ 2 (by decide)] at hx
        exact absurd hx (by decide)

/-- 38:C1 (p38016) — **one retarded flow** on a hosted pair: the row of lookback `k` at the host's count `b` is turned by
`tick n k b ≡ k − b (mod n)` steps of the angle unit, so `tick + b ≡ k`, and at `b = 0` the flow is the static part `k`
alone. -/
theorem retarded_flow (n : Nat) (hn : 0 < n) (k b : Nat) : (tick n k b + b) % n = k % n ∧ tick n k 0 = k % n := by
  refine ⟨?_, ?_⟩
  · unfold tick
    obtain ⟨q, hq⟩ := FRC.Nat.mod_spec n hn b
    have hb : b % n ≤ n := Nat.le_of_lt (Nat.mod_lt b hn)
    have e : k + (n - b % n) + b = n * (q + 1) + k := by
      calc k + (n - b % n) + b = k + (n - b % n) + (n * q + b % n) := by rw [← hq]
        _ = k + (n * q + (n - b % n + b % n)) := by
          rw [Nat.add_assoc, Nat.add_comm (n * q) (b % n), ← Nat.add_assoc (n - b % n), Nat.add_comm (n - b % n + b % n)]
        _ = n * (q + 1) + k := by rw [FRC.Nat.sub_add_cancel hb, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [FRC.Nat.mod_add_mod _ _ _ hn, e, FRC.Nat.add_mul_mod_self_left _ _ _ hn]
  · unfold tick
    rw [FRC.Nat.zero_mod, Nat.sub_zero, Nat.add_comm]
    have h1 := FRC.Nat.add_mul_mod_self_left k 1 n hn
    rw [Nat.mul_one] at h1
    exact h1

/-- 38:C4, 38:B8 (p38019, p38059) — **the half-turn of the spinor clock** on a frame: with `η² = g`, `η^{p−1} = g^{2κ} = −1`, so the
spinor clock `⟨η⟩` of order `2(p − 1)` turns by `−1` at its half. -/
theorem spinor_half {κ : Nat} {g : Shell p} (F : Frame p κ g) : g ^ (2 * κ) = -1 ∧ (g ^ (2 * κ)) ^ 2 = 1 := by
  refine ⟨F.half_period, ?_⟩
  rw [F.half_period, pow_two, neg_mul_neg, one_mul]

/-- 38:D3 (p38027) — **the tower closes** on a frame: `κ` scale steps `g⁴` of four heights make `4κ = p − 1`, one drive
revolution, `(g⁴)^κ = 1`, and no earlier rung returns, `(g⁴)^j ≠ 1` for `0 < j < κ`. -/
theorem tower_closes {κ : Nat} {g : Shell p} (F : Frame p κ g) :
    (g ^ 4) ^ κ = 1 ∧ ∀ j, 0 < j → j < κ → (g ^ 4) ^ j ≠ 1 := by
  refine ⟨by rw [← pow_mul, ← F.n_eq]; exact F.pow_n, fun j hj hjk h => ?_⟩
  rw [← pow_mul] at h
  have h0 := F.mod_eq_zero_of_pow_eq_one h
  have hlt : 4 * j < 4 * κ := by
    rw [Nat.mul_comm 4 j, Nat.mul_comm 4 κ]; exact FRC.Nat.mul_lt_mul_of_lt_of_pos hjk (by decide)
  rw [F.n_eq, FRC.Nat.mod_eq_of_lt hlt] at h0
  match j, hj with
  | j' + 1, _ => exact FRC.Nat.succ_ne_zero (4 * j' + 3) (by rw [Nat.mul_add] at h0; exact h0)

/-- 38:P2 (p38055) — **registration on the past cone** on a frame: the cell `k` has the drive state `k · g^s` at
chronon `s`; the node of route `+1` and lookback `k` at `τ ≥ k` carries the label `k · g^{τ−k}`, the state at `τ − k`,
which `k` drive steps carry to the state at `τ`. -/
theorem past_cone_label {κ : Nat} {g : Shell p} (_F : Frame p κ g) (k τ : Nat) (hk : k ≤ τ) :
    ofNat k * g ^ (τ - k) * g ^ k = ofNat k * g ^ τ := by
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hk]

/-- 38:P2 (p38055) — **the periodic lift** of the past-cone label: for every lookback `k` and chronon `τ`, with the
exponent `τ − k` taken modulo `p − 1` (as the representative of `τ + (p − 1)k − k`), the label `k · g^{(τ−k) mod (p−1)}`
is carried by `k` drive steps to the state `k · g^τ`. -/
theorem past_cone_label_mod {κ : Nat} {g : Shell p} (F : Frame p κ g) (k τ : Nat) :
    ofNat k * g ^ ((τ + (p - 1) * k - k) % (p - 1)) * g ^ k = ofNat k * g ^ τ := by
  have h1 : 1 ≤ p - 1 := F.n_pos
  have hm : 1 * k ≤ (p - 1) * k := Nat.mul_le_mul_right k h1
  rw [Nat.one_mul] at hm
  have hk : k ≤ τ + (p - 1) * k := Nat.le_trans hm (Nat.le_add_left _ _)
  rw [← F.pow_mod, mul_assoc, ← pow_add, FRC.Nat.sub_add_cancel hk, pow_add, pow_mul, F.pow_n, one_pow, mul_one]

/-! ### The covering parity theorem, the steps of its proof (report 20261220-2, T55)

The proof in the paper: a slot `(m, t)` lands on row `k` exactly when `mt ≡ ±k (mod 2p)` (the tent fold, below
`tent_row_*`); modulo an odd `p` this is `mt ≡ ±k (mod p)` together with the parity of `k` (`crt_odd`); of the four
candidates `{M, p − M} × {a, p − a}` exactly one product is odd (`four_products_one_odd`). -/

/-- 38:D12 — the tent fold, even sheet: a slot product `u = p·(2v) + r` (wrap count `2v`, remainder `r`) lands on the row
`r` with `u = 2p·v + r`, so `u ≡ row (mod 2p)`. -/
theorem tent_row_even {p u v r : Nat} (hu : u = p * (2 * v) + r) : u = 2 * p * v + r := by
  rw [hu, ← FRC.Nat.mul_assoc, Nat.mul_comm p 2]

/-- 38:D12 — the tent fold, odd sheet: a slot product `u = p·(2v + 1) + r` with `r < p` lands on the reflected row
`p − r`, and `u + (p − r) = 2p·(v + 1)`, so `u ≡ −row (mod 2p)`. -/
theorem tent_row_odd {p u v r : Nat} (hr : r < p) (hu : u = p * (2 * v + 1) + r) : u + (p - r) = 2 * p * (v + 1) := by
  subst hu
  rw [Nat.add_assoc, FRC.Nat.add_sub_of_le (Nat.le_of_lt hr), ← Nat.mul_succ, FRC.Nat.mul_assoc]
  show p * (2 * (v + 1)) = 2 * (p * (v + 1))
  exact FRC.Nat.mul_left_comm p 2 (v + 1)

/-- 38:D12 — the converse on the even sheet: if `u = p·w + r` with `r < p` and `u = 2p·j + k` with `k < p`, then the wrap
count is `w = 2j`, even, and the row is `r = k`. -/
theorem tent_row_of_plus {p u w r j k : Nat} (hr : r < p) (hu : u = p * w + r) (hk : k < p) (h : u = 2 * p * j + k) :
    w = 2 * j ∧ r = k := by
  have e : p * w + r = p * (2 * j) + k := by rw [← hu, h, Nat.mul_comm 2 p, FRC.Nat.mul_assoc]
  have hw : w = 2 * j := FRC.Nat.quot_unique hr hk e
  refine ⟨hw, ?_⟩
  rw [hw] at e; exact FRC.Nat.add_left_cancel e

/-- `p − (p − k) = k` for `k ≤ p`. -/
theorem sub_sub_self' {p k : Nat} (hk : k ≤ p) : p - (p - k) = k := by
  have e : p = (p - k) + k := (FRC.Nat.sub_add_cancel hk).symm
  conv => lhs; arg 1; rw [e]
  exact FRC.Nat.add_sub_cancel_left (p - k) k

/-- 38:D12 — the converse on the odd sheet: if `u = p·w + r` with `r < p` and `u + k = 2p·j` with `0 < k < p`, then the
wrap count `w` is odd and the reflected row is `p − r = k`. -/
theorem tent_row_of_minus {p u w r j k : Nat} (hr : r < p) (hu : u = p * w + r) (hk0 : 0 < k) (hk : k < p)
    (h : u + k = 2 * p * j) : w % 2 = 1 ∧ p - r = k := by
  have hp : 0 < p := FRC.Nat.pos_of_lt hk
  cases j with
  | zero => rw [Nat.mul_zero] at h; exact absurd (Nat.eq_zero_of_add_eq_zero_left h ▸ hk0) (Nat.lt_irrefl 0)
  | succ j =>
    have hpk : p - k < p := Nat.sub_lt hp hk0
    have e : u = p * (2 * j + 1) + (p - k) := by
      apply FRC.Nat.add_right_cancel (c := k)
      rw [h, Nat.add_assoc, FRC.Nat.sub_add_cancel (Nat.le_of_lt hk), ← Nat.mul_succ, FRC.Nat.mul_assoc]
      show 2 * (p * (j + 1)) = p * (2 * (j + 1))
      exact (FRC.Nat.mul_left_comm p 2 (j + 1)).symm
    have e2 : p * w + r = p * (2 * j + 1) + (p - k) := by rw [← hu]; exact e
    have hw : w = 2 * j + 1 := FRC.Nat.quot_unique hr hpk e2
    rw [hw] at e2
    have hrk : r = p - k := FRC.Nat.add_left_cancel e2
    refine ⟨?_, ?_⟩
    · rw [hw]; exact FRC.Nat.mod_unique (by decide) rfl
    · rw [hrk]; exact sub_sub_self' (Nat.le_of_lt hk)

/-- A residue mod 2 is not its own successor. -/
theorem succ_mod_two_ne : ∀ K, K < 2 → (K + 1) % 2 ≠ K := by decide

/-- 38:D12 — the step modulo `2p`: for an odd `p` and `k < p`, a number congruent to `k` modulo `p` and of the parity of `k`
is congruent to `k` modulo `2p`. -/
theorem crt_odd {p x k : Nat} (hodd : p % 2 = 1) (hk : k < p) (h1 : x % p = k) (h2 : x % 2 = k % 2) :
    x % (2 * p) = k := by
  have hp : 0 < p := FRC.Nat.pos_of_lt hk
  have two : 0 < 2 := by decide
  have h2p : 0 < 2 * p := Nat.mul_pos two hp
  obtain ⟨q, hx⟩ := FRC.Nat.mod_spec (2 * p) h2p x
  have hs := Nat.mod_lt x h2p
  generalize x % (2 * p) = s at hx hs ⊢
  subst hx
  have hsp : s % p = k := by
    rw [← h1, Nat.mul_comm 2 p, FRC.Nat.mul_assoc, FRC.Nat.add_mul_mod_self_left]; exact hp
  have hs2 : s % 2 = k % 2 := by
    rw [← h2, FRC.Nat.mul_assoc, FRC.Nat.add_mul_mod_self_left]; exact two
  cases Nat.lt_or_ge s p with
  | inl hlt => rw [FRC.Nat.mod_eq_of_lt hlt] at hsp; exact hsp
  | inr hge =>
    have hlt : s - p < p := FRC.Nat.sub_lt_of_lt_add (by rw [Nat.two_mul] at hs; exact hs) hge
    rw [FRC.Nat.mod_eq_sub_mod hp hge, FRC.Nat.mod_eq_of_lt hlt] at hsp
    have e : s = k + p := by rw [← hsp, FRC.Nat.sub_add_cancel hge]
    rw [e, FRC.Nat.add_mod k p 2 two, hodd] at hs2
    exact absurd hs2 (succ_mod_two_ne (k % 2) (FRC.Nat.mod_lt' k two))

/-- The four products of residues: with `(A + A') % 2 = 1` and `(B + B') % 2 = 1`, exactly one of `AB, AB', A'B, A'B'` is
odd, decided by the kernel on the sixteen cases. -/
theorem four_residue_products : ∀ A, A < 2 → ∀ A', A' < 2 → ∀ B, B < 2 → ∀ B', B' < 2 →
    (A + A') % 2 = 1 → (B + B') % 2 = 1 → (A * B) % 2 + (A * B') % 2 + (A' * B) % 2 + (A' * B') % 2 = 1 := by
  decide

/-- 38:D12 — **the parity count**: for an odd `p`, `M ≤ p` and `a ≤ p`, exactly one of the four products
`Ma, M(p − a), (p − M)a, (p − M)(p − a)` is odd. -/
theorem four_products_one_odd {p M a : Nat} (hodd : p % 2 = 1) (hM : M ≤ p) (ha : a ≤ p) :
    (M * a) % 2 + (M * (p - a)) % 2 + ((p - M) * a) % 2 + ((p - M) * (p - a)) % 2 = 1 := by
  have two : 0 < 2 := by decide
  have eM : (M % 2 + (p - M) % 2) % 2 = 1 := by
    rw [← FRC.Nat.add_mod M (p - M) 2 two, FRC.Nat.add_sub_of_le hM]; exact hodd
  have ea : (a % 2 + (p - a) % 2) % 2 = 1 := by
    rw [← FRC.Nat.add_mod a (p - a) 2 two, FRC.Nat.add_sub_of_le ha]; exact hodd
  rw [FRC.Nat.mul_mod M a 2 two, FRC.Nat.mul_mod M (p - a) 2 two, FRC.Nat.mul_mod (p - M) a 2 two,
    FRC.Nat.mul_mod (p - M) (p - a) 2 two]
  exact four_residue_products _ (FRC.Nat.mod_lt' M two) _ (FRC.Nat.mod_lt' (p - M) two) _ (FRC.Nat.mod_lt' a two) _
    (FRC.Nat.mod_lt' (p - a) two) eM ea

end Revision

end FRC.Pair
