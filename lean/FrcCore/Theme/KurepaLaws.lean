import FrcCore.Theme.KurepaHalf

/-!
# FrcCore.Theme.KurepaLaws — Kurepa's statement as two cycles on the permutations (24-kurepa)

For `N ≥ 2`, Kurepa's statement at `N` holds exactly when every common divisor of `N!` and `K N` divides `2`, and
exactly when the walk with the step `K N` on the `N!` permutations falls into two cycles (24:C5, 24:C3). At a first failure
`ℓ` the common divisors of `ℓ!` and `K ℓ` are the divisors of `2 ℓ` (24:C4). No axioms.
-/

namespace FRC

namespace Kurepa

/-- 24:C3: from `N = 2` on, `4` does not divide both `N!` and `K N`. -/
theorem no_common_four : ∀ N, 2 ≤ N → fact N % 4 = 0 → K N % 4 = 0 → False
  | 0, h, _, _ => absurd h (by decide)
  | 1, h, _, _ => absurd h (by decide)
  | 2, _, hf, _ => absurd hf (by decide)
  | 3, _, hf, _ => absurd hf (by decide)
  | n + 4, _, _, hk => by
    rw [K_mod_four n] at hk
    exact absurd hk (by decide)

/-- Under Kurepa's statement at `N ≥ 2`, every common divisor of `N!` and `K N` divides `2`. -/
theorem common_divides_two {N : Nat} (hN : 2 ≤ N) (hK : KurepaAt N) {d : Nat} (hd : 0 < d)
    (hF : fact N % d = 0) (hKd : K N % d = 0) : 2 % d = 0 := by
  have hodd : ∀ q, FRC.Nat.isPrime q → d % q = 0 → q = 2 := fun q hq hdq => by
    cases Nat.lt_or_ge q 3 with
    | inl hlt => exact Nat.le_antisymm (Nat.le_of_lt_succ hlt) hq.1
    | inr hge =>
      exact ((kurepa_iff_common N).mp hK q hq hge
        ⟨mod_trans (prime_pos hq) hd hKd hdq, mod_trans (prime_pos hq) hd hF hdq⟩).elim
  cases Nat.lt_or_ge d 3 with
  | inl hlt =>
    cases d with
    | zero => exact absurd hd (Nat.lt_irrefl 0)
    | succ d1 =>
      cases d1 with
      | zero => rfl
      | succ d2 =>
        cases d2 with
        | zero => rfl
        | succ d3 => exact (Nat.lt_irrefl 3 (Nat.lt_of_le_of_lt (Nat.le_add_left 3 d3) hlt)).elim
  | inr hge =>
    exfalso
    obtain ⟨q, _, hq, hdq⟩ := prime_factor d d (Nat.le_refl d) (Nat.le_trans (Nat.le_succ 2) hge)
    have hq2 := hodd q hq hdq
    rw [hq2] at hdq
    obtain ⟨e, he⟩ := FRC.Nat.mod_spec 2 (Nat.zero_lt_succ 1) d
    rw [hdq, Nat.add_zero] at he
    have he2 : 2 ≤ e := by
      cases Nat.lt_or_ge e 2 with
      | inr h => exact h
      | inl h =>
        have hd2 : d ≤ 2 := by
          rw [he]; exact Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ h)
        exact absurd (Nat.le_trans hge hd2) (by decide)
    have he0 : 0 < e := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) he2
    have hde : d % e = 0 := by
      rw [he, Nat.mul_comm]; exact mul_self_mod e 2 he0
    obtain ⟨q', _, hq', heq'⟩ := prime_factor e e (Nat.le_refl e) he2
    have hq'2 := hodd q' hq' (mod_trans (prime_pos hq') he0 hde heq')
    rw [hq'2] at heq'
    obtain ⟨e', he'⟩ := FRC.Nat.mod_spec 2 (Nat.zero_lt_succ 1) e
    rw [heq', Nat.add_zero] at he'
    have h4 : d % 4 = 0 := by
      rw [he, he', ← FRC.Nat.mul_assoc]
      exact mul_self_mod 4 e' (Nat.zero_lt_succ 3)
    exact no_common_four N hN (mod_trans (Nat.zero_lt_succ 3) hd hF h4) (mod_trans (Nat.zero_lt_succ 3) hd hKd h4)

/-- 24:C3, 24:C5, 24:C8: for `N ≥ 2`, Kurepa's statement at `N` holds exactly when every common divisor of `N!` and
`K N` divides `2`. -/
theorem kurepa_iff_common_two {N : Nat} (hN : 2 ≤ N) :
    KurepaAt N ↔ ∀ d, 0 < d → fact N % d = 0 → K N % d = 0 → 2 % d = 0 :=
  ⟨fun hK _ hd hF hKd => common_divides_two hN hK hd hF hKd,
   fun h => (kurepa_iff_common N).mpr (fun q hq h3 hc => by
     have h2 := h q (prime_pos hq) hc.2 hc.1
     rw [FRC.Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) h3)] at h2
     exact absurd h2 (by decide))⟩

/-- 24:C5: for `N ≥ 2`, Kurepa's statement at `N` holds exactly when the walk with the step `K N` on the `N!`
permutations falls into two cycles: the least return time `k₀` satisfies `N! = 2 k₀`. -/
theorem kurepa_iff_two_cycles {N : Nat} (hN : 2 ≤ N) :
    KurepaAt N ↔ ∃ k₀, fact N = k₀ * 2 ∧ 0 < k₀ ∧ ∀ k, (k * K N) % fact N = 0 ↔ k % k₀ = 0 := by
  constructor
  · intro hK
    obtain ⟨k₀, a, hfa, h0, hret, hsa, huniv⟩ := walk_cycles (s := K N) (fact_pos N)
    have ha0 : 0 < a := by
      cases a with
      | zero => rw [Nat.mul_zero] at hfa; exact absurd hfa (Nat.ne_of_gt (fact_pos N))
      | succ a => exact Nat.zero_lt_succ a
    have hFa : fact N % a = 0 := by
      rw [hfa, Nat.mul_comm]; exact mul_self_mod a k₀ ha0
    have h2a : 2 % a = 0 := common_divides_two hN hK ha0 hFa hsa
    have ha2 : a % 2 = 0 := huniv 2 (Nat.zero_lt_succ 1) (fact_mod (Nat.zero_lt_succ 1) N hN) (K_even N hN)
    have e : a = 2 := Nat.le_antisymm (le_of_mod_zero (Nat.zero_lt_succ 1) h2a) (le_of_mod_zero ha0 ha2)
    rw [e] at hfa
    exact ⟨k₀, hfa, h0, hret⟩
  · intro hex
    obtain ⟨k₀, hf, h0, hret⟩ := hex
    apply (kurepa_iff_common_two hN).mpr
    intro d hd hF hKd
    obtain ⟨b, hb⟩ := FRC.Nat.mod_spec d hd (fact N)
    rw [hF, Nat.add_zero] at hb
    obtain ⟨t, ht⟩ := FRC.Nat.mod_spec d hd (K N)
    rw [hKd, Nat.add_zero] at ht
    have hbs : (b * K N) % fact N = 0 := by
      have e : b * K N = fact N * t := by
        rw [ht, hb, FRC.Nat.mul_left_comm b d t, ← FRC.Nat.mul_assoc d b t]
      rw [e]; exact mul_self_mod (fact N) t (fact_pos N)
    have hbk : b % k₀ = 0 := (hret b).mp hbs
    obtain ⟨c, hc⟩ := FRC.Nat.mod_spec k₀ h0 b
    rw [hbk, Nat.add_zero] at hc
    have h2 : 2 = d * c := by
      apply Nat.eq_of_mul_eq_mul_left h0
      rw [← hf, hb, hc, FRC.Nat.mul_left_comm]
    rw [h2]; exact mul_self_mod d c hd

/-- On an odd count `N ≥ 2`, the half `K N / 2` and `K N` share the same divisors with `N`. -/
theorem odd_half_coprime {N : Nat} (hN : 2 ≤ N) (hodd : N % 2 = 1) :
    (∀ d, 2 ≤ d → N % d = 0 → half (K N) % d ≠ 0) ↔ (∀ d, 2 ≤ d → N % d = 0 → K N % d ≠ 0) := by
  have hK := half_spec (K N) (K_even N hN)
  constructor
  · intro h d hd hNd hKd
    have hd0 : 0 < d := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd
    obtain ⟨q, _, hq, hdq⟩ := prime_factor d d (Nat.le_refl d) hd
    have hq0 := prime_pos hq
    have hNq : N % q = 0 := mod_trans hq0 hd0 hNd hdq
    have hKq : K N % q = 0 := mod_trans hq0 hd0 hKd hdq
    have h3 : 3 ≤ q := by
      cases Nat.lt_or_ge q 3 with
      | inr h => exact h
      | inl hlt =>
        have hq2 : q = 2 := Nat.le_antisymm (Nat.le_of_lt_succ hlt) hq.1
        rw [hq2, hodd] at hNq
        exact absurd hNq (by decide)
    have h2 : (2 * half (K N)) % q = 0 := by
      rw [← hK]; exact hKq
    cases FRC.Nat.prime_mul_mod hq h2 with
    | inl h' =>
      rw [FRC.Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) h3)] at h'
      exact absurd h' (by decide)
    | inr h' => exact h q hq.1 hNq h'
  · intro h d hd hNd hsd
    apply h d hd hNd
    rw [hK, Nat.mul_comm]
    exact FRC.Nat.mul_mod_eq_zero_left (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd) hsd

/-- 24:C6 (2): on an odd count `N ≥ 3` the walk generated by all the parts, with the step `K N / 2`, is a single
cycle exactly when `N` and `K N` share no divisor from `2` on. -/
theorem all_parts_walk {N : Nat} (hN : 2 ≤ N) (hodd : N % 2 = 1) :
    (∀ j, 0 < j → j < N → (j * half (K N)) % N ≠ 0) ↔ (∀ d, 2 ≤ d → N % d = 0 → K N % d ≠ 0) :=
  (walk_single_cycle (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hN)).trans (odd_half_coprime hN hodd)

/-! ### The divisor at the first failure (24:C4)

If Kurepa's statement fails at `ℓ` and holds at every smaller cardinality, then `ℓ` is an odd prime that divides
`K ℓ`, and the common divisors of `ℓ!` and `K ℓ` are exactly the divisors of `2 ℓ`: the greatest common divisor at
the first failure is `2 ℓ`. -/

theorem mod_two_of_ne_zero {x : Nat} (h : x % 2 ≠ 0) : x % 2 = 1 := by
  have hlt : x % 2 < 2 := Nat.mod_lt x (Nat.zero_lt_succ 1)
  generalize x % 2 = r at h hlt
  cases r with
  | zero => exact absurd rfl h
  | succ r =>
    cases r with
    | zero => rfl
    | succ r => exact (Nat.lt_irrefl 2 (Nat.lt_of_le_of_lt (Nat.le_add_left 2 r) hlt)).elim

/-- A count divisible by an odd count `ℓ` and by `2` is divisible by `2 ℓ`. -/
theorem two_mul_dvd {ℓ n : Nat} (hℓ : 0 < ℓ) (hodd : ℓ % 2 ≠ 0) (h1 : n % ℓ = 0) (h2 : n % 2 = 0) :
    n % (2 * ℓ) = 0 := by
  obtain ⟨t, ht⟩ := (FRC.Nat.dvd_iff_mod hℓ).mpr h1
  have ht2 : t % 2 = 0 := by
    cases Nat.decEq (t % 2) 0 with
    | isTrue h => exact h
    | isFalse h =>
      have e : n % 2 = 1 := by
        rw [ht, FRC.Nat.mul_mod ℓ t 2 (Nat.zero_lt_succ 1), mod_two_of_ne_zero hodd, mod_two_of_ne_zero h]
      rw [e] at h2
      exact absurd h2 (Nat.succ_ne_zero 0)
  obtain ⟨u, hu⟩ := (FRC.Nat.dvd_iff_mod (Nat.zero_lt_succ 1)).mpr ht2
  have e : n = 2 * ℓ * u := by
    rw [ht, hu, FRC.Nat.mul_left_comm ℓ 2 u, FRC.Nat.mul_assoc]
  rw [e]
  exact mul_self_mod (2 * ℓ) u (Nat.mul_pos (Nat.zero_lt_succ 1) hℓ)

/-- A count whose prime factors are all `2`, and which `4` does not divide, divides `2`. -/
theorem divides_two {d : Nat} (hd : 0 < d) (hodd : ∀ q, FRC.Nat.isPrime q → d % q = 0 → q = 2) (h4 : d % 4 ≠ 0) :
    2 % d = 0 := by
  cases Nat.lt_or_ge d 3 with
  | inl hlt =>
    cases d with
    | zero => exact absurd hd (Nat.lt_irrefl 0)
    | succ d1 =>
      cases d1 with
      | zero => rfl
      | succ d2 =>
        cases d2 with
        | zero => rfl
        | succ d3 => exact (Nat.lt_irrefl 3 (Nat.lt_of_le_of_lt (Nat.le_add_left 3 d3) hlt)).elim
  | inr hge =>
    exfalso
    obtain ⟨q, _, hq, hdq⟩ := prime_factor d d (Nat.le_refl d) (Nat.le_trans (Nat.le_succ 2) hge)
    have hq2 := hodd q hq hdq
    rw [hq2] at hdq
    obtain ⟨e, he⟩ := FRC.Nat.mod_spec 2 (Nat.zero_lt_succ 1) d
    rw [hdq, Nat.add_zero] at he
    have he2 : 2 ≤ e := by
      cases Nat.lt_or_ge e 2 with
      | inr h => exact h
      | inl h =>
        have hd2 : d ≤ 2 := by
          rw [he]; exact Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ h)
        exact absurd (Nat.le_trans hge hd2) (by decide)
    have he0 : 0 < e := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) he2
    have hde : d % e = 0 := by
      rw [he, Nat.mul_comm]; exact mul_self_mod e 2 he0
    obtain ⟨q', _, hq', heq'⟩ := prime_factor e e (Nat.le_refl e) he2
    have hq'2 := hodd q' hq' (mod_trans (prime_pos hq') he0 hde heq')
    rw [hq'2] at heq'
    obtain ⟨e', he'⟩ := FRC.Nat.mod_spec 2 (Nat.zero_lt_succ 1) e
    rw [heq', Nat.add_zero] at he'
    have h4' : d % 4 = 0 := by
      rw [he, he', ← FRC.Nat.mul_assoc]
      exact mul_self_mod 4 e' (Nat.zero_lt_succ 3)
    exact h4 h4'

/-- **The range (24:C4), the first failure.** If Kurepa's statement fails at `ℓ` and holds at every smaller
cardinality, then `ℓ` is an odd prime that divides `K ℓ`. -/
theorem first_failure_prime {ℓ : Nat} (hfail : ¬ KurepaAt ℓ) (hmin : ∀ M, M < ℓ → KurepaAt M) :
    FRC.Nat.isPrime ℓ ∧ 3 ≤ ℓ ∧ K ℓ % ℓ = 0 :=
  match (inferInstance : Decidable (FRC.Nat.isPrime ℓ ∧ 3 ≤ ℓ ∧ K ℓ % ℓ = 0)) with
  | .isTrue h => h
  | .isFalse hn => absurd (fun q hq h3 hle hK =>
      match Nat.lt_or_ge q ℓ with
      | .inl hlt => hmin q hlt q hq h3 (Nat.le_refl q) hK
      | .inr hge => by
        have e : q = ℓ := Nat.le_antisymm hle hge
        rw [e] at hq h3 hK
        exact hn ⟨hq, h3, hK⟩) hfail

/-- **The range (24:C4), the divisor at the first failure.** Let `ℓ` be an odd prime that divides `K ℓ`, with Kurepa's
statement at every smaller cardinality. A count divides both `ℓ!` and `K ℓ` exactly when it divides `2 ℓ`: the
greatest common divisor of `K ℓ` and `ℓ!` is `2 ℓ`. -/
theorem first_failure_divisor {ℓ : Nat} (hp : FRC.Nat.isPrime ℓ) (h3 : 3 ≤ ℓ) (hK : K ℓ % ℓ = 0)
    (hmin : ∀ M, M < ℓ → KurepaAt M) {d : Nat} (hd : 0 < d) :
    (fact ℓ % d = 0 ∧ K ℓ % d = 0) ↔ (2 * ℓ) % d = 0 := by
  have hℓ0 : 0 < ℓ := prime_pos hp
  have h2ℓ : 2 ≤ ℓ := hp.1
  have hoddℓ : ℓ % 2 ≠ 0 := hp.2 2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) h3) (Nat.le_refl 2)
  have h2ℓ0 : 0 < 2 * ℓ := Nat.mul_pos (Nat.zero_lt_succ 1) hℓ0
  have hF2 : fact ℓ % (2 * ℓ) = 0 :=
    two_mul_dvd hℓ0 hoddℓ (fact_mod hℓ0 ℓ (Nat.le_refl ℓ)) (fact_mod (Nat.zero_lt_succ 1) ℓ h2ℓ)
  have hK2 : K ℓ % (2 * ℓ) = 0 := two_mul_dvd hℓ0 hoddℓ hK (K_even ℓ h2ℓ)
  constructor
  · intro ⟨hF, hKd⟩
    have hprime : ∀ q, FRC.Nat.isPrime q → 3 ≤ q → d % q = 0 → q = ℓ := fun q hq h3q hdq => by
      have hc := (common_cycle hq).mp
        ⟨mod_trans (prime_pos hq) hd hKd hdq, mod_trans (prime_pos hq) hd hF hdq⟩
      cases Nat.lt_or_ge q ℓ with
      | inl hlt => exact (hmin q hlt q hq h3q (Nat.le_refl q) hc.2).elim
      | inr hge => exact Nat.le_antisymm hc.1 hge
    have hno4 : ∀ e, 0 < e → d % e = 0 → e % 4 ≠ 0 := fun e he hde h4 =>
      no_common_four ℓ h2ℓ
        (mod_trans (Nat.zero_lt_succ 3) hd hF (mod_trans (Nat.zero_lt_succ 3) he hde h4))
        (mod_trans (Nat.zero_lt_succ 3) hd hKd (mod_trans (Nat.zero_lt_succ 3) he hde h4))
    cases Nat.decEq (d % ℓ) 0 with
    | isFalse hnl =>
      have h2d : 2 % d = 0 := divides_two hd (fun q hq hdq => by
        cases Nat.lt_or_ge q 3 with
        | inl hlt => exact Nat.le_antisymm (Nat.le_of_lt_succ hlt) hq.1
        | inr hge =>
          have e := hprime q hq hge hdq
          rw [e] at hdq
          exact absurd hdq hnl) (hno4 d hd (FRC.Nat.mod_self d hd))
      exact mod_trans hd (Nat.zero_lt_succ 1) (mul_self_mod 2 ℓ (Nat.zero_lt_succ 1)) h2d
    | isTrue hl =>
      obtain ⟨e, he⟩ := (FRC.Nat.dvd_iff_mod hℓ0).mpr hl
      have he0 : 0 < e := by
        cases e with
        | zero => rw [Nat.mul_zero] at he; rw [he] at hd; exact absurd hd (Nat.lt_irrefl 0)
        | succ e => exact Nat.zero_lt_succ e
      have hde : d % e = 0 := by rw [he, Nat.mul_comm]; exact mul_self_mod e ℓ he0
      obtain ⟨m, hm⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, (FRC.Nat.sub_add_cancel hℓ0).symm⟩
      have hfl : fact ℓ = ℓ * fact m := by rw [hm]; rfl
      obtain ⟨c, hc⟩ := (FRC.Nat.dvd_iff_mod hd).mpr hF
      have hfm : fact m = e * c := by
        have h : ℓ * fact m + 0 = ℓ * (e * c) + 0 := by
          rw [Nat.add_zero, Nat.add_zero, ← hfl, hc, he, FRC.Nat.mul_assoc]
        exact FRC.Nat.quot_unique hℓ0 hℓ0 h
      have hFe : fact m % e = 0 := by rw [hfm]; exact mul_self_mod e c he0
      have h2e : 2 % e = 0 := divides_two he0 (fun q hq heq => by
        cases Nat.lt_or_ge q 3 with
        | inl hlt => exact Nat.le_antisymm (Nat.le_of_lt_succ hlt) hq.1
        | inr hge =>
          have e1 := hprime q hq hge (mod_trans (prime_pos hq) he0 hde heq)
          have hle := prime_fact hq m (mod_trans (prime_pos hq) he0 hFe heq)
          rw [e1, hm] at hle
          exact absurd hle (Nat.not_succ_le_self m)) (hno4 e he0 hde)
      obtain ⟨c', hc'⟩ := (FRC.Nat.dvd_iff_mod he0).mpr h2e
      have e3 : 2 * ℓ = ℓ * e * c' := by
        rw [hc', Nat.mul_comm (e * c') ℓ, FRC.Nat.mul_assoc]
      rw [e3, he]
      exact mul_self_mod (ℓ * e) c' (Nat.mul_pos hℓ0 he0)
  · intro h
    exact ⟨mod_trans hd h2ℓ0 hF2 h, mod_trans hd h2ℓ0 hK2 h⟩

end Kurepa

end FRC
