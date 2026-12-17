import FrcCore.Theme.Field

/-!
# FrcCore.Theme.Kurepa — Kurepa's statement on every cardinality (24-kurepa)

The left factorial `K N = Σ_{k<N} k!` counts the permutations on the systems of fewer than `N` states. Divisibility is
written in the mod form of `FRC.Nat`. The range (24:C4): a prime divides both `K N` and `N!` exactly when it is at most `N`
and divides its own left factorial, so Kurepa's statement holds on an initial interval. The cycles (24:C5): Kurepa's
statement at `N` is the statement that no odd prime splits the walk of any system of at most `N` states. The walks (24:C6):
a count is prime exactly when it shares no factor with the permutations of any one of its parts. The largest coherent structure (24:G2): a coherent count
with no coherent count above it is the largest prime below the first failure. The condition (24:G3): a count is the
largest coherent count exactly when it is coherent and its next prime divides its own left factorial, and at most one
count satisfies the condition. No axioms.
-/

namespace FRC

namespace Kurepa

open FRC.Nat (isPrime)

/-- `n!`, the number of permutations on a system of `n` states. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Kurepa's left factorial `K N = Σ_{k<N} k!`, the number of permutations on the parts of a system of `N` states. -/
def K : Nat → Nat
  | 0 => 0
  | n + 1 => K n + fact n

theorem le_of_mod_zero {m q : Nat} (hm : 0 < m) (h : m % q = 0) : q ≤ m :=
  match Nat.lt_or_ge m q with
  | .inl hlt => absurd ((FRC.Nat.mod_eq_of_lt hlt).symm.trans h) (Nat.ne_of_gt hm)
  | .inr hge => hge

/-- 24:C2: A system of at least `q` states admits a cycle of `q` states: `q` divides `k!` for `k ≥ q`. -/
theorem fact_mod {q : Nat} (hq : 0 < q) : ∀ k, q ≤ k → fact k % q = 0
  | 0, h => absurd hq (Nat.not_lt.mpr h)
  | k + 1, h =>
    match Nat.decEq q (k + 1) with
    | .isTrue he => by
      show ((k + 1) * fact k) % q = 0
      rw [← he]
      exact FRC.Nat.mul_mod_eq_zero_left hq (FRC.Nat.mod_self q hq)
    | .isFalse hne => by
      have hk : q ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hne)
      show ((k + 1) * fact k) % q = 0
      rw [Nat.mul_comm]
      exact FRC.Nat.mul_mod_eq_zero_left hq (fact_mod hq k hk)

theorem K_mod_add {q : Nat} (hq : 0 < q) : ∀ n, K (q + n) % q = K q % q
  | 0 => rfl
  | n + 1 => by
    show (K (q + n) + fact (q + n)) % q = K q % q
    rw [FRC.Nat.add_mod _ _ _ hq, fact_mod hq (q + n) (Nat.le_add_right q n), Nat.add_zero,
      FRC.Nat.mod_mod _ _ hq]
    exact K_mod_add hq n

/-- 24:C2: The left factorial of a larger system has the residue of `K q` modulo `q`. -/
theorem K_mod {q N : Nat} (hq : 0 < q) (h : q ≤ N) : K N % q = K q % q := by
  have e : q + (N - q) = N := FRC.Nat.add_sub_of_le h
  rw [← e]
  exact K_mod_add hq (N - q)

theorem prime_pos {q : Nat} (hq : isPrime q) : 0 < q := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hq.1

/-- A prime that divides `k!` is at most `k`. -/
theorem prime_fact {q : Nat} (hq : isPrime q) : ∀ k, fact k % q = 0 → q ≤ k
  | 0, h => by
    have h1 : (1 : Nat) % q = 1 := FRC.Nat.mod_eq_of_lt hq.1
    exact absurd (h1.symm.trans h) (Nat.succ_ne_zero 0)
  | k + 1, h =>
    match FRC.Nat.prime_mul_mod hq (show ((k + 1) * fact k) % q = 0 from h) with
    | .inl h1 => le_of_mod_zero (Nat.zero_lt_succ k) h1
    | .inr h2 => Nat.le_succ_of_le (prime_fact hq k h2)

/-- **The range (24:C4).** A prime divides both `K N` and `N!` exactly when it is at most `N` and divides its own left
factorial. -/
theorem common_cycle {q N : Nat} (hq : isPrime q) :
    (K N % q = 0 ∧ fact N % q = 0) ↔ (q ≤ N ∧ K q % q = 0) :=
  ⟨fun ⟨hK, hF⟩ =>
      have hle : q ≤ N := prime_fact hq N hF
      ⟨hle, (K_mod (prime_pos hq) hle).symm.trans hK⟩,
   fun ⟨hle, hK⟩ => ⟨(K_mod (prime_pos hq) hle).trans hK, fact_mod (prime_pos hq) N hle⟩⟩

/-- Kurepa's statement at `N`, odd part: no odd prime up to `N` divides its own left factorial. -/
def KurepaAt (N : Nat) : Prop := ∀ q, isPrime q → 3 ≤ q → q ≤ N → K q % q ≠ 0

/-- 24:C5: Kurepa's statement at `N` says that `K N` and `N!` share no odd prime. -/
theorem kurepa_iff_common (N : Nat) :
    KurepaAt N ↔ ∀ q, isPrime q → 3 ≤ q → ¬ (K N % q = 0 ∧ fact N % q = 0) :=
  ⟨fun h q hq h3 hc => h q hq h3 ((common_cycle hq).mp hc).1 ((common_cycle hq).mp hc).2,
   fun h q hq h3 hle hK => h q hq h3 ((common_cycle hq).mpr ⟨hle, hK⟩)⟩

/-- **The range (24:C4), the interval.** Kurepa's statement passes to every smaller cardinality. -/
theorem kurepa_mono {M N : Nat} (h : M ≤ N) (hN : KurepaAt N) : KurepaAt M :=
  fun q hq h3 hle => hN q hq h3 (Nat.le_trans hle h)

/-- **The range (24:C4), the inheritance.** A failure at `q` is a failure at every `N ≥ q`. -/
theorem failure_inherited {q N : Nat} (hq : isPrime q) (h3 : 3 ≤ q) (hK : K q % q = 0) (hle : q ≤ N) :
    ¬ KurepaAt N ∧ K N % q = 0 ∧ fact N % q = 0 :=
  ⟨fun h => h q hq h3 hle hK, (common_cycle hq).mpr ⟨hle, hK⟩⟩

/-- **The cycles (24:C5), the odd part.** Kurepa's statement at `N` holds exactly when on every system of `m ≤ N` states no odd
prime divides both `m` and `K m`: no odd cycle splits the walk with the step `K m`. -/
theorem kurepa_iff_systems (N : Nat) :
    KurepaAt N ↔ ∀ m, 0 < m → m ≤ N → ∀ q, isPrime q → 3 ≤ q → m % q = 0 → K m % q ≠ 0 :=
  ⟨fun h m hm hmN q hq h3 hd hK =>
      have hqm : q ≤ m := le_of_mod_zero hm hd
      h q hq h3 (Nat.le_trans hqm hmN) ((K_mod (prime_pos hq) hqm).symm.trans hK),
   fun h q hq h3 hle => h q (prime_pos hq) hle q hq h3 (FRC.Nat.mod_self q (prime_pos hq))⟩

/-- 24:C3, 24:C5, the parity: `K N ≡ 2 (mod 4)` from `N = 4` on, so `K N / 2` is odd. -/
theorem K_mod_four : ∀ n, K (n + 4) % 4 = 2
  | 0 => rfl
  | n + 1 => by
    show (K (n + 4) + fact (n + 4)) % 4 = 2
    rw [FRC.Nat.add_mod _ _ _ (Nat.zero_lt_succ 3), fact_mod (Nat.zero_lt_succ 3) (n + 4) (Nat.le_add_left 4 n),
      Nat.add_zero, FRC.Nat.mod_mod _ _ (Nat.zero_lt_succ 3)]
    exact K_mod_four n

/-- **The walks (24:C6), one part at a time.** A count is prime exactly when it shares no factor with the permutations of any one
of its parts: every walk with a step `k!`, `k < N`, is one cycle. -/
theorem prime_iff_parts {N : Nat} (hN : 2 ≤ N) :
    isPrime N ↔ ∀ k, k < N → ∀ d, 2 ≤ d → N % d = 0 → fact k % d ≠ 0 :=
  have hN0 : 0 < N := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hN
  ⟨fun hp k hk d hd hNd hF =>
      match Nat.lt_or_ge d N with
      | .inl hlt => hp.2 d hlt hd hNd
      | .inr hge =>
        have hdN : d = N := Nat.le_antisymm (le_of_mod_zero hN0 hNd) hge
        absurd (prime_fact hp k (hdN ▸ hF)) (Nat.not_le.mpr hk),
   fun h => ⟨hN, fun d hdN hd hNd =>
      h (N - 1) (Nat.sub_lt hN0 (Nat.zero_lt_succ 0)) d hd hNd
        (fact_mod (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd) (N - 1) (Nat.le_sub_one_of_lt hdN))⟩⟩

/-- **The walks (24:C6), all parts together.** On a prime count the walk with the step `K N` shares a factor with the count
exactly when the count divides `K N`. -/
theorem prime_walk {N : Nat} (hp : isPrime N) :
    (∀ d, 2 ≤ d → N % d = 0 → K N % d ≠ 0) ↔ K N % N ≠ 0 :=
  ⟨fun h => h N hp.1 (FRC.Nat.mod_self N (prime_pos hp)),
   fun h d hd hNd hK =>
      match Nat.lt_or_ge d N with
      | .inl hlt => hp.2 d hlt hd hNd
      | .inr hge => h ((Nat.le_antisymm (le_of_mod_zero (prime_pos hp) hNd) hge) ▸ hK)⟩

/-- 24:C11: a system of at least three states is coherent exactly when its cardinality is prime and Kurepa's statement
holds at it. Coherence, 24:B4, is defined by reversible rescalings, `CoherentRev`; `coherent_reversible_iff` states the
equivalence, through the form by units of frames, `CoherentUnits`, and `coherent_iff_units`. -/
def Coherent (N : Nat) : Prop := 3 ≤ N ∧ isPrime N ∧ KurepaAt N

/-- A bounded search returns a least witness or none. -/
theorem least_or_none (F : Nat → Prop) (dec : ∀ d, Decidable (F d)) :
    ∀ n, (∀ d, d < n → ¬ F d) ∨ (∃ d, d < n ∧ F d ∧ ∀ e, e < d → ¬ F e)
  | 0 => .inl (fun d hd => absurd hd (Nat.not_lt_zero d))
  | n + 1 =>
    match least_or_none F dec n with
    | .inr ⟨d, hd, hF, hmin⟩ => .inr ⟨d, Nat.lt_succ_of_lt hd, hF, hmin⟩
    | .inl hnone =>
      match dec n with
      | .isTrue hF => .inr ⟨n, Nat.lt_succ_self n, hF, hnone⟩
      | .isFalse hF => .inl (fun d hd =>
          match Nat.decEq d n with
          | .isTrue he => he ▸ hF
          | .isFalse hne => hnone d (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hd) hne))

theorem mod_trans {n d q : Nat} (hq : 0 < q) (hd : 0 < d) (h1 : n % d = 0) (h2 : d % q = 0) : n % q = 0 :=
  match (FRC.Nat.dvd_iff_mod hd).mpr h1 with
  | ⟨c, hc⟩ => by rw [hc]; exact FRC.Nat.mul_mod_eq_zero_left hq h2

/-- Every count from 2 on has a prime factor, and the factor is at most the count. -/
theorem prime_factor : ∀ m n, n ≤ m → 2 ≤ n → ∃ q, q ≤ n ∧ isPrime q ∧ n % q = 0
  | 0, _, hm, h2 => absurd (Nat.le_trans h2 hm) (Nat.not_succ_le_zero 1)
  | m + 1, n, hm, h2 =>
    have hn0 : 0 < n := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) h2
    match least_or_none (fun d => 2 ≤ d ∧ n % d = 0) (fun _ => inferInstance) n with
    | .inl hnone => ⟨n, Nat.le_refl n, ⟨h2, fun d hd h2d hmod => hnone d hd ⟨h2d, hmod⟩⟩, FRC.Nat.mod_self n hn0⟩
    | .inr ⟨d, hd, ⟨h2d, hmod⟩, _⟩ =>
      have hd0 : 0 < d := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) h2d
      match prime_factor m d (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hd hm)) h2d with
      | ⟨q, hqd, hq, hdq⟩ => ⟨q, Nat.le_trans hqd (Nat.le_of_lt hd), hq, mod_trans (prime_pos hq) hd0 hmod hdq⟩

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.zero_lt_succ 0
  | n + 1 => Nat.mul_pos (Nat.zero_lt_succ n) (fact_pos n)

/-- 24:G2: Euclid's theorem in its bounded form: there is a prime above the count `N` and at most `N! + 1`. -/
theorem prime_above (N : Nat) : ∃ p, isPrime p ∧ N < p ∧ p ≤ fact N + 1 :=
  match prime_factor (fact N + 1) (fact N + 1) (Nat.le_refl _) (Nat.succ_le_succ (fact_pos N)) with
  | ⟨q, hqle, hq, hmod⟩ =>
    ⟨q, hq, (match Nat.lt_or_ge N q with
      | .inl h => h
      | .inr hge =>
        have h1 : (1 : Nat) % q = 0 :=
          FRC.Nat.mod_eq_zero_of_add (prime_pos hq) hmod (fact_mod (prime_pos hq) N hge)
        absurd ((FRC.Nat.mod_eq_of_lt hq.1).symm.trans h1) (Nat.succ_ne_zero 0)), hqle⟩

/-- **The largest coherent structure (24:G2, 24:P2, 24:P3), the arithmetic step.** A coherent count with no coherent count above it lies below a first failure
of Kurepa's statement, and it is the largest prime below that failure. The two hypotheses are statements (1) and (2) of
The largest coherent structure (24:G2), in the classical extrapolation (the reading 24:B8): the totality is
coherent (00:A3 and 00:A10, with the naming 24:B7), and no coherent count lies above it (the entropy bound 24:A8,
24:A10, row 24:G9). The conclusion is its statement (4). -/
theorem largest_coherent {Ω : Nat} (h1 : Coherent Ω) (h2 : ∀ N, Coherent N → N ≤ Ω) :
    ∃ ℓ, isPrime ℓ ∧ 3 ≤ ℓ ∧ K ℓ % ℓ = 0 ∧ Ω < ℓ ∧
      (∀ q, isPrime q → 3 ≤ q → K q % q = 0 → ℓ ≤ q) ∧ (∀ r, isPrime r → r < ℓ → r ≤ Ω) :=
  match prime_above Ω with
  | ⟨p, hp, hΩp, _⟩ =>
    match least_or_none (fun q => isPrime q ∧ 3 ≤ q ∧ K q % q = 0) (fun _ => inferInstance) (p + 1) with
    | .inl hnone =>
      absurd (h2 p ⟨Nat.le_trans h1.1 (Nat.le_of_lt hΩp), hp, fun q hq h3 hle hK => hnone q (Nat.lt_succ_of_le hle) ⟨hq, h3, hK⟩⟩)
        (Nat.not_le.mpr hΩp)
    | .inr ⟨ℓ, _, ⟨hℓp, hℓ3, hℓK⟩, hmin⟩ =>
      have hΩℓ : Ω < ℓ :=
        match Nat.lt_or_ge Ω ℓ with
        | .inl h => h
        | .inr hge => absurd hℓK (h1.2.2 ℓ hℓp hℓ3 hge)
      ⟨ℓ, hℓp, hℓ3, hℓK, hΩℓ,
        fun q hq h3 hK =>
          match Nat.lt_or_ge q ℓ with
          | .inl hlt => absurd ⟨hq, h3, hK⟩ (hmin q hlt)
          | .inr hge => hge,
        fun r hr hrℓ =>
          match Nat.lt_or_ge r 3 with
          | .inl hlt => Nat.le_trans (Nat.le_of_lt hlt) h1.1
          | .inr hge => h2 r ⟨hge, hr, fun q hq h3 hle hK => hmin q (Nat.lt_of_le_of_lt hle hrℓ) ⟨hq, h3, hK⟩⟩⟩

/-- 24:G2, a corollary: under its two hypotheses the coherent count does not divide its own left
factorial, and, in the classical extrapolation (24:B8), it is the largest prime cardinality below the first failure of
Kurepa's statement. -/
theorem largest_below_failure {Ω : Nat} (h1 : Coherent Ω) (h2 : ∀ N, Coherent N → N ≤ Ω) :
    K Ω % Ω ≠ 0 ∧ ∃ ℓ, isPrime ℓ ∧ 3 ≤ ℓ ∧ K ℓ % ℓ = 0 ∧
      (∀ q, isPrime q → 3 ≤ q → K q % q = 0 → ℓ ≤ q) ∧
      isPrime Ω ∧ Ω < ℓ ∧ (∀ r, isPrime r → r < ℓ → r ≤ Ω) :=
  ⟨h1.2.2 Ω h1.2.1 h1.1 (Nat.le_refl Ω),
    match largest_coherent h1 h2 with
    | ⟨ℓ, hℓp, hℓ3, hℓK, hΩℓ, hmin, hbelow⟩ => ⟨ℓ, hℓp, hℓ3, hℓK, hmin, h1.2.1, hΩℓ, hbelow⟩⟩

/-- 24:G3, 24:P3, the consequence of 24:G2: Under the same two hypotheses Kurepa's statement does not hold on every
cardinality. -/
theorem kurepa_fails {Ω : Nat} (h1 : Coherent Ω) (h2 : ∀ N, Coherent N → N ≤ Ω) : ¬ ∀ N, KurepaAt N :=
  fun hall =>
    match largest_coherent h1 h2 with
    | ⟨ℓ, hℓp, hℓ3, hℓK, _⟩ => hall ℓ ℓ hℓp hℓ3 (Nat.le_refl ℓ) hℓK

/-- 24:G3, the next prime above a count: `r` is prime, above `q`, and no prime lies strictly between them. -/
def NextPrime (q r : Nat) : Prop :=
  isPrime r ∧ q < r ∧ ∀ a, isPrime a → a < r → a ≤ q

/-- 24:G3, the condition of Corollary 7.5 on a count `q`: Kurepa's statement holds at `q` (it is coherent), and the
next prime above `q` divides its own left factorial. -/
def Passes (q : Nat) : Prop :=
  Coherent q ∧ ∃ r, NextPrime q r ∧ K r % r = 0

/-- 24:G3, Corollary 7.5: a count satisfies the condition exactly when it is coherent and no coherent count lies
above it. -/
theorem passes_iff_largest {q : Nat} :
    Passes q ↔ (Coherent q ∧ ∀ a, Coherent a → a ≤ q) := by
  constructor
  · intro h
    obtain ⟨hc, r, ⟨hr, hqr, hgap⟩, hz⟩ := h
    refine ⟨hc, ?_⟩
    intro a ha
    cases Nat.lt_or_ge a r with
    | inl hlt => exact hgap a ha.2.1 hlt
    | inr hge => exact absurd hz (ha.2.2 r hr (Nat.le_trans hc.1 (Nat.le_of_lt hqr)) hge)
  · intro h
    obtain ⟨r, hr, _, hK, hlt, _, hgap⟩ := largest_coherent h.1 h.2
    exact ⟨h.1, r, ⟨hr, hlt, hgap⟩, hK⟩

/-- 24:G3, Corollary 7.5: under the two hypotheses of 24:G2 a count satisfies the condition exactly when it is the
coherent count `Ω`. -/
theorem passes_iff_eq {Ω q : Nat} (h1 : Coherent Ω) (h2 : ∀ N, Coherent N → N ≤ Ω) : Passes q ↔ q = Ω :=
  ⟨fun h => Nat.le_antisymm (h2 q h.1) ((passes_iff_largest.mp h).2 Ω h1),
   fun h => h ▸ passes_iff_largest.mpr ⟨h1, h2⟩⟩

/-- 24:G3, Corollary 7.5: at most one count satisfies the condition. -/
theorem passes_unique {a b : Nat} (ha : Passes a) (hb : Passes b) : a = b :=
  Nat.le_antisymm ((passes_iff_largest.mp hb).2 a ha.1) ((passes_iff_largest.mp ha).2 b hb.1)

/-- 24:G3, Corollary 7.5: a coherent count does not divide its own left factorial. -/
theorem coherent_not_dvd {N : Nat} (h : Coherent N) : K N % N ≠ 0 :=
  h.2.2 N h.2.1 h.1 (Nat.le_refl N)

/-- 24:P1: a coherent count has Kurepa's statement at every count up to it, and no odd prime up to it divides its own
left factorial. An odd prime `q ≤ Ω` with `q ∣ K q` therefore refutes the coherence of `Ω`. -/
theorem statement_below_coherent {Ω : Nat} (h1 : Coherent Ω) :
    (∀ N, N ≤ Ω → KurepaAt N) ∧ ∀ q, isPrime q → 3 ≤ q → q ≤ Ω → K q % q ≠ 0 :=
  ⟨fun _ hle => kurepa_mono hle h1.2.2, h1.2.2⟩

theorem residue_six : ∀ r, r < 6 → r % 2 = 0 → r % 3 = 1 → r = 4 := by decide

/-- 24:P2, 24:A9, the class of the Carrier: for a count `S`, even, with `S ≡ 1 (mod 3)`, the count `4 S + 1` is
`17` modulo `24`; at the capacity of the Carrier this is `Ω ≡ 17 (mod 24)`. -/
theorem carrier_class {S : Nat} (h2 : S % 2 = 0) (h3 : S % 3 = 1) : (4 * S + 1) % 24 = 17 := by
  cases FRC.Nat.mod_spec 6 (by decide) S with
  | intro q hq =>
    have e2 : S % 2 = S % 6 % 2 := by
      have a : S = 2 * (3 * q) + S % 6 := by rw [← FRC.Nat.mul_assoc 2 3 q]; exact hq
      have b := FRC.Nat.add_mul_mod_self_left (S % 6) (3 * q) 2 (by decide)
      rw [← a] at b; exact b
    have e3 : S % 3 = S % 6 % 3 := by
      have a : S = 3 * (2 * q) + S % 6 := by rw [← FRC.Nat.mul_assoc 3 2 q]; exact hq
      have b := FRC.Nat.add_mul_mod_self_left (S % 6) (2 * q) 3 (by decide)
      rw [← a] at b; exact b
    have hr : S % 6 = 4 := residue_six (S % 6) (FRC.Nat.mod_lt' S (by decide)) (e2 ▸ h2) (e3 ▸ h3)
    rw [hr] at hq
    have e : 4 * S + 1 = 24 * q + 17 := by
      rw [hq, Nat.mul_add 4 (6 * q) 4, ← FRC.Nat.mul_assoc 4 6 q, Nat.add_assoc]
    rw [e, FRC.Nat.add_mul_mod_self_left 17 q 24 (by decide)]

/-- 24:G6, the statement that needs no hypothesis: let a class of counts have a member between each count `N` and a
bound `B N`, and let Kurepa's statement hold at every member of the class. Then Kurepa's statement holds at every count.
A statement that holds at every member and implies Kurepa's statement there therefore implies Kurepa's hypothesis. -/
theorem every_member_gives_hypothesis (C : Nat → Prop) (B : Nat → Nat)
    (hC : ∀ N, ∃ p, C p ∧ N < p ∧ p ≤ B N) (hall : ∀ p, C p → KurepaAt p) : ∀ N, KurepaAt N :=
  fun N =>
    match hC N with
    | ⟨p, hp, hNp, _⟩ => kurepa_mono (Nat.le_of_lt hNp) (hall p hp)

/-- 24:G6: under the two hypotheses of `largest_coherent`, let a class of counts have a member between each count `N`
and a bound `B N`. Then Kurepa's statement does not hold at every member of the class. A statement that holds at every
member therefore does not imply Kurepa's statement at that member. -/
theorem not_every_member {Ω : Nat} (h1 : Coherent Ω) (h2 : ∀ N, Coherent N → N ≤ Ω) (C : Nat → Prop) (B : Nat → Nat)
    (hC : ∀ N, ∃ p, C p ∧ N < p ∧ p ≤ B N) : ¬ ∀ p, C p → KurepaAt p :=
  fun hall => kurepa_fails h1 h2 (fun N =>
    match hC N with
    | ⟨p, hp, hNp, _⟩ => kurepa_mono (Nat.le_of_lt hNp) (hall p hp))

/-- 24:G6, the class of the primes: under the same hypotheses Kurepa's statement does not hold at every prime. -/
theorem not_every_prime {Ω : Nat} (h1 : Coherent Ω) (h2 : ∀ N, Coherent N → N ≤ Ω) :
    ¬ ∀ p, isPrime p → KurepaAt p :=
  not_every_member h1 h2 isPrime (fun N => fact N + 1) prime_above

/-- 24:G9, the arithmetic of the registered structures: a count `n` of the window of a Subject of `p` states,
`n² < p`, with `p² < Ω`, has `n⁴ < Ω`. A Subject registers structures of fewer than `Ω^(1/4)` states. -/
theorem registered_below_fourth_root {n p Ω : Nat} (h1 : n * n < p) (h2 : p * p < Ω) : (n * n) * (n * n) < Ω :=
  have e1 : (n * n) * (n * n) ≤ (n * n) * (n * n + 1) := Nat.mul_le_mul_left (n * n) (Nat.le_succ (n * n))
  have e2 : (n * n) * (n * n + 1) < (n * n + 1) * (n * n + 1) := by
    rw [Nat.succ_mul (n * n) (n * n + 1)]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos (n * n))
  have e3 : (n * n + 1) * (n * n + 1) ≤ p * p := Nat.mul_le_mul h1 h1
  Nat.lt_trans (Nat.lt_of_le_of_lt e1 (Nat.lt_of_lt_of_le e2 e3)) h2

end Kurepa

end FRC
