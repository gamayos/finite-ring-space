import FrcCore.Theme.KurepaVector

/-!
# FrcCore.Theme.KurepaMoments — the moments of the vector `f` on an odd prime shell (24-kurepa)

On an odd prime shell `p = q + 2`: the moment `Σ f(a) a^m` over the nonzero residues is `-(p - 1 - m)!` for
`0 < m < p - 1`, which is `(-1)^m` times the inverse of `m!` (24:E3 (ii)); the sum of the squares of `f` is `-1`
(24:E3 (i)); the left factorial is minus the sum of `(-1)^k / k!` over `1 ≤ k ≤ p - 2` (24:E3 (iv)); and on a shell
`4κ + 1` the left factorial satisfies `K (2 K(h) - K) = K(h)² + D(h)²` (24:E6). No axioms.
-/

namespace FRC

namespace Kurepa

variable {p : Nat} [Pos p]

/-- The sum of the `n`-th powers of the nonzero residues. -/
def PS (n : Nat) : Shell p := Shell.sumRange (fun j => (Shell.Prime.nonzero j : Shell p) ^ n) (p - 1)

/-- The `m`-th moment of the vector `f` over the nonzero residues. -/
def Mom (m : Nat) : Shell p :=
  Shell.sumRange (fun j => fS (Shell.Prime.nonzero j : Shell p) * (Shell.Prime.nonzero j : Shell p) ^ m) (p - 1)

omit [Pos p] in
theorem pred_eq {q : Nat} (hq : q + 2 = p) : p - 1 = q + 1 := by rw [← hq]; rfl

omit [Pos p] in
theorem two_lt {q : Nat} (hq : q + 2 = p) (hodd : p % 2 = 1) : 2 < p := by
  cases q with
  | zero =>
    have h : (0 + 2) % 2 = 1 := by rw [hq]; exact hodd
    exact absurd h (by decide)
  | succ q' =>
    rw [← hq]
    exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ q'))

theorem sum_three {q : Nat} (hq : q + 2 = p) (G : Nat → Shell p) :
    Shell.sumRange G p = G 0 + Shell.sumRange (fun l => G (l + 1)) q + G (q + 1) := by
  have e : Shell.sumRange G p = Shell.sumRange G (q + 1 + 1) := congrArg (Shell.sumRange G) hq.symm
  rw [e, Shell.sumRange_succ, Shell.sumRange_succ']

theorem fermat_nonzero {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) {j : Nat} (hj : j < p - 1) :
    (Shell.Prime.nonzero j : Shell p) ^ (q + 1) = 1 := by
  have h := Shell.Prime.fermat hp (Shell.Prime.nonzero_ne_zero hj)
  rw [pred_eq hq] at h
  exact h

theorem PS_top {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) : (PS (q + 1) : Shell p) = -1 :=
  pow_sum_of_one (fun _ hj => fermat_nonzero hq hp hj)

theorem PS_shift {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (n : Nat) :
    (PS (n + (q + 1)) : Shell p) = PS n := by
  have h : ∀ j, j < p - 1 → (Shell.Prime.nonzero j : Shell p) ^ (n + (q + 1)) = Shell.Prime.nonzero j ^ n :=
    fun j hj => by rw [Shell.pow_add, fermat_nonzero hq hp hj, Shell.mul_one]
  exact Shell.sum_congr (p - 1) h

theorem PS_low {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) {n : Nat} (h0 : 0 < n) (h1 : n < q + 1) :
    (PS n : Shell p) = 0 :=
  pow_sum_zero hp h0 (by rw [pred_eq hq]; exact h1)

/-- The power sum at `l + m` vanishes unless `l + m = p - 1`, for `l ≤ p - 1` and `0 < m < p - 1`. -/
theorem PS_two {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) {l m : Nat} (hl : l ≤ q + 1) (hm0 : 0 < m)
    (hm : m < q + 1) (hne : l + m ≠ q + 1) : (PS (l + m) : Shell p) = 0 := by
  cases Nat.lt_or_ge (l + m) (q + 1) with
  | inl h => exact PS_low hq hp (Nat.lt_of_lt_of_le hm0 (Nat.le_add_left m l)) h
  | inr h =>
    obtain ⟨r, hr⟩ := Nat.le.dest h
    have hr0 : 0 < r := by
      cases r with
      | zero => exact absurd hr.symm hne
      | succ r => exact Nat.zero_lt_succ r
    have hlt : q + 1 + r < q + 1 + (q + 1) := by
      rw [hr]; exact Nat.add_lt_add_of_le_of_lt hl hm
    have hr1 : r < q + 1 := Nat.lt_of_add_lt_add_left hlt
    rw [← hr, Nat.add_comm (q + 1) r, PS_shift hq hp r]
    exact PS_low hq hp hr0 hr1

/-- 24:E3 (ii): the moment `Σ f(a) a^m` is `-(p - 1 - m)!` for `0 < m < p - 1`. -/
theorem f_moment {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) {m : Nat} (hm0 : 0 < m) (hm : m < q + 1) :
    (Mom m : Shell p) = -factS (q + 1 - m) := by
  have hterm : ∀ j, j < p - 1 →
      fS (Shell.Prime.nonzero j : Shell p) * (Shell.Prime.nonzero j : Shell p) ^ m =
      Shell.sumRange (fun k => factS k * (Shell.Prime.nonzero j : Shell p) ^ (k + m)) p := fun j _ => by
    have hk : ∀ k, k < p → (factS k : Shell p) * (Shell.Prime.nonzero j : Shell p) ^ k *
        (Shell.Prime.nonzero j : Shell p) ^ m = factS k * (Shell.Prime.nonzero j : Shell p) ^ (k + m) :=
      fun k _ => by rw [Shell.mul_assoc, ← Shell.pow_add]
    show Shell.sumRange (fun k => factS k * (Shell.Prime.nonzero j : Shell p) ^ k) p *
      (Shell.Prime.nonzero j : Shell p) ^ m =
      Shell.sumRange (fun k => factS k * (Shell.Prime.nonzero j : Shell p) ^ (k + m)) p
    rw [← Shell.sum_mul_right]
    exact Shell.sum_congr p hk
  have hinner : ∀ k, k < p →
      Shell.sumRange (fun j => factS k * (Shell.Prime.nonzero j : Shell p) ^ (k + m)) (p - 1) =
      factS k * PS (k + m) :=
    fun k _ => Shell.sum_mul_left (fun j => (Shell.Prime.nonzero j : Shell p) ^ (k + m)) (factS k) (p - 1)
  have hk0 : q + 1 - m < p := by rw [← hq]; exact Nat.lt_succ_of_le (Nat.sub_le (q + 1) m)
  have hkm : q + 1 - m + m = q + 1 := FRC.Nat.sub_add_cancel (Nat.le_of_lt hm)
  have hzero : ∀ l, l < p → l ≠ q + 1 - m → (factS l : Shell p) * PS (l + m) = 0 := fun l hl hne => by
    have hl' : l < q + 2 := by rw [hq]; exact hl
    have hne' : l + m ≠ q + 1 := fun e => hne (by rw [← e]; exact (FRC.Nat.add_sub_cancel l m).symm)
    rw [PS_two hq hp (Nat.le_of_lt_succ hl') hm0 hm hne', Shell.mul_zero]
  show Shell.sumRange (fun j => fS (Shell.Prime.nonzero j : Shell p) * (Shell.Prime.nonzero j : Shell p) ^ m)
    (p - 1) = -factS (q + 1 - m)
  rw [Shell.sum_congr (p - 1) hterm, sum_swap, Shell.sum_congr p hinner, Shell.sum_eq_single hk0 hzero, hkm,
    PS_top hq hp, ← Shell.mul_neg, Shell.mul_one]

/-- 24:E3 (ii), in the inverse factorials: the moment is `(-1)^m c m`, with `c m` the inverse of `m!`. -/
theorem f_moment_coefficient {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1)
    (c : Nat → Shell p) (hc : ∀ j, j < p → factS j * c j = 1) {m : Nat} (hm0 : 0 < m) (hm : m < q + 1) :
    (Mom m : Shell p) = (-1) ^ m * c m := by
  rw [f_moment hq hp hm0 hm, inv_fact hq hp hodd c hc (FRC.Nat.add_sub_of_le (Nat.le_of_lt hm)),
    ← Shell.mul_assoc, ← Shell.mul_assoc, neg_one_pow_double, Shell.one_mul, Shell.neg_one_mul]

theorem Mom_zero {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) : (Mom 0 : Shell p) = 0 := by
  have h : ∀ j, j < p - 1 → fS (Shell.Prime.nonzero j : Shell p) * (Shell.Prime.nonzero j : Shell p) ^ 0 =
      fS (Shell.Prime.nonzero j : Shell p) := fun j _ => Shell.mul_one _
  exact (Shell.sum_congr (p - 1) h).trans (f_sum hq hp hodd)

theorem Mom_top {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) :
    (Mom (q + 1) : Shell p) = 0 := by
  have h : ∀ j, j < p - 1 → fS (Shell.Prime.nonzero j : Shell p) * (Shell.Prime.nonzero j : Shell p) ^ (q + 1) =
      fS (Shell.Prime.nonzero j : Shell p) := fun j hj => by rw [fermat_nonzero hq hp hj, Shell.mul_one]
  exact (Shell.sum_congr (p - 1) h).trans (f_sum hq hp hodd)

theorem neg_one_pow_q {q : Nat} (hq : q + 2 = p) (hodd : p % 2 = 1) : (-1 : Shell p) ^ q = -1 := by
  have h := neg_one_pow_odd (p := p) hodd
  have e : (-1 : Shell p) ^ p = (-1) ^ (q + 1 + 1) := congrArg (fun n => (-1 : Shell p) ^ n) hq.symm
  rw [e, Shell.pow_succ, Shell.pow_succ, Shell.mul_assoc, Shell.neg_mul_neg, Shell.one_mul, Shell.mul_one] at h
  exact h

/-- The alternating sum `Σ_{l<q} (-1)^l` is `1` on an odd prime shell `p = q + 2`. -/
theorem alternating_ones {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) :
    Shell.sumRange (fun l => (-1 : Shell p) ^ l) q = 1 := by
  have h2 : (-1 : Shell p) + -1 ≠ 0 := fun e => by
    have h := Shell.eq_neg_of_add_eq_zero e
    rw [Shell.neg_neg] at h
    exact Shell.Prime.neg_one_ne_one (two_lt hq hodd) h
  have g := Shell.geom_sum_mul (-1 : Shell p) q
  rw [neg_one_pow_q hq hodd] at g
  apply Shell.Prime.mul_left_cancel hp h2
  rw [Shell.mul_comm, g, Shell.mul_one]

/-- 24:E3 (i): the squares of `f` sum to `-1` over the nonzero residues of an odd prime shell. -/
theorem f_sum_squares {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) :
    Shell.sumRange (fun j => fS (Shell.Prime.nonzero j : Shell p) * fS (Shell.Prime.nonzero j : Shell p)) (p - 1)
      = -1 := by
  have hsq : ∀ j, j < p - 1 → fS (Shell.Prime.nonzero j : Shell p) * fS (Shell.Prime.nonzero j : Shell p) =
      Shell.sumRange (fun m => factS m * (fS (Shell.Prime.nonzero j : Shell p) *
        (Shell.Prime.nonzero j : Shell p) ^ m)) p := fun j _ => by
    have hcomm : ∀ m, m < p → fS (Shell.Prime.nonzero j : Shell p) *
        (factS m * (Shell.Prime.nonzero j : Shell p) ^ m) =
        factS m * (fS (Shell.Prime.nonzero j : Shell p) * (Shell.Prime.nonzero j : Shell p) ^ m) :=
      fun m _ => Shell.mul_left_comm _ _ _
    show fS (Shell.Prime.nonzero j : Shell p) *
      Shell.sumRange (fun m => factS m * (Shell.Prime.nonzero j : Shell p) ^ m) p =
      Shell.sumRange (fun m => factS m * (fS (Shell.Prime.nonzero j : Shell p) *
        (Shell.Prime.nonzero j : Shell p) ^ m)) p
    rw [← Shell.sum_mul_left]
    exact Shell.sum_congr p hcomm
  have hinner : ∀ m, m < p →
      Shell.sumRange (fun j => factS m * (fS (Shell.Prime.nonzero j : Shell p) *
        (Shell.Prime.nonzero j : Shell p) ^ m)) (p - 1) = factS m * Mom m :=
    fun m _ => Shell.sum_mul_left
      (fun j => fS (Shell.Prime.nonzero j : Shell p) * (Shell.Prime.nonzero j : Shell p) ^ m) (factS m) (p - 1)
  have hmid : ∀ l, l < q → (factS (l + 1) : Shell p) * Mom (l + 1) = -((-1 : Shell p) ^ l) := fun l hl => by
    rw [f_moment hq hp (Nat.zero_lt_succ l) (Nat.succ_lt_succ hl), ← Shell.mul_neg,
      wilson_reflection hq hp hodd (l + 1) (q + 1 - (l + 1))
        (FRC.Nat.add_sub_of_le (Nat.succ_le_succ (Nat.le_of_lt hl))),
      Shell.pow_succ, Shell.pow_succ, Shell.mul_assoc, Shell.neg_mul_neg, Shell.one_mul, Shell.mul_one]
  rw [Shell.sum_congr (p - 1) hsq, sum_swap, Shell.sum_congr p hinner, sum_three hq]
  show (factS 0 : Shell p) * Mom 0 + Shell.sumRange (fun l => (factS (l + 1) : Shell p) * Mom (l + 1)) q +
    factS (q + 1) * Mom (q + 1) = -1
  rw [Mom_zero hq hp hodd, Shell.sum_congr q hmid, Shell.sum_neg, alternating_ones hq hp hodd,
    Mom_top hq hp hodd, Shell.mul_zero, Shell.mul_zero, Shell.zero_add, Shell.add_zero]

/-- 24:E3 (iv): the left factorial is minus the sum of `(-1)^k / k!` over `1 ≤ k ≤ p - 2`. -/
theorem left_factorial_inner_coefficients {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1)
    (c : Nat → Shell p) (hc : ∀ j, j < p → factS j * c j = 1) :
    (Shell.ofNat (K p) : Shell p) = -(Shell.sumRange (fun l => c (l + 1) * (-1 : Shell p) ^ (l + 1)) q) := by
  have h0 : c 0 = 1 := by
    have h := hc 0 (Nat.lt_trans (Nat.zero_lt_succ 1) (two_lt hq hodd))
    rw [show (factS 0 : Shell p) = 1 from rfl, Shell.one_mul] at h
    exact h
  have hs : (-1 : Shell p) ^ (q + 1) = 1 := by
    rw [Shell.pow_succ, neg_one_pow_q hq hodd, Shell.neg_mul_neg, Shell.one_mul]
  have htop : c (q + 1) = -1 := by
    rw [inv_fact hq hp hodd c hc (Nat.add_zero (q + 1)), hs, Shell.one_mul]
    show (-1 : Shell p) * 1 = -1
    rw [Shell.mul_one]
  rw [left_factorial_coefficients hq hp hodd c hc, sum_three hq]
  show -(c 0 * (-1 : Shell p) ^ 0 + Shell.sumRange (fun l => c (l + 1) * (-1 : Shell p) ^ (l + 1)) q +
    c (q + 1) * (-1 : Shell p) ^ (q + 1)) = _
  rw [h0, htop, hs, Shell.pow_zero, Shell.mul_one, Shell.mul_one, Shell.add_comm (1 : Shell p),
    Shell.add_assoc, Shell.add_neg, Shell.add_zero]

/-- The norm identity behind 24:E6: from `x = A + i D` and `i² = -1`, `x (2A - x) = A² + D²`. -/
theorem half_period_norm (x A i D : Shell p) (hx : x = A + i * D) (hi : i * i = -1) :
    x * (A + A + -x) = A * A + D * D := by
  have e : A + A + -(A + i * D) = A + -(i * D) := by
    rw [Shell.neg_add_rev, ← Shell.add_assoc, Shell.add_assoc A A (-A), Shell.add_neg, Shell.add_zero]
  rw [hx, e]
  exact norm_form A D i hi

/-- 24:E6, the third clause: `K (2 K(h) - K) = K(h)² + D(h)²` on a prime shell `4κ + 1`, with `h = 2κ`. -/
theorem half_period_identity {κ q : Nat} (hq : q + 2 = p) (hκ : κ + κ + (κ + κ) = q + 1)
    (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) :
    (Shell.ofNat (K p) : Shell p) * (KS (κ + κ) + KS (κ + κ) + -Shell.ofNat (K p)) =
      KS (κ + κ) * KS (κ + κ) + DS (κ + κ) * DS (κ + κ) :=
  half_period_norm _ _ _ _ (half_period_cut hq hκ hodd) (half_factorial_sq hq hκ hp hodd)

end Kurepa

end FRC
