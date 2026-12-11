import FrcCore.Theme.KurepaExp

/-!
# FrcCore.Theme.KurepaProduct — the product `f(a) f(-a)` on an odd prime shell (24-kurepa)

On an odd prime shell `p = 2h + 1`, `f(a) f(-a) = 1 + Σ_{m<h} a^(2m) (2m+1)!/(m+1)` for every `a ≠ 0`
(`f_product`). The unit is the exponential at zero. The sum collects the terms `i! a^i j! (-a)^j` with
`i + j ≤ p - 2`: the terms of an odd degree cancel in pairs, and the terms of an even degree telescope. At `a = 1`
the product is `K A = 1 + V` (`product_at_one`), so `K ≠ 0` wherever `V ≠ -1` (24:E7). No axioms.
-/

namespace FRC

namespace Kurepa

variable {p : Nat} [Pos p]

/-- The exponential series at zero. -/
theorem exp_zero (c : Nat → Shell p) (hc : ∀ j, j < p → factS j * c j = 1) : expS c 0 = 1 := by
  have key : ∀ N, 0 < N → Shell.sumRange (fun j => c j * (0 : Shell p) ^ j) N = c 0 := fun N hN => by
    cases N with
    | zero => exact absurd hN (Nat.lt_irrefl 0)
    | succ n =>
      have e0 : Shell.sumRange (fun j => c j * (0 : Shell p) ^ j) (n + 1) =
          c 0 * (0 : Shell p) ^ 0 + Shell.sumRange (fun l => c (l + 1) * (0 : Shell p) ^ (l + 1)) n :=
        Shell.sumRange_succ' (fun j => c j * (0 : Shell p) ^ j) n
      have hz : ∀ l, l < n → c (l + 1) * (0 : Shell p) ^ (l + 1) = 0 := fun l _ => by
        rw [Shell.pow_succ, Shell.mul_zero, Shell.mul_zero]
      rw [e0, Shell.sum_zero n hz, Shell.pow_zero, Shell.mul_one, Shell.add_zero]
  exact (key p Shell.hp).trans (c_zero c hc)

/-- The terms below the triangle, summed by their total degree. -/
theorem corr_form {q : Nat} (hq : q + 2 = p) (u v : Nat → Shell p) :
    Shell.sumRange (fun i => u i * Shell.sumRange v (q + 1 - i)) p =
    Shell.sumRange (fun n => Shell.sumRange (fun i => u i * v (n - i)) (n + 1)) (q + 1) := by
  have e1 : Shell.sumRange (fun i => u i * Shell.sumRange v (q + 1 - i)) p =
      Shell.sumRange (fun i => u i * Shell.sumRange v (q + 1 - i)) (q + 1) +
      u (q + 1) * Shell.sumRange v (q + 1 - (q + 1)) :=
    congrArg (Shell.sumRange (fun i => u i * Shell.sumRange v (q + 1 - i))) hq.symm
  have hterm : ∀ i, i < q + 1 → u i * Shell.sumRange v (q + 1 - i) =
      Shell.sumRange (fun k => u i * v k) (q + 1 - i) :=
    fun i _ => (Shell.sum_mul_left v (u i) (q + 1 - i)).symm
  have tri : Shell.sumRange (fun n => Shell.sumRange (fun i => u i * v (n - i)) (n + 1)) (q + 1) =
      Shell.sumRange (fun i => Shell.sumRange (fun k => u i * v k) (q + 1 - i)) (q + 1) :=
    Shell.sum_triangle (fun i k => u i * v k) (q + 1)
  rw [e1, Nat.sub_self, Shell.sumRange_zero, Shell.mul_zero, Shell.add_zero, Shell.sum_congr (q + 1) hterm, tri]

theorem sum_pairs (g : Nat → Shell p) :
    ∀ h, Shell.sumRange g (h + h) = Shell.sumRange (fun m => g (m + m) + g (m + m + 1)) h
  | 0 => rfl
  | h + 1 => by
    have e : Shell.sumRange g (h + 1 + (h + 1)) = Shell.sumRange g (h + h) + g (h + h) + g (h + h + 1) :=
      congrArg (fun k => Shell.sumRange g (k + 1)) (Nat.add_right_comm h 1 h)
    show Shell.sumRange g (h + 1 + (h + 1)) =
      Shell.sumRange (fun m => g (m + m) + g (m + m + 1)) h + (g (h + h) + g (h + h + 1))
    rw [e, sum_pairs g h, Shell.add_assoc]

theorem sum_telescope (H : Nat → Shell p) :
    ∀ m, Shell.sumRange (fun i => H (i + 1) + -H i) m = H m + -H 0
  | 0 => (Shell.add_neg (H 0)).symm
  | m + 1 => by
    show Shell.sumRange (fun i => H (i + 1) + -H i) m + (H (m + 1) + -H m) = H (m + 1) + -H 0
    rw [sum_telescope H m, Shell.add_comm (H (m + 1)) (-H m),
      FRC.Shell.add_add_add_comm (H m) (-H 0) (-H m) (H (m + 1)), Shell.add_neg, Shell.zero_add]
    exact Shell.add_comm _ _

theorem prod_term (F1 x1 F2 s x2 : Shell p) : (F1 * x1) * (F2 * (s * x2)) = (x1 * x2) * (F1 * (F2 * s)) := by
  rw [← Shell.mul_assoc F2 s x2, Shell.mul_mul_mul_comm F1 x1 (F2 * s) x2,
    Shell.mul_comm (F1 * (F2 * s)) (x1 * x2)]

/-- The sum of `i! j! (-1)^j` over `i + j = n`. -/
def Tn (n : Nat) : Shell p :=
  Shell.sumRange (fun i => factS i * (factS (n - i) * (-1 : Shell p) ^ (n - i))) (n + 1)

theorem tele_term (i m : Nat) :
    (Shell.ofNat (i + m + 2) : Shell p) * (factS i * (factS m * (-1 : Shell p) ^ m)) =
      factS (i + 1) * (factS m * (-1 : Shell p) ^ m) +
      -(factS i * (factS (m + 1) * (-1 : Shell p) ^ (m + 1))) := by
  have e1 : (factS (i + 1) : Shell p) * (factS m * (-1 : Shell p) ^ m) =
      Shell.ofNat (i + 1) * (factS i * (factS m * (-1 : Shell p) ^ m)) := Shell.mul_assoc _ _ _
  have e2 : (factS i : Shell p) * (factS (m + 1) * (-1 : Shell p) ^ (m + 1)) =
      -(Shell.ofNat (m + 1) * (factS i * (factS m * (-1 : Shell p) ^ m))) := by
    show (factS i : Shell p) * (Shell.ofNat (m + 1) * factS m * (-1 : Shell p) ^ (m + 1)) =
      -(Shell.ofNat (m + 1) * (factS i * (factS m * (-1 : Shell p) ^ m)))
    rw [Shell.pow_succ, Shell.mul_assoc (Shell.ofNat (m + 1)) (factS m) ((-1 : Shell p) ^ m * -1),
      ← Shell.mul_assoc (factS m) ((-1 : Shell p) ^ m) (-1),
      ← Shell.mul_neg (factS m * (-1 : Shell p) ^ m) 1, Shell.mul_one,
      ← Shell.mul_neg (Shell.ofNat (m + 1)) (factS m * (-1 : Shell p) ^ m),
      ← Shell.mul_neg (factS i) (Shell.ofNat (m + 1) * (factS m * (-1 : Shell p) ^ m)),
      Shell.mul_left_comm (factS i) (Shell.ofNat (m + 1)) (factS m * (-1 : Shell p) ^ m)]
  rw [e1, e2, Shell.neg_neg, ← Shell.right_distrib, ofNat_add']
  exact congrArg (fun k => (Shell.ofNat k : Shell p) * (factS i * (factS m * (-1 : Shell p) ^ m)))
    (congrArg (fun k => k + 1) (Nat.add_right_comm i m 1))

/-- The telescoping identity: `(n + 2) Σ_{i+j=n} i! j! (-1)^j = (n + 1)! (1 + (-1)^n)`, on every shell. -/
theorem tele_sum (n : Nat) :
    (Shell.ofNat (n + 2) : Shell p) * Tn n = factS (n + 1) * (1 + (-1 : Shell p) ^ n) := by
  have hper : ∀ i, i < n + 1 →
      (Shell.ofNat (n + 2) : Shell p) * (factS i * (factS (n - i) * (-1 : Shell p) ^ (n - i))) =
      factS (i + 1) * (factS (n + 1 - (i + 1)) * (-1 : Shell p) ^ (n + 1 - (i + 1))) +
      -(factS i * (factS (n + 1 - i) * (-1 : Shell p) ^ (n + 1 - i))) := fun i hi => by
    have hle : i ≤ n := Nat.le_of_lt_succ hi
    have him : i + (n - i) = n := FRC.Nat.add_sub_of_le hle
    have h := tele_term (p := p) i (n - i)
    rw [him] at h
    rw [Nat.succ_sub_succ n i, succ_sub' hle]
    exact h
  have eH1 : (factS (n + 1) : Shell p) * (factS (n + 1 - (n + 1)) * (-1 : Shell p) ^ (n + 1 - (n + 1))) =
      factS (n + 1) := by
    rw [Nat.sub_self]
    show (factS (n + 1) : Shell p) * (1 * 1) = factS (n + 1)
    rw [Shell.mul_one, Shell.mul_one]
  have eH0 : -((factS 0 : Shell p) * (factS (n + 1 - 0) * (-1 : Shell p) ^ (n + 1 - 0))) =
      factS (n + 1) * (-1 : Shell p) ^ n := by
    show -((1 : Shell p) * (factS (n + 1) * (-1 : Shell p) ^ (n + 1))) = factS (n + 1) * (-1 : Shell p) ^ n
    rw [Shell.one_mul, Shell.pow_succ, ← Shell.mul_assoc (factS (n + 1)) ((-1 : Shell p) ^ n) (-1),
      ← Shell.mul_neg (factS (n + 1) * (-1 : Shell p) ^ n) 1, Shell.mul_one, Shell.neg_neg]
  have etel := sum_telescope
    (fun i => (factS i : Shell p) * (factS (n + 1 - i) * (-1 : Shell p) ^ (n + 1 - i))) (n + 1)
  show (Shell.ofNat (n + 2) : Shell p) *
      Shell.sumRange (fun i => factS i * (factS (n - i) * (-1 : Shell p) ^ (n - i))) (n + 1) =
    factS (n + 1) * (1 + (-1 : Shell p) ^ n)
  rw [← Shell.sum_mul_left, Shell.sum_congr (n + 1) hper]
  refine etel.trans ?_
  show (factS (n + 1) : Shell p) * (factS (n + 1 - (n + 1)) * (-1 : Shell p) ^ (n + 1 - (n + 1))) +
      -((factS 0 : Shell p) * (factS (n + 1 - 0) * (-1 : Shell p) ^ (n + 1 - 0))) =
    factS (n + 1) * (1 + (-1 : Shell p) ^ n)
  rw [eH1, eH0, Shell.left_distrib, Shell.mul_one]

theorem sign_flip {i m n : Nat} (h : i + m = n) (hn : (-1 : Shell p) ^ n = -1) :
    (-1 : Shell p) ^ i = -(-1 : Shell p) ^ m := by
  have e : (-1 : Shell p) ^ i * (-1 : Shell p) ^ m = -1 := by rw [← Shell.pow_add, h, hn]
  calc (-1 : Shell p) ^ i = (-1 : Shell p) ^ i * ((-1 : Shell p) ^ m * (-1 : Shell p) ^ m) := by
        rw [neg_one_pow_double, Shell.mul_one]
    _ = (-1 : Shell p) ^ i * (-1 : Shell p) ^ m * (-1 : Shell p) ^ m := (Shell.mul_assoc _ _ _).symm
    _ = -(-1 : Shell p) ^ m := by rw [e, Shell.neg_one_mul]

/-- The terms of an odd degree cancel in pairs. -/
theorem Tn_odd (hp : FRC.Nat.isPrime p) (h2 : (1 : Shell p) + 1 ≠ 0) {n : Nat}
    (hn : (-1 : Shell p) ^ n = -1) : (Tn n : Shell p) = 0 := by
  have hrev : ∀ i, i < n + 1 →
      (factS (n - i) : Shell p) * (factS (n - (n - i)) * (-1 : Shell p) ^ (n - (n - i))) =
      -(factS i * (factS (n - i) * (-1 : Shell p) ^ (n - i))) := fun i hi => by
    have him : i + (n - i) = n := FRC.Nat.add_sub_of_le (Nat.le_of_lt_succ hi)
    have eback : n - (n - i) = i := by
      have h := FRC.Nat.add_sub_cancel_left (n - i) i
      rw [Nat.add_comm (n - i) i, him] at h
      exact h
    rw [eback, sign_flip him hn, ← Shell.mul_neg (factS i) ((-1 : Shell p) ^ (n - i)),
      ← Shell.mul_neg (factS (n - i)) (factS i * (-1 : Shell p) ^ (n - i)),
      Shell.mul_left_comm (factS (n - i)) (factS i) ((-1 : Shell p) ^ (n - i))]
  have e : Shell.sumRange (fun i => (factS (n - i) : Shell p) *
        (factS (n - (n - i)) * (-1 : Shell p) ^ (n - (n - i)))) (n + 1) =
      Shell.sumRange (fun i => (factS i : Shell p) * (factS (n - i) * (-1 : Shell p) ^ (n - i))) (n + 1) :=
    sum_rev (fun i => (factS i : Shell p) * (factS (n - i) * (-1 : Shell p) ^ (n - i))) n
  rw [Shell.sum_congr (n + 1) hrev, Shell.sum_neg] at e
  have h2X : (Tn n : Shell p) + Tn n = 0 := (congrArg (fun y => y + Tn n) e.symm).trans (Shell.neg_add (Tn n))
  have h3 : ((1 : Shell p) + 1) * Tn n = 0 := by
    rw [Shell.right_distrib, Shell.one_mul]; exact h2X
  cases Shell.Prime.mul_eq_zero hp h3 with
  | inl h => exact absurd h h2
  | inr h => exact h

theorem neg_one_pow_even (m : Nat) : (-1 : Shell p) ^ (m + m) = 1 := by
  rw [Shell.pow_add]; exact neg_one_pow_double m

/-- The terms of an even degree `2m`: their sum is `(2m + 1)!/(m + 1)`. -/
theorem Tn_even (hp : FRC.Nat.isPrime p) (h2 : (1 : Shell p) + 1 ≠ 0) (c : Nat → Shell p)
    (hc : ∀ j, j < p → factS j * c j = 1) {m : Nat} (hm : m + 1 < p) :
    (Tn (m + m) : Shell p) = factS (m + m + 1) * (factS m * c (m + 1)) := by
  have ht := tele_sum (p := p) (m + m)
  have en : (Shell.ofNat (m + m + 2) : Shell p) = (1 + 1) * Shell.ofNat (m + 1) := by
    have e : m + m + 2 = (m + 1) + (m + 1) := congrArg (fun k => k + 1) (Nat.add_right_comm m m 1)
    rw [e, ← ofNat_add', Shell.right_distrib, Shell.one_mul]
  rw [en, neg_one_pow_even, Shell.mul_assoc, Shell.mul_comm (factS (m + m + 1)) (1 + 1)] at ht
  have h1 : (Shell.ofNat (m + 1) : Shell p) * Tn (m + m) = factS (m + m + 1) :=
    Shell.Prime.mul_left_cancel hp h2 ht
  have hd : (Shell.ofNat (m + 1) : Shell p) * (factS m * c (m + 1)) = 1 :=
    (Shell.mul_assoc _ _ _).symm.trans (hc (m + 1) hm)
  calc (Tn (m + m) : Shell p) = Shell.ofNat (m + 1) * (factS m * c (m + 1)) * Tn (m + m) := by
        rw [hd, Shell.one_mul]
    _ = factS m * c (m + 1) * (Shell.ofNat (m + 1) * Tn (m + m)) := by
        rw [Shell.mul_comm (Shell.ofNat (m + 1)) (factS m * c (m + 1)), Shell.mul_assoc]
    _ = factS (m + m + 1) * (factS m * c (m + 1)) := by rw [h1, Shell.mul_comm]

/-- 24:E5: on an odd prime shell `p = 2h + 1`, `f(a) f(-a) = 1 + Σ_{m<h} a^(2m) (2m+1)!/(m+1)` for `a ≠ 0`,
with `(2m+1)!/(m+1)` written `(2m+1)! (m! c (m+1))`. -/
theorem f_product {q h : Nat} (hq : q + 2 = p) (hh : h + h = q + 1) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1)
    (c : Nat → Shell p) (hc : ∀ j, j < p → factS j * c j = 1) {a a' : Shell p} (ha : a * a' = 1) :
    fS a * fS (-a) =
      1 + Shell.sumRange (fun m => a ^ (m + m) * (factS (m + m + 1) * (factS m * c (m + 1)))) h := by
  have h2 : (1 : Shell p) + 1 ≠ 0 := fun e =>
    Shell.Prime.ofNat_ne_zero (Nat.zero_lt_succ 1) (two_lt hq hodd) ((ofNat_add' 1 1).symm.trans e)
  have ht : (-a) * (-a') = 1 := by rw [Shell.neg_mul_neg]; exact ha
  have hup := upper_part hq hp hodd c hc ha ht
  have ez : -a' + - -a' = (0 : Shell p) := by rw [Shell.neg_neg]; exact Shell.neg_add a'
  rw [ez, exp_zero c hc] at hup
  have hcorr : Shell.sumRange (fun i => (factS i * a ^ i) *
        Shell.sumRange (fun b => factS b * (-a) ^ b) (q + 1 - i)) p =
      Shell.sumRange (fun n => Shell.sumRange
        (fun i => (factS i * a ^ i) * (factS (n - i) * (-a) ^ (n - i))) (n + 1)) (q + 1) :=
    corr_form hq (fun i => factS i * a ^ i) (fun b => factS b * (-a) ^ b)
  have hanti : ∀ n, n < q + 1 → Shell.sumRange
      (fun i => (factS i * a ^ i) * (factS (n - i) * (-a) ^ (n - i))) (n + 1) = a ^ n * Tn n := fun n _ => by
    have hterm : ∀ i, i < n + 1 → (factS i * a ^ i) * (factS (n - i) * (-a) ^ (n - i)) =
        a ^ n * (factS i * (factS (n - i) * (-1 : Shell p) ^ (n - i))) := fun i hi => by
      have him : i + (n - i) = n := FRC.Nat.add_sub_of_le (Nat.le_of_lt_succ hi)
      have hneg : (-a) ^ (n - i) = (-1 : Shell p) ^ (n - i) * a ^ (n - i) := by
        rw [← Shell.mul_pow, Shell.neg_one_mul]
      rw [hneg, prod_term, ← Shell.pow_add, him]
    exact (Shell.sum_congr (n + 1) hterm).trans
      (Shell.sum_mul_left (fun i => factS i * (factS (n - i) * (-1 : Shell p) ^ (n - i))) (a ^ n) (n + 1))
  have hpair : Shell.sumRange (fun n => a ^ n * Tn n) (h + h) =
      Shell.sumRange (fun m => a ^ (m + m) * Tn (m + m) + a ^ (m + m + 1) * Tn (m + m + 1)) h :=
    sum_pairs (fun n => a ^ n * Tn n) h
  have hval : ∀ m, m < h → a ^ (m + m) * Tn (m + m) + a ^ (m + m + 1) * Tn (m + m + 1) =
      a ^ (m + m) * (factS (m + m + 1) * (factS m * c (m + 1))) := fun m hm => by
    have hm1 : m + 1 < p :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hm) (Nat.le_add_right h h))
        (by rw [hh, ← hq]; exact Nat.lt_succ_self (q + 1))
    have hodd' : (-1 : Shell p) ^ (m + m + 1) = -1 := by
      rw [Shell.pow_succ, neg_one_pow_even, Shell.one_mul]
    rw [Tn_odd hp h2 hodd', Tn_even hp h2 c hc hm1, Shell.mul_zero, Shell.add_zero]
  rw [hup, hcorr, Shell.sum_congr (q + 1) hanti, ← hh, hpair, Shell.sum_congr h hval]
  exact Shell.add_comm _ _

/-- 24:E5 at `a = 1`: `K A = 1 + V`, with `A = f(-1)` and `V = Σ_{m<h} (2m+1)!/(m+1)`. -/
theorem product_at_one {q h : Nat} (hq : q + 2 = p) (hh : h + h = q + 1) (hp : FRC.Nat.isPrime p)
    (hodd : p % 2 = 1) (c : Nat → Shell p) (hc : ∀ j, j < p → factS j * c j = 1) :
    (Shell.ofNat (K p) : Shell p) * fS (-1) =
      1 + Shell.sumRange (fun m => factS (m + m + 1) * (factS m * c (m + 1))) h := by
  have h1 := f_product hq hh hp hodd c hc (Shell.one_mul (1 : Shell p))
  have hcong : ∀ m, m < h → (1 : Shell p) ^ (m + m) * (factS (m + m + 1) * (factS m * c (m + 1))) =
      factS (m + m + 1) * (factS m * c (m + 1)) := fun m _ => by rw [Shell.one_pow, Shell.one_mul]
  rw [Shell.sum_congr h hcong, fS_one] at h1
  exact h1

/-- 24:E7, the last clause: on a shell with `V ≠ -1` the left factorial does not vanish. -/
theorem kurepa_of_V {q h : Nat} (hq : q + 2 = p) (hh : h + h = q + 1) (hp : FRC.Nat.isPrime p)
    (hodd : p % 2 = 1) (c : Nat → Shell p) (hc : ∀ j, j < p → factS j * c j = 1)
    (hV : Shell.sumRange (fun m => factS (m + m + 1) * (factS m * c (m + 1))) h ≠ (-1 : Shell p)) :
    (Shell.ofNat (K p) : Shell p) ≠ 0 := fun hK => by
  have h1 := product_at_one hq hh hp hodd c hc
  rw [hK, Shell.zero_mul] at h1
  exact hV (Shell.eq_neg_of_add_eq_zero ((Shell.add_comm _ _).trans h1.symm))

end Kurepa

end FRC
