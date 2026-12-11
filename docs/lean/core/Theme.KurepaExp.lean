import FrcCore.Theme.KurepaMoments

/-!
# FrcCore.Theme.KurepaExp — the exponential law of an odd prime shell (24-kurepa)

`expS c x = Σ_{j<p} c j x^j` is the exponential series of the shell, with `c j` the inverse of `j!`. The product
`f(s) f(t)` of two values of the vector `f` splits into the terms `a! s^a b! t^b` with `a + b ≤ p - 2` and the
rest, and the rest is `expS c (-1/s - 1/t)` by the binomial theorem (`upper_part`). With `f(-1/x) = -expS c x`
this is the exponential law `expS c x * expS c y = expS c (x + y) + Σ_{a+b ≤ p-2} a! (-1/x)^a b! (-1/y)^b`
(`exp_law`). No axioms.
-/

namespace FRC

namespace Kurepa

variable {p : Nat} [Pos p]

/-- The exponential series of the shell, with the coefficients `c`. -/
def expS (c : Nat → Shell p) (x : Shell p) : Shell p := Shell.sumRange (fun j => c j * x ^ j) p

omit [Pos p] in
theorem succ_sub' {i n : Nat} (h : i ≤ n) : n + 1 - i = (n - i) + 1 := by
  have e := FRC.Nat.add_sub_of_le h
  calc n + 1 - i = i + (n - i) + 1 - i := by rw [e]
    _ = (n - i) + 1 + i - i := by rw [Nat.add_comm i (n - i), Nat.add_right_comm (n - i) i 1]
    _ = (n - i) + 1 := FRC.Nat.add_sub_cancel _ _

/-- Wilson's reflection on the terms: `c j (-1/t)^j = -(m! t^m)` for `j + m = p - 1`. -/
theorem refl_term {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) (c : Nat → Shell p)
    (hc : ∀ j, j < p → factS j * c j = 1) {t t' : Shell p} (ht : t * t' = 1) {j m : Nat} (h : j + m = q + 1) :
    c j * (-t') ^ j = -(factS m * t ^ m) := by
  have hne : t ≠ 0 := fun e => by
    rw [e, Shell.zero_mul] at ht
    exact Shell.Prime.one_ne_zero hp ht.symm
  have hfer : t ^ (q + 1) = 1 := by
    have h1 := Shell.Prime.fermat hp hne
    rw [pred_eq hq] at h1
    exact h1
  have hb : t' ^ j = t ^ m := by
    have h1 : t ^ j * t' ^ j = 1 := by rw [← Shell.mul_pow, ht, Shell.one_pow]
    have h2 : t ^ j * t ^ m = 1 := by rw [← Shell.pow_add, h, hfer]
    calc t' ^ j = t ^ j * t ^ m * t' ^ j := by rw [h2, Shell.one_mul]
      _ = t ^ m * (t ^ j * t' ^ j) := by rw [Shell.mul_comm (t ^ j) (t ^ m), Shell.mul_assoc]
      _ = t ^ m := by rw [h1, Shell.mul_one]
  have hneg : (-t') ^ j = (-1 : Shell p) ^ j * t' ^ j := by rw [← Shell.mul_pow, Shell.neg_one_mul]
  rw [inv_fact hq hp hodd c hc h, hneg, hb, ring_five, neg_one_pow_double, Shell.one_mul, Shell.neg_one_mul]

/-- The last `a + 1` terms of a sequence `v` are minus the first `a + 1` terms of its reflection `z`. -/
theorem tail_prefix {q : Nat} (v z : Nat → Shell p) (hvz : ∀ j m, j + m = q + 1 → v m = -z j) :
    ∀ a m, a + m = q + 1 → Shell.sumRange (fun k => v (m + k)) (a + 1) = -Shell.sumRange z (a + 1)
  | 0, m, h => by
    show (0 : Shell p) + v (m + 0) = -(0 + z 0)
    rw [Shell.zero_add, Shell.zero_add]
    exact hvz 0 m h
  | a + 1, m, h => by
    have h' : a + (m + 1) = q + 1 := (Nat.add_right_comm a m 1).trans h
    have ih := tail_prefix v z hvz a (m + 1) h'
    have hc : ∀ k, k < a + 1 → v (m + (k + 1)) = v (m + 1 + k) :=
      fun k _ => congrArg v (Nat.add_right_comm m k 1)
    have e0 : Shell.sumRange (fun k => v (m + k)) (a + 1 + 1) =
        v m + Shell.sumRange (fun k => v (m + (k + 1))) (a + 1) :=
      Shell.sumRange_succ' (fun k => v (m + k)) (a + 1)
    rw [e0, Shell.sum_congr (a + 1) hc, ih, hvz (a + 1) m h]
    show -z (a + 1) + -Shell.sumRange z (a + 1) = -(Shell.sumRange z (a + 1) + z (a + 1))
    rw [Shell.neg_add_rev]
    exact Shell.add_comm _ _

/-- A sum read backward. -/
theorem sum_rev (T : Nat → Shell p) (n : Nat) :
    Shell.sumRange (fun i => T (n - i)) (n + 1) = Shell.sumRange T (n + 1) := by
  have hlt : ∀ i, i < n + 1 → n - i < n + 1 := fun i _ => Nat.lt_succ_of_le (Nat.sub_le n i)
  have hinj : ∀ i i', i < n + 1 → i' < n + 1 → n - i = n - i' → i = i' := fun i i' hi hi' e => by
    have ei := FRC.Nat.add_sub_of_le (Nat.le_of_lt_succ hi)
    have ei' := FRC.Nat.add_sub_of_le (Nat.le_of_lt_succ hi')
    rw [e] at ei
    exact FRC.Nat.add_right_cancel (ei.trans ei'.symm)
  exact Shell.sum_perm T (fun i => n - i) (n + 1) hlt hinj

/-! ### The binomial theorem on the exponential terms -/

theorem c_zero (c : Nat → Shell p) (hc : ∀ j, j < p → factS j * c j = 1) : c 0 = 1 := by
  have h := hc 0 Shell.hp
  rw [show (factS 0 : Shell p) = 1 from rfl, Shell.one_mul] at h
  exact h

theorem c_step (hp : FRC.Nat.isPrime p) (c : Nat → Shell p) (hc : ∀ j, j < p → factS j * c j = 1) {k : Nat}
    (hk : k + 1 < p) : Shell.ofNat (k + 1) * c (k + 1) = c k := by
  have hk' : k < p := Nat.lt_of_succ_lt hk
  have hne : (factS k : Shell p) ≠ 0 := fun e => by
    have h1 := hc k hk'
    rw [e, Shell.zero_mul] at h1
    exact Shell.Prime.one_ne_zero hp h1.symm
  apply Shell.Prime.mul_left_cancel hp hne
  rw [Shell.mul_left_comm (factS k) (Shell.ofNat (k + 1)) (c (k + 1)),
    ← Shell.mul_assoc (Shell.ofNat (k + 1)) (factS k) (c (k + 1)), hc k hk']
  exact hc (k + 1) hk

theorem e_step (hp : FRC.Nat.isPrime p) (c : Nat → Shell p) (hc : ∀ j, j < p → factS j * c j = 1)
    (x : Shell p) {k : Nat} (hk : k + 1 < p) :
    Shell.ofNat (k + 1) * (c (k + 1) * x ^ (k + 1)) = x * (c k * x ^ k) := by
  rw [← Shell.mul_assoc (Shell.ofNat (k + 1)) (c (k + 1)) (x ^ (k + 1)), c_step hp c hc hk, Shell.pow_succ,
    Shell.mul_comm (x ^ k) x, Shell.mul_left_comm (c k) x (x ^ k)]

/-- The sum of the products of the exponential terms of `x` and `y` of total degree `n`. -/
def conv (c : Nat → Shell p) (x y : Shell p) (n : Nat) : Shell p :=
  Shell.sumRange (fun i => (c i * x ^ i) * (c (n - i) * y ^ (n - i))) (n + 1)

theorem conv_step (hp : FRC.Nat.isPrime p) (c : Nat → Shell p) (hc : ∀ j, j < p → factS j * c j = 1)
    (x y : Shell p) {n : Nat} (hn : n + 1 < p) :
    Shell.ofNat (n + 1) * conv c x y (n + 1) = (x + y) * conv c x y n := by
  -- the two shifted sums
  have hA : ∀ i, i < n + 1 → Shell.ofNat (i + 1) *
      ((c (i + 1) * x ^ (i + 1)) * (c (n + 1 - (i + 1)) * y ^ (n + 1 - (i + 1)))) =
      x * ((c i * x ^ i) * (c (n - i) * y ^ (n - i))) := fun i hi => by
    rw [Nat.succ_sub_succ n i,
      ← Shell.mul_assoc (Shell.ofNat (i + 1)) (c (i + 1) * x ^ (i + 1)) (c (n - i) * y ^ (n - i)),
      e_step hp c hc x (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.le_of_lt_succ hi)) hn), Shell.mul_assoc]
  have hB : ∀ i, i < n + 1 → Shell.ofNat (n + 1 - i) *
      ((c i * x ^ i) * (c (n + 1 - i) * y ^ (n + 1 - i))) =
      y * ((c i * x ^ i) * (c (n - i) * y ^ (n - i))) := fun i hi => by
    have hle : i ≤ n := Nat.le_of_lt_succ hi
    rw [succ_sub' hle,
      Shell.mul_left_comm (Shell.ofNat (n - i + 1)) (c i * x ^ i) (c (n - i + 1) * y ^ (n - i + 1)),
      e_step hp c hc y (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.sub_le n i)) hn),
      Shell.mul_left_comm (c i * x ^ i) y (c (n - i) * y ^ (n - i))]
  have hsum : ∀ i, i < n + 1 + 1 → Shell.ofNat (n + 1) *
      ((c i * x ^ i) * (c (n + 1 - i) * y ^ (n + 1 - i))) =
      Shell.ofNat i * ((c i * x ^ i) * (c (n + 1 - i) * y ^ (n + 1 - i))) +
      Shell.ofNat (n + 1 - i) * ((c i * x ^ i) * (c (n + 1 - i) * y ^ (n + 1 - i))) := fun i hi => by
    rw [← Shell.right_distrib, ofNat_add', FRC.Nat.add_sub_of_le (Nat.le_of_lt_succ hi)]
  have eA : Shell.sumRange (fun i => Shell.ofNat i *
      ((c i * x ^ i) * (c (n + 1 - i) * y ^ (n + 1 - i)))) (n + 1 + 1) = x * conv c x y n := by
    have e0 : Shell.sumRange (fun i => Shell.ofNat i *
        ((c i * x ^ i) * (c (n + 1 - i) * y ^ (n + 1 - i)))) (n + 1 + 1) =
        (0 : Shell p) * ((c 0 * x ^ 0) * (c (n + 1 - 0) * y ^ (n + 1 - 0))) +
        Shell.sumRange (fun i => Shell.ofNat (i + 1) *
          ((c (i + 1) * x ^ (i + 1)) * (c (n + 1 - (i + 1)) * y ^ (n + 1 - (i + 1))))) (n + 1) :=
      Shell.sumRange_succ' _ (n + 1)
    rw [e0, Shell.zero_mul, Shell.zero_add, Shell.sum_congr (n + 1) hA, Shell.sum_mul_left]
    rfl
  have eB : Shell.sumRange (fun i => Shell.ofNat (n + 1 - i) *
      ((c i * x ^ i) * (c (n + 1 - i) * y ^ (n + 1 - i)))) (n + 1 + 1) = y * conv c x y n := by
    have e0 : Shell.sumRange (fun i => Shell.ofNat (n + 1 - i) *
        ((c i * x ^ i) * (c (n + 1 - i) * y ^ (n + 1 - i)))) (n + 1 + 1) =
        Shell.sumRange (fun i => Shell.ofNat (n + 1 - i) *
          ((c i * x ^ i) * (c (n + 1 - i) * y ^ (n + 1 - i)))) (n + 1) +
        Shell.ofNat (n + 1 - (n + 1)) *
          ((c (n + 1) * x ^ (n + 1)) * (c (n + 1 - (n + 1)) * y ^ (n + 1 - (n + 1)))) := rfl
    have ez : (Shell.ofNat (n + 1 - (n + 1)) : Shell p) = 0 := by rw [Nat.sub_self]; rfl
    rw [e0, ez, Shell.zero_mul, Shell.add_zero, Shell.sum_congr (n + 1) hB, Shell.sum_mul_left]
    rfl
  show Shell.ofNat (n + 1) * Shell.sumRange
      (fun i => (c i * x ^ i) * (c (n + 1 - i) * y ^ (n + 1 - i))) (n + 1 + 1) = (x + y) * conv c x y n
  rw [← Shell.sum_mul_left, Shell.sum_congr (n + 1 + 1) hsum, Shell.sum_add, eA, eB, ← Shell.right_distrib]

/-- The binomial theorem of the shell on the exponential terms, for a degree below `p`. -/
theorem binom (hp : FRC.Nat.isPrime p) (c : Nat → Shell p) (hc : ∀ j, j < p → factS j * c j = 1)
    (x y : Shell p) : ∀ n, n < p → conv c x y n = c n * (x + y) ^ n
  | 0, _ => by
    show (0 : Shell p) + (c 0 * x ^ 0) * (c 0 * y ^ 0) = c 0 * (x + y) ^ 0
    rw [Shell.pow_zero, Shell.pow_zero, Shell.pow_zero, c_zero c hc, Shell.mul_one, Shell.mul_one, Shell.zero_add]
  | n + 1, h => by
    have ih := binom hp c hc x y n (Nat.lt_of_succ_lt h)
    have hne : (Shell.ofNat (n + 1) : Shell p) ≠ 0 := Shell.Prime.ofNat_ne_zero (Nat.zero_lt_succ n) h
    apply Shell.Prime.mul_left_cancel hp hne
    rw [conv_step hp c hc x y h, ih, e_step hp c hc (x + y) h]

/-! ### The exponential law -/

/-- The terms of `f(s) f(t)` above the triangle `a + b ≤ p - 2` sum to the exponential of `-1/s - 1/t`. -/
theorem upper_sum {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) (c : Nat → Shell p)
    (hc : ∀ j, j < p → factS j * c j = 1) {s s' : Shell p} (hs : s * s' = 1) (t' : Shell p) :
    Shell.sumRange (fun a => (factS a * s ^ a) * -Shell.sumRange (fun j => c j * (-t') ^ j) (a + 1)) p =
      expS c (-s' + -t') := by
  have huw : ∀ i m, i + m = q + 1 → factS m * s ^ m = -(c i * (-s') ^ i) := fun i m h => by
    rw [refl_term hq hp hodd c hc hs h, Shell.neg_neg]
  have key : ∀ N, N = q + 2 →
      Shell.sumRange (fun a => (factS a * s ^ a) * -Shell.sumRange (fun j => c j * (-t') ^ j) (a + 1)) N =
      Shell.sumRange (fun n => c n * (-s' + -t') ^ n) N := by
    intro N hN
    subst hN
    have step1 : Shell.sumRange
        (fun a => (factS a * s ^ a) * -Shell.sumRange (fun j => c j * (-t') ^ j) (a + 1)) (q + 2) =
        Shell.sumRange (fun i => (factS (q + 1 - i) * s ^ (q + 1 - i)) *
          -Shell.sumRange (fun j => c j * (-t') ^ j) (q + 1 - i + 1)) (q + 2) :=
      (sum_rev (fun a => (factS a * s ^ a) * -Shell.sumRange (fun j => c j * (-t') ^ j) (a + 1)) (q + 1)).symm
    have step2 : ∀ i, i < q + 2 → (factS (q + 1 - i) * s ^ (q + 1 - i)) *
        -Shell.sumRange (fun j => c j * (-t') ^ j) (q + 1 - i + 1) =
        Shell.sumRange (fun j => (c i * (-s') ^ i) * (c j * (-t') ^ j)) (q + 2 - i) := fun i hi => by
      have hi' : i ≤ q + 1 := Nat.le_of_lt_succ hi
      have him : i + (q + 1 - i) = q + 1 := FRC.Nat.add_sub_of_le hi'
      have el : q + 1 - i + 1 = q + 2 - i := (succ_sub' hi').symm
      rw [huw i (q + 1 - i) him, el, Shell.neg_mul_neg, Shell.sum_mul_left]
    have step3 : Shell.sumRange (fun l => Shell.sumRange
          (fun j => (c j * (-s') ^ j) * (c (l - j) * (-t') ^ (l - j))) (l + 1)) (q + 2) =
        Shell.sumRange (fun j => Shell.sumRange
          (fun k => (c j * (-s') ^ j) * (c k * (-t') ^ k)) (q + 2 - j)) (q + 2) :=
      Shell.sum_triangle (fun j k => (c j * (-s') ^ j) * (c k * (-t') ^ k)) (q + 2)
    have step4 : ∀ l, l < q + 2 → Shell.sumRange
        (fun j => (c j * (-s') ^ j) * (c (l - j) * (-t') ^ (l - j))) (l + 1) = c l * (-s' + -t') ^ l :=
      fun l hl => binom hp c hc (-s') (-t') l (by rw [← hq]; exact hl)
    rw [step1, Shell.sum_congr (q + 2) step2, ← step3, Shell.sum_congr (q + 2) step4]
  exact key p hq.symm

/-- The product of two values of `f`: the terms with `a + b ≤ p - 2`, and the exponential of `-1/s - 1/t`. -/
theorem upper_part {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) (c : Nat → Shell p)
    (hc : ∀ j, j < p → factS j * c j = 1) {s s' t t' : Shell p} (hs : s * s' = 1) (ht : t * t' = 1) :
    fS s * fS t =
      Shell.sumRange (fun a => (factS a * s ^ a) * Shell.sumRange (fun b => factS b * t ^ b) (q + 1 - a)) p +
      expS c (-s' + -t') := by
  have hvz : ∀ j m, j + m = q + 1 → factS m * t ^ m = -(c j * (-t') ^ j) := fun j m h => by
    rw [refl_term hq hp hodd c hc ht h, Shell.neg_neg]
  have hsplit : ∀ a, a < p → Shell.sumRange (fun b => factS b * t ^ b) p =
      Shell.sumRange (fun b => factS b * t ^ b) (q + 1 - a) +
      -Shell.sumRange (fun j => c j * (-t') ^ j) (a + 1) := fun a ha => by
    have ha2 : a < q + 2 := by rw [hq]; exact ha
    have ham : a + (q + 1 - a) = q + 1 := FRC.Nat.add_sub_of_le (Nat.le_of_lt_succ ha2)
    have e' : q + 2 = (q + 1 - a) + (a + 1) :=
      (congrArg (fun k => k + 1) ((Nat.add_comm (q + 1 - a) a).trans ham)).symm
    have e1 : Shell.sumRange (fun b => factS b * t ^ b) p =
        Shell.sumRange (fun b => factS b * t ^ b) ((q + 1 - a) + (a + 1)) :=
      congrArg (Shell.sumRange (fun b => factS b * t ^ b)) (hq.symm.trans e')
    have e2 : Shell.sumRange (fun k => factS (q + 1 - a + k) * t ^ (q + 1 - a + k)) (a + 1) =
        -Shell.sumRange (fun j => c j * (-t') ^ j) (a + 1) :=
      tail_prefix (fun b => factS b * t ^ b) (fun j => c j * (-t') ^ j) hvz a (q + 1 - a) ham
    have e3 : Shell.sumRange (fun b => factS b * t ^ b) ((q + 1 - a) + (a + 1)) =
        Shell.sumRange (fun b => factS b * t ^ b) (q + 1 - a) +
        Shell.sumRange (fun k => factS (q + 1 - a + k) * t ^ (q + 1 - a + k)) (a + 1) :=
      Shell.sum_split (fun b => factS b * t ^ b) (q + 1 - a) (a + 1)
    rw [e1, e3, e2]
  have hstep : ∀ a, a < p → (factS a * s ^ a) * Shell.sumRange (fun b => factS b * t ^ b) p =
      (factS a * s ^ a) * Shell.sumRange (fun b => factS b * t ^ b) (q + 1 - a) +
      (factS a * s ^ a) * -Shell.sumRange (fun j => c j * (-t') ^ j) (a + 1) := fun a ha => by
    rw [hsplit a ha, Shell.left_distrib]
  show Shell.sumRange (fun a => factS a * s ^ a) p * Shell.sumRange (fun b => factS b * t ^ b) p =
    Shell.sumRange (fun a => (factS a * s ^ a) * Shell.sumRange (fun b => factS b * t ^ b) (q + 1 - a)) p +
    expS c (-s' + -t')
  rw [← Shell.sum_mul_right, Shell.sum_congr p hstep, Shell.sum_add, upper_sum hq hp hodd c hc hs t']

/-- 24:E3 (v), read for the exponential: `expS c x = -f(-1/x)`. -/
theorem exp_eq_neg_f {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) (c : Nat → Shell p)
    (hc : ∀ j, j < p → factS j * c j = 1) {x x' : Shell p} (hx : x * x' = 1) : expS c x = -fS (-x') := by
  have hx' : (-x') * (-x) = 1 := by
    rw [Shell.neg_mul_neg, Shell.mul_comm]; exact hx
  have h := f_eq_neg_exp hq hp hodd c hc hx'
  have hcong : ∀ j, j < p → c j * (- -x) ^ j = c j * x ^ j := fun j _ => by rw [Shell.neg_neg]
  rw [Shell.sum_congr p hcong] at h
  rw [h, Shell.neg_neg]
  rfl

/-- 24:E4, the exponential law of the shell: for `x x' = 1` and `y y' = 1`,
`expS c x * expS c y = expS c (x + y) + Σ_{a + b ≤ p - 2} a! (-x')^a b! (-y')^b`. -/
theorem exp_law {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) (c : Nat → Shell p)
    (hc : ∀ j, j < p → factS j * c j = 1) {x x' y y' : Shell p} (hx : x * x' = 1) (hy : y * y' = 1) :
    expS c x * expS c y = expS c (x + y) +
      Shell.sumRange (fun a => Shell.sumRange
        (fun b => (factS a * (-x') ^ a) * (factS b * (-y') ^ b)) (q + 1 - a)) (q + 1) := by
  have hx' : (-x') * (-x) = 1 := by
    rw [Shell.neg_mul_neg, Shell.mul_comm]; exact hx
  have hy' : (-y') * (-y) = 1 := by
    rw [Shell.neg_mul_neg, Shell.mul_comm]; exact hy
  have hup := upper_part hq hp hodd c hc hx' hy'
  rw [Shell.neg_neg, Shell.neg_neg] at hup
  have e1 : Shell.sumRange (fun a => (factS a * (-x') ^ a) *
        Shell.sumRange (fun b => factS b * (-y') ^ b) (q + 1 - a)) p =
      Shell.sumRange (fun a => (factS a * (-x') ^ a) *
        Shell.sumRange (fun b => factS b * (-y') ^ b) (q + 1 - a)) (q + 1) +
      (factS (q + 1) * (-x') ^ (q + 1)) * Shell.sumRange (fun b => factS b * (-y') ^ b) (q + 1 - (q + 1)) :=
    congrArg (Shell.sumRange (fun a => (factS a * (-x') ^ a) *
      Shell.sumRange (fun b => factS b * (-y') ^ b) (q + 1 - a))) hq.symm
  have hterm : ∀ a, a < q + 1 → (factS a * (-x') ^ a) *
      Shell.sumRange (fun b => factS b * (-y') ^ b) (q + 1 - a) =
      Shell.sumRange (fun b => (factS a * (-x') ^ a) * (factS b * (-y') ^ b)) (q + 1 - a) :=
    fun a _ => (Shell.sum_mul_left (fun b => factS b * (-y') ^ b) (factS a * (-x') ^ a) (q + 1 - a)).symm
  rw [exp_eq_neg_f hq hp hodd c hc hx, exp_eq_neg_f hq hp hodd c hc hy, Shell.neg_mul_neg, hup, e1,
    Nat.sub_self, Shell.sumRange_zero, Shell.mul_zero, Shell.add_zero, Shell.sum_congr (q + 1) hterm]
  exact Shell.add_comm _ _

end Kurepa

end FRC
