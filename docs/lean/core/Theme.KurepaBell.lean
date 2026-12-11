import FrcCore.Theme.KurepaProduct
import FrcCore.Theme.KurepaMirror

/-!
# FrcCore.Theme.KurepaBell — the moments of the vector `P` are the Bell numbers (24-kurepa)

The vector `P` of 24:E1 has the value `(-1)^i D i` at the residue `-(i + 1)`, for `i < p`. On an odd prime shell
its moments are the Bell numbers: `Σ_x P(x) x^n = -B n` for `n < p` (`moments_bell`). So `B (p - 1) = K p + 1`
(`bell_top`) and `Σ_{n<p} B n = K p` (`bell_sum`) on the shell. The Bell numbers are defined by the Bell triangle:
each row starts with the last entry of the row before, and each further entry is the sum of its left neighbour and
of the entry above that neighbour. The mixed moments `Σ_x P(x) x^a (x + 1)^k` obey the two rules of the triangle,
by the equation `P(z - 1) = 1 + z P(z)` and by the vanishing of the power sums of the shell. No axioms.
-/

namespace FRC

namespace Kurepa

/-- A row of the Bell triangle, from the row before and from its own first entry. -/
def rowStep (prev : Nat → Nat) (first : Nat) : Nat → Nat
  | 0 => first
  | k + 1 => rowStep prev first k + prev k

/-- The Bell triangle: row `n`, entry `k`. -/
def bellRow : Nat → Nat → Nat
  | 0 => fun _ => 1
  | n + 1 => rowStep (bellRow n) (bellRow n n)

/-- The Bell number `B n`: the first entry of row `n` of the Bell triangle. -/
def bell (n : Nat) : Nat := bellRow n 0

theorem bell_values :
    (bell 0, bell 1, bell 2, bell 3, bell 4, bell 5, bell 6, bell 7) = (1, 1, 2, 5, 15, 52, 203, 877) := rfl

variable {p : Nat} [Pos p]

/-- The residue `-(i + 1)`. -/
def zP (i : Nat) : Shell p := -Shell.ofNat (i + 1)

/-- The value of the vector `P` at the residue `-(i + 1)`: `(-1)^i D i` (24:E1). -/
def aP (i : Nat) : Shell p := (-1 : Shell p) ^ i * DS i

/-- The mixed moment `Σ_x P(x) x^a (x + 1)^k`. -/
def Mm (a k : Nat) : Shell p := Shell.sumRange (fun i => aP i * (zP i ^ a * ((zP i : Shell p) + 1) ^ k)) p

theorem zP_succ (i : Nat) : (zP (i + 1) : Shell p) + 1 = zP i := by
  show -(Shell.ofNat (i + 1 + 1) : Shell p) + 1 = -Shell.ofNat (i + 1)
  rw [← ofNat_add' (i + 1) 1, Shell.neg_add_rev, Shell.add_assoc]
  show -(Shell.ofNat (i + 1) : Shell p) + (-(1 : Shell p) + 1) = -Shell.ofNat (i + 1)
  rw [Shell.neg_add, Shell.add_zero]

theorem aP_succ (i : Nat) : (aP (i + 1) : Shell p) = 1 + zP i * aP i := vector_down i

theorem zP_period : (zP p : Shell p) = zP 0 := by
  show -(Shell.ofNat (p + 1) : Shell p) = -Shell.ofNat 1
  rw [Nat.add_comm p 1, ofNat_add_self']

theorem aP_period {q : Nat} (hq : q + 2 = p) (hodd : p % 2 = 1) : (aP p : Shell p) = aP 0 := by
  have e : (DS p : Shell p) = -1 := by
    have ek : (DS p : Shell p) = DS (q + 1 + 1) := congrArg (fun k => (DS k : Shell p)) hq.symm
    rw [ek]
    exact derangement_self (q := q + 1) hq hodd
  have e2 : (-1 : Shell p) ^ p * DS p = 1 := by
    rw [e, neg_one_pow_odd hodd]
    exact neg_one_sq
  have e3 : (-1 : Shell p) ^ 0 * DS 0 = (1 : Shell p) := Shell.one_mul 1
  exact e2.trans e3.symm

theorem zP_last {q : Nat} (hq : q + 2 = p) : (zP (q + 1) : Shell p) = 0 := by
  show -(Shell.ofNat (q + 2) : Shell p) = 0
  rw [hq, ofNat_self, Shell.neg_zero]

theorem ofNat_q {q : Nat} (hq : q + 2 = p) : (Shell.ofNat (q + 1) : Shell p) = -1 := by
  have h := ofNat_pred (p := p)
  rw [pred_eq hq] at h
  exact h

theorem zP_q {q : Nat} (hq : q + 2 = p) : (zP q : Shell p) = 1 := by
  show -(Shell.ofNat (q + 1) : Shell p) = 1
  rw [ofNat_q hq, Shell.neg_neg]

theorem zP_ne_zero {q : Nat} (hq : q + 2 = p) {i : Nat} (hi : i < q + 1) : (zP i : Shell p) ≠ 0 := fun h => by
  have h1 : (Shell.ofNat (i + 1) : Shell p) = 0 := by
    have e : -(-(Shell.ofNat (i + 1) : Shell p)) = -0 := congrArg (fun x => -x) h
    rw [Shell.neg_neg, Shell.neg_zero] at e
    exact e
  have hlt : i + 1 < p := by rw [← hq]; exact Nat.succ_lt_succ hi
  exact Shell.Prime.ofNat_ne_zero (Nat.zero_lt_succ i) hlt h1

theorem zP_ne_one {q : Nat} (hq : q + 2 = p) {i : Nat} (hi : i < q) : (zP i : Shell p) ≠ 1 := fun h => by
  have h1 : (Shell.ofNat (i + 1 + 1) : Shell p) = 0 := by
    rw [← ofNat_add' (i + 1) 1]
    show (Shell.ofNat (i + 1) : Shell p) + 1 = 0
    rw [← h]
    exact Shell.add_neg _
  have hlt : i + 1 + 1 < p := by rw [← hq]; exact Nat.succ_lt_succ (Nat.succ_lt_succ hi)
  exact Shell.Prime.ofNat_ne_zero (Nat.zero_lt_succ (i + 1)) hlt h1

/-! ### The two rules of the triangle -/

/-- The first rule: `Σ P x^a (x+1)^(k+1) = Σ P x^(a+1) (x+1)^k + Σ P x^a (x+1)^k`. -/
theorem Mm_step (a k : Nat) : (Mm a (k + 1) : Shell p) = Mm (a + 1) k + Mm a k := by
  have hterm : ∀ i, i < p → (aP i : Shell p) * (zP i ^ a * ((zP i : Shell p) + 1) ^ (k + 1)) =
      aP i * (zP i ^ (a + 1) * ((zP i : Shell p) + 1) ^ k) + aP i * (zP i ^ a * ((zP i : Shell p) + 1) ^ k) := fun i _ => by
    rw [Shell.pow_succ ((zP i : Shell p) + 1) k, Shell.pow_succ (zP i) a, Shell.left_distrib (((zP i : Shell p) + 1) ^ k) (zP i) 1,
      Shell.mul_one, Shell.left_distrib (zP i ^ a), Shell.left_distrib (aP i),
      Shell.mul_comm (((zP i : Shell p) + 1) ^ k) (zP i), ← Shell.mul_assoc (zP i ^ a) (zP i) (((zP i : Shell p) + 1) ^ k)]
  exact (Shell.sum_congr p hterm).trans
    (Shell.sum_add (fun i => (aP i : Shell p) * (zP i ^ (a + 1) * ((zP i : Shell p) + 1) ^ k))
      (fun i => (aP i : Shell p) * (zP i ^ a * ((zP i : Shell p) + 1) ^ k)) p)

theorem sum_shift (g : Nat → Shell p) (n : Nat) (h : g n = g 0) :
    Shell.sumRange (fun i => g (i + 1)) n = Shell.sumRange g n := by
  have e1 : Shell.sumRange g (n + 1) = g 0 + Shell.sumRange (fun i => g (i + 1)) n := Shell.sumRange_succ' g n
  have e2 : Shell.sumRange g (n + 1) = Shell.sumRange g n + g n := rfl
  have e3 : Shell.sumRange (fun i => g (i + 1)) n + g 0 = Shell.sumRange g n + g 0 := by
    rw [Shell.add_comm (Shell.sumRange (fun i => g (i + 1)) n) (g 0), ← e1, e2, h]
  exact Shell.add_right_cancel e3

/-- The power sums of the shell: `Σ_x x^n = 0` for `n ≤ p - 2`. -/
theorem zP_pow_sum {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) {n : Nat} (hn : n < q + 1) :
    Shell.sumRange (fun i => (zP i : Shell p) ^ n) p = 0 := by
  cases n with
  | zero =>
    have h1 : ∀ i, i < p → (zP i : Shell p) ^ 0 = 1 := fun i _ => Shell.pow_zero _
    rw [Shell.sum_congr p h1, sum_one]
    exact ofNat_self
  | succ m =>
    have e1 : Shell.sumRange (fun i => (zP i : Shell p) ^ (m + 1)) p =
        Shell.sumRange (fun i => (zP i : Shell p) ^ (m + 1)) (q + 1) + (zP (q + 1) : Shell p) ^ (m + 1) :=
      congrArg (Shell.sumRange (fun i => (zP i : Shell p) ^ (m + 1))) hq.symm
    have hterm : ∀ i, i < q + 1 → (zP i : Shell p) ^ (m + 1) =
        (-1 : Shell p) ^ (m + 1) * (Shell.Prime.nonzero i : Shell p) ^ (m + 1) := fun i _ =>
      (congrArg (fun x : Shell p => x ^ (m + 1)) (Shell.neg_one_mul (Shell.Prime.nonzero i)).symm).trans
        (Shell.mul_pow (-1) (Shell.Prime.nonzero i) (m + 1))
    have hz : Shell.sumRange (fun j => (Shell.Prime.nonzero j : Shell p) ^ (m + 1)) (q + 1) = 0 := by
      have hlt : m + 1 < p - 1 := by rw [pred_eq hq]; exact hn
      have h := pow_sum_zero hp (Nat.zero_lt_succ m) hlt
      rw [pred_eq hq] at h
      exact h
    rw [e1, Shell.sum_congr (q + 1) hterm, Shell.sum_mul_left, hz, Shell.mul_zero, zP_last hq, Shell.pow_succ,
      Shell.mul_zero, Shell.add_zero]

/-- The second rule: `Σ P x^(n+1) = Σ P (x+1)^n` for `n ≤ p - 2`, by `P(z - 1) = 1 + z P(z)`. -/
theorem Mm_shift {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) {n : Nat}
    (hn : n < q + 1) : (Mm (n + 1) 0 : Shell p) = Mm 0 n := by
  have hstep : ∀ i, i < p → (aP (i + 1) : Shell p) * ((zP (i + 1) : Shell p) + 1) ^ n =
      zP i ^ n + aP i * (zP i ^ (n + 1) * ((zP i : Shell p) + 1) ^ 0) := fun i _ => by
    rw [zP_succ i, aP_succ i, Shell.right_distrib, Shell.one_mul, Shell.pow_zero, Shell.mul_one, Shell.pow_succ,
      Shell.mul_comm (zP i) (aP i), Shell.mul_assoc (aP i) (zP i) (zP i ^ n), Shell.mul_comm (zP i) (zP i ^ n)]
  have hper : (aP p : Shell p) * ((zP p : Shell p) + 1) ^ n = aP 0 * ((zP 0 : Shell p) + 1) ^ n := by
    rw [aP_period hq hodd, zP_period]
  have hshift : Shell.sumRange (fun i => (aP (i + 1) : Shell p) * ((zP (i + 1) : Shell p) + 1) ^ n) p =
      Shell.sumRange (fun i => (aP i : Shell p) * ((zP i : Shell p) + 1) ^ n) p :=
    sum_shift (fun i => (aP i : Shell p) * ((zP i : Shell p) + 1) ^ n) p hper
  have h0 : ∀ i, i < p → (aP i : Shell p) * ((zP i : Shell p) + 1) ^ n =
      aP i * ((zP i : Shell p) ^ 0 * ((zP i : Shell p) + 1) ^ n) := fun i _ => by
    rw [Shell.pow_zero, Shell.one_mul]
  rw [Shell.sum_congr p hstep, Shell.sum_add, zP_pow_sum hq hp hn, Shell.zero_add, Shell.sum_congr p h0] at hshift
  exact hshift

/-! ### The first moment -/

/-- `D n = n! Σ_{j ≤ n} (-1)^j / j!` on the shell, for `n < p`. -/
theorem DS_exp (c : Nat → Shell p) (hc : ∀ j, j < p → factS j * c j = 1) :
    ∀ n, n < p → (DS n : Shell p) = factS n * Shell.sumRange (fun j => c j * (-1 : Shell p) ^ j) (n + 1)
  | 0, _ => by
    show (1 : Shell p) = 1 * (0 + c 0 * 1)
    rw [Shell.zero_add, Shell.mul_one, Shell.one_mul]
    exact (c_zero c hc).symm
  | n + 1, h => by
    have ih := DS_exp c hc n (Nat.lt_of_succ_lt h)
    have hc1 : (Shell.ofNat (n + 1) : Shell p) * factS n * c (n + 1) = 1 := hc (n + 1) h
    show Shell.ofNat (n + 1) * DS n + (-1 : Shell p) ^ (n + 1) =
      Shell.ofNat (n + 1) * factS n *
        (Shell.sumRange (fun j => c j * (-1 : Shell p) ^ j) (n + 1) + c (n + 1) * (-1 : Shell p) ^ (n + 1))
    rw [ih, ← Shell.mul_assoc (Shell.ofNat (n + 1)) (factS n), Shell.left_distrib,
      ← Shell.mul_assoc (Shell.ofNat (n + 1) * factS n) (c (n + 1)), hc1, Shell.one_mul]

/-- The sum of the vector `P` over the shell is `-1`. -/
theorem Mm_zero {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) :
    (Mm 0 0 : Shell p) = -1 := by
  obtain ⟨c, hc⟩ := exists_inv_fact hq hp hodd
  have hs : (-1 : Shell p) * -1 = 1 := neg_one_sq
  have hup := upper_sum hq hp hodd c hc hs (1 : Shell p)
  have ez : - -(1 : Shell p) + -1 = 0 := by rw [Shell.neg_neg]; exact Shell.add_neg 1
  rw [ez, exp_zero c hc] at hup
  have hterm : ∀ a, a < p →
      (factS a * (-1 : Shell p) ^ a) * -Shell.sumRange (fun j => c j * (-1 : Shell p) ^ j) (a + 1) =
      -(aP a * (zP a ^ 0 * ((zP a : Shell p) + 1) ^ 0)) := fun a ha => by
    have e : (aP a : Shell p) * (zP a ^ 0 * ((zP a : Shell p) + 1) ^ 0) = (-1 : Shell p) ^ a * DS a := by
      show (-1 : Shell p) ^ a * DS a * (1 * 1) = (-1 : Shell p) ^ a * DS a
      rw [Shell.mul_one, Shell.mul_one]
    rw [e, DS_exp c hc a ha, ← Shell.mul_neg (factS a * (-1 : Shell p) ^ a), Shell.mul_assoc (factS a),
      Shell.mul_left_comm ((-1 : Shell p) ^ a) (factS a)]
  rw [Shell.sum_congr p hterm, Shell.sum_neg] at hup
  exact (Shell.neg_neg (Mm 0 0)).symm.trans (congrArg (fun x => -x) hup)

theorem aP_sum {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) :
    Shell.sumRange (fun i => (aP i : Shell p)) p = -1 := by
  have h := Mm_zero hq hp hodd
  have h1 : ∀ i, i < p → (aP i : Shell p) * ((zP i : Shell p) ^ 0 * ((zP i : Shell p) + 1) ^ 0) = aP i := fun i _ => by
    show (aP i : Shell p) * (1 * 1) = aP i
    rw [Shell.mul_one, Shell.mul_one]
  exact (Shell.sum_congr p h1).symm.trans h

/-! ### The moments -/

theorem bell_level_step {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) {n : Nat}
    (hn : n + 1 < p) (ih : ∀ k a, a + k = n → (Mm a k : Shell p) = -Shell.ofNat (bellRow n k)) :
    ∀ k a, a + k = n + 1 → (Mm a k : Shell p) = -Shell.ofNat (bellRow (n + 1) k)
  | 0, a, h => by
    have h' : a = n + 1 := h
    subst h'
    have hn2 : n + 1 < q + 2 := by rw [hq]; exact hn
    have hn' : n < q + 1 := Nat.le_of_lt_succ hn2
    exact (Mm_shift hq hp hodd hn').trans (ih n 0 (Nat.zero_add n))
  | k + 1, a, h => by
    have hk : a + k = n := Nat.succ.inj h
    have h1 : a + 1 + k = n + 1 := by rw [Nat.add_right_comm a 1 k]; exact congrArg Nat.succ hk
    have e1 := bell_level_step hq hp hodd hn ih k (a + 1) h1
    have e2 := ih k a hk
    have e3 : (Mm a (k + 1) : Shell p) = -(Shell.ofNat (bellRow (n + 1) k + bellRow n k)) := by
      rw [Mm_step a k, e1, e2, ← Shell.neg_add_rev, ofNat_add']
    exact e3

theorem bell_moments {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) :
    ∀ n, n < p → ∀ k a, a + k = n → (Mm a k : Shell p) = -Shell.ofNat (bellRow n k)
  | 0, _ => fun k a h => by
    cases k with
    | zero =>
      cases a with
      | zero => exact Mm_zero hq hp hodd
      | succ b => exact absurd h (Nat.succ_ne_zero b)
    | succ k => exact absurd h (Nat.succ_ne_zero (a + k))
  | n + 1, hn => bell_level_step hq hp hodd hn (bell_moments hq hp hodd n (Nat.lt_of_succ_lt hn))

/-- 24:E2: on an odd prime shell the moments of the vector `P` are the Bell numbers, `Σ_x P(x) x^n = -B n` for
`n < p`. The sum runs over the residues `x = -(i + 1)`, `i < p`, where `P(x) = (-1)^i D i`, and `0^0 = 1`. -/
theorem moments_bell {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) {n : Nat}
    (hn : n < p) : Shell.sumRange (fun i => (aP i : Shell p) * zP i ^ n) p = -Shell.ofNat (bell n) := by
  have h := bell_moments hq hp hodd n hn 0 n (Nat.add_zero n)
  have h1 : ∀ i, i < p → (aP i : Shell p) * zP i ^ n =
      aP i * ((zP i : Shell p) ^ n * ((zP i : Shell p) + 1) ^ 0) := fun i _ => by
    show (aP i : Shell p) * zP i ^ n = aP i * (zP i ^ n * 1)
    rw [Shell.mul_one]
  exact (Shell.sum_congr p h1).trans h

/-! ### The two consequences -/

theorem eq_add_of_neg_add {B Kk : Shell p} (h : -B + Kk = -1) : B = Kk + 1 := by
  have h2 : B + -Kk = 1 := by
    have e : -(-B + Kk) = -(-1 : Shell p) := congrArg (fun x => -x) h
    rw [Shell.neg_add_rev, Shell.neg_neg, Shell.neg_neg] at e
    exact e
  calc B = B + (-Kk + Kk) := by rw [Shell.neg_add, Shell.add_zero]
    _ = (B + -Kk) + Kk := (Shell.add_assoc _ _ _).symm
    _ = Kk + 1 := by rw [h2]; exact Shell.add_comm 1 Kk

/-- 24:E2, the first consequence: `B (p - 1) = K p + 1` on the shell. -/
theorem bell_top {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) :
    (Shell.ofNat (bell (q + 1)) : Shell p) = Shell.ofNat (K p) + 1 := by
  have hlt : q + 1 < p := by rw [← hq]; exact Nat.lt_succ_self (q + 1)
  have hM := moments_bell hq hp hodd hlt
  have e : Shell.sumRange (fun i => (aP i : Shell p) * zP i ^ (q + 1)) p =
      Shell.sumRange (fun i => (aP i : Shell p) * zP i ^ (q + 1)) (q + 1) +
      aP (q + 1) * (zP (q + 1) : Shell p) ^ (q + 1) :=
    congrArg (Shell.sumRange (fun i => (aP i : Shell p) * zP i ^ (q + 1))) hq.symm
  have h1 : ∀ i, i < q + 1 → (aP i : Shell p) * zP i ^ (q + 1) = aP i := fun i hi => by
    have hf := Shell.Prime.fermat hp (zP_ne_zero hq hi)
    rw [pred_eq hq] at hf
    rw [hf, Shell.mul_one]
  have hS : Shell.sumRange (fun i => (aP i : Shell p)) (q + 1) + aP (q + 1) = -1 :=
    (congrArg (Shell.sumRange (fun i => (aP i : Shell p))) hq).trans (aP_sum hq hp hodd)
  have hK : (aP (q + 1) : Shell p) = Shell.ofNat (K p) := by
    show (-1 : Shell p) ^ (q + 1) * DS (q + 1) = Shell.ofNat (K p)
    rw [Shell.pow_succ, neg_one_pow_q hq hodd, neg_one_sq, Shell.one_mul]
    exact (left_factorial_is_derangement (q := q + 1) hq hodd).symm
  rw [e, Shell.sum_congr (q + 1) h1, zP_last hq, Shell.pow_succ, Shell.mul_zero, Shell.mul_zero,
    Shell.add_zero] at hM
  rw [hM, hK] at hS
  exact eq_add_of_neg_add hS

theorem pow_p_of_ne {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) {z : Shell p} (hz : z ≠ 0) :
    z ^ p = z := by
  have h := Shell.Prime.fermat hp hz
  rw [pred_eq hq] at h
  have e : z ^ p = z ^ (q + 1) * z := congrArg (fun n => z ^ n) hq.symm
  rw [e, h, Shell.one_mul]

theorem zero_pow_p {q : Nat} (hq : q + 2 = p) : (0 : Shell p) ^ p = 0 := by
  have e : (0 : Shell p) ^ p = 0 ^ (q + 1) * 0 := congrArg (fun n => (0 : Shell p) ^ n) hq.symm
  rw [e, Shell.mul_zero]

/-- `Σ_{n<p} z^n = 1` for a residue `z ≠ 1` of a prime shell. -/
theorem geom_one (hp : FRC.Nat.isPrime p) {z : Shell p} (hz1 : z ≠ 1) (hzp : z ^ p = z) :
    Shell.sumRange (fun n => z ^ n) p = 1 := by
  have h := Shell.geom_sum_mul z p
  rw [hzp] at h
  have hne : z + -1 ≠ 0 := fun e => hz1 (Shell.Prime.eq_of_sub_eq_zero e)
  exact Shell.Prime.mul_left_cancel hp hne
    (by rw [Shell.mul_one, Shell.mul_comm (z + -1) (Shell.sumRange (fun n => z ^ n) p)]; exact h)

theorem bell_sum_alg {S0 x y T Kk : Shell p} (h1 : -T = S0 + y) (h2 : S0 + x + y = -1) (h3 : x = Kk + -1) :
    T = Kk := by
  have e1 : S0 + y = -1 + -x := by
    calc S0 + y = (S0 + y) + (x + -x) := by rw [Shell.add_neg, Shell.add_zero]
      _ = (S0 + x) + (y + -x) := Shell.add_add_add_comm S0 y x (-x)
      _ = (S0 + x + y) + -x := (Shell.add_assoc (S0 + x) y (-x)).symm
      _ = -1 + -x := by rw [h2]
  have e2 : -1 + -x = -Kk := by
    rw [h3, Shell.neg_add_rev, Shell.neg_neg, Shell.add_left_comm (-1) (-Kk) 1, Shell.neg_add, Shell.add_zero]
  have e4 : -(-T) = -(-Kk) := congrArg (fun z => -z) (h1.trans (e1.trans e2))
  rw [Shell.neg_neg, Shell.neg_neg] at e4
  exact e4

/-- 24:E2, the second consequence: `Σ_{n<p} B n = K p` on the shell. -/
theorem bell_sum {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) :
    Shell.sumRange (fun n => (Shell.ofNat (bell n) : Shell p)) p = Shell.ofNat (K p) := by
  have hA : Shell.sumRange (fun n => Shell.sumRange (fun i => (aP i : Shell p) * zP i ^ n) p) p =
      -Shell.sumRange (fun n => (Shell.ofNat (bell n) : Shell p)) p := by
    rw [Shell.sum_congr p (fun n hn => moments_bell hq hp hodd hn), Shell.sum_neg]
  have hsw : Shell.sumRange (fun n => Shell.sumRange (fun i => (aP i : Shell p) * zP i ^ n) p) p =
      Shell.sumRange (fun i => Shell.sumRange (fun n => (aP i : Shell p) * zP i ^ n) p) p :=
    sum_swap (fun n i => (aP i : Shell p) * zP i ^ n) p p
  have hB : Shell.sumRange (fun i => Shell.sumRange (fun n => (aP i : Shell p) * zP i ^ n) p) p =
      Shell.sumRange (fun i => (aP i : Shell p) * Shell.sumRange (fun n => (zP i : Shell p) ^ n) p) p :=
    Shell.sum_congr p (fun i _ => Shell.sum_mul_left (fun n => (zP i : Shell p) ^ n) (aP i) p)
  have e : Shell.sumRange (fun i => (aP i : Shell p) * Shell.sumRange (fun n => (zP i : Shell p) ^ n) p) p =
      Shell.sumRange (fun i => (aP i : Shell p) * Shell.sumRange (fun n => (zP i : Shell p) ^ n) p) q +
      aP q * Shell.sumRange (fun n => (zP q : Shell p) ^ n) p +
      aP (q + 1) * Shell.sumRange (fun n => (zP (q + 1) : Shell p) ^ n) p :=
    congrArg (Shell.sumRange (fun i => (aP i : Shell p) * Shell.sumRange (fun n => (zP i : Shell p) ^ n) p))
      hq.symm
  have h1 : ∀ i, i < q → (aP i : Shell p) * Shell.sumRange (fun n => (zP i : Shell p) ^ n) p = aP i :=
    fun i hi => by
      rw [geom_one hp (zP_ne_one hq hi) (pow_p_of_ne hq hp (zP_ne_zero hq (Nat.lt_succ_of_lt hi))),
        Shell.mul_one]
  have h2 : Shell.sumRange (fun n => (zP q : Shell p) ^ n) p = 0 := by
    have h1' : ∀ n, n < p → (zP q : Shell p) ^ n = 1 := fun n _ => by rw [zP_q hq, Shell.one_pow]
    rw [Shell.sum_congr p h1', sum_one]
    exact ofNat_self
  have h3 : Shell.sumRange (fun n => (zP (q + 1) : Shell p) ^ n) p = 1 := by
    rw [zP_last hq]
    exact geom_one hp (fun h => Shell.Prime.one_ne_zero hp h.symm) (zero_pow_p hq)
  have hG : Shell.sumRange (fun i => (aP i : Shell p) * Shell.sumRange (fun n => (zP i : Shell p) ^ n) p) p =
      Shell.sumRange (fun i => (aP i : Shell p)) q + aP (q + 1) := by
    rw [e, Shell.sum_congr q h1, h2, h3, Shell.mul_zero, Shell.add_zero, Shell.mul_one]
  have hS : Shell.sumRange (fun i => (aP i : Shell p)) q + aP q + aP (q + 1) = -1 :=
    (congrArg (Shell.sumRange (fun i => (aP i : Shell p))) hq).trans (aP_sum hq hp hodd)
  have hq1 : (aP q : Shell p) = Shell.ofNat (K p) + -1 := by
    have hK : (Shell.ofNat (K p) : Shell p) = DS (q + 1) := left_factorial_is_derangement (q := q + 1) hq hodd
    have hD : (DS (q + 1) : Shell p) = Shell.ofNat (q + 1) * DS q + (-1 : Shell p) ^ (q + 1) := rfl
    show (-1 : Shell p) ^ q * DS q = Shell.ofNat (K p) + -1
    rw [hK, hD, ofNat_q hq, Shell.pow_succ, neg_one_pow_q hq hodd, neg_one_sq, Shell.neg_one_mul, Shell.add_assoc,
      Shell.add_neg, Shell.add_zero]
  exact bell_sum_alg (hA.symm.trans (hsw.trans (hB.trans hG))) hS hq1

end Kurepa

end FRC
