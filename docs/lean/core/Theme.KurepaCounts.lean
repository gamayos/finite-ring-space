import FrcCore.Theme.Kurepa

/-!
# FrcCore.Theme.KurepaCounts — the counts behind the left factorial on a shell (24-kurepa)

On a shell of odd cardinality `p = q + 1` the left factorial `K p`, the factorials and the numbers `D n` of permutations
with no fixed state are residues of the shell. The cut law `K p = K n + (-1)^n n! D m` holds at every cut
`n + m = q`. At `n = 0` it is `K p = D q` (24:D1), and with `P (-n-1) = (-1)^n D n` it is the vector of 24:E1.
`D p = -1` (24:D2) and `D (n + p) = -D n` (24:D6). The shell has exactly one vector with `P (z - 1) = 1 + z P z`,
and `n! P n = K p - K n` (24:E1). No primality is used: every statement holds on every odd cardinality. No axioms.
-/

namespace FRC

namespace Kurepa

variable {p : Nat} [Pos p]

theorem ofNat_add' (x y : Nat) : (Shell.ofNat x : Shell p) + Shell.ofNat y = Shell.ofNat (x + y) :=
  Shell.ext (by
    show ((x % p) + (y % p)) % p = (x + y) % p
    exact (FRC.Nat.add_mod x y p Shell.hp).symm)

theorem ofNat_mul' (x y : Nat) : (Shell.ofNat x : Shell p) * Shell.ofNat y = Shell.ofNat (x * y) :=
  Shell.ext (by
    show ((x % p) * (y % p)) % p = (x * y) % p
    exact (FRC.Nat.mul_mod x y p Shell.hp).symm)

theorem ofNat_self : (Shell.ofNat p : Shell p) = 0 :=
  Shell.ext (by
    show p % p = 0
    exact FRC.Nat.mod_self p Shell.hp)

/-- `n!` read on the shell. -/
def factS : Nat → Shell p
  | 0 => 1
  | n + 1 => Shell.ofNat (n + 1) * factS n

/-- The left factorial `K n` read on the shell. -/
def KS : Nat → Shell p
  | 0 => 0
  | n + 1 => KS n + factS n

/-- The number `D n` of permutations on `n` states with no fixed state, read on the shell:
`D 0 = 1`, `D (n + 1) = (n + 1) D n + (-1)^(n + 1)`. -/
def DS : Nat → Shell p
  | 0 => 1
  | n + 1 => Shell.ofNat (n + 1) * DS n + (-1 : Shell p) ^ (n + 1)

theorem factS_eq : ∀ n, (factS n : Shell p) = Shell.ofNat (fact n)
  | 0 => rfl
  | n + 1 => by
    show Shell.ofNat (n + 1) * factS n = Shell.ofNat ((n + 1) * fact n)
    rw [factS_eq n, ofNat_mul']

theorem KS_eq : ∀ n, (KS n : Shell p) = Shell.ofNat (K n)
  | 0 => rfl
  | n + 1 => by
    show KS n + factS n = Shell.ofNat (K n + fact n)
    rw [KS_eq n, factS_eq n, ofNat_add']

/-! ### Signs on an odd shell -/

theorem neg_one_pow_odd (hodd : p % 2 = 1) : (-1 : Shell p) ^ p = -1 := by
  rw [Shell.neg_one_pow]
  exact ite_eq_right (by rw [hodd]; exact fun e => Nat.noConfusion e)

theorem neg_one_sq : (-1 : Shell p) * -1 = 1 := by
  rw [Shell.neg_mul_neg, Shell.one_mul]

/-- If `a` times `-1` is `-1`, then `a = 1`. -/
theorem eq_one_of_mul_neg_one {a : Shell p} (h : a * -1 = -1) : a = 1 := by
  have e : a * -1 * -1 = -1 * -1 := congrArg (fun x => x * -1) h
  rw [Shell.mul_assoc, neg_one_sq, Shell.mul_one] at e
  exact e

/-- The signs of the two sides of a cut multiply to one: `(-1)^n (-1)^(m+1) = 1` when `n + (m + 1) + 1 = p`. -/
theorem sign_cut (hodd : p % 2 = 1) {n m : Nat} (h : n + (m + 1) + 1 = p) :
    (-1 : Shell p) ^ n * (-1) ^ (m + 1) = 1 := by
  apply eq_one_of_mul_neg_one
  have e : (-1 : Shell p) ^ (n + (m + 1) + 1) = (-1) ^ n * (-1) ^ (m + 1) * -1 := by
    rw [Shell.pow_succ, Shell.pow_add]
  rw [← e, h]
  exact neg_one_pow_odd hodd

/-! ### Two identities of the ring -/

theorem ring_one (a c f d : Shell p) : a * -1 * (c * f) * d = a * f * (-c * d) := by
  have l : a * -1 * (c * f) * d = -(a * (c * (f * d))) := by
    rw [← Shell.mul_neg a 1, Shell.mul_one, ← Shell.neg_mul a (c * f), ← Shell.neg_mul (a * (c * f)) d,
      Shell.mul_assoc a (c * f) d, Shell.mul_assoc c f d]
  have r : a * f * (-c * d) = -(a * (c * (f * d))) := by
    rw [← Shell.neg_mul c d, ← Shell.mul_neg (a * f) (c * d), Shell.mul_assoc a f (c * d),
      Shell.mul_left_comm f c d]
  rw [l, r]

theorem ring_two (a f b : Shell p) (hab : a * b = 1) : a * f * b = f := by
  rw [Shell.mul_assoc, Shell.mul_comm f b, ← Shell.mul_assoc, hab, Shell.one_mul]

/-! ### The cut law -/

/-- The cut, on a shell: `K n + (-1)^n n! D m`. -/
def cut (n m : Nat) : Shell p := KS n + (-1 : Shell p) ^ n * factS n * DS m

/-- Moving the cut by one state does not change it: `cut (n + 1) m = cut n (m + 1)` when `n + m + 2 = p`. -/
theorem cut_step (hodd : p % 2 = 1) {n m : Nat} (h : n + (m + 1) + 1 = p) :
    (cut (n + 1) m : Shell p) = cut n (m + 1) := by
  have hc : (Shell.ofNat (m + 1) : Shell p) = -Shell.ofNat (n + 1) := by
    apply Shell.eq_neg_of_add_eq_zero
    rw [ofNat_add']
    have e : m + 1 + (n + 1) = p := by
      rw [Nat.add_comm (m + 1) (n + 1), Nat.add_assoc n 1 (m + 1), Nat.add_comm 1 (m + 1)]; exact h
    rw [e]
    exact ofNat_self
  show KS n + factS n + (-1 : Shell p) ^ (n + 1) * (Shell.ofNat (n + 1) * factS n) * DS m
    = KS n + (-1 : Shell p) ^ n * factS n * (Shell.ofNat (m + 1) * DS m + (-1 : Shell p) ^ (m + 1))
  rw [Shell.pow_succ, ring_one, Shell.left_distrib, ring_two _ _ _ (sign_cut hodd h), hc, Shell.add_assoc,
    Shell.add_comm (factS n)]

/-- The cut is the same at every place: `cut n m = D (n + m)` when `n + m + 1 = p`. -/
theorem cut_eq (hodd : p % 2 = 1) : ∀ n m : Nat, n + m + 1 = p → (cut n m : Shell p) = DS (n + m)
  | 0, m, _ => by
    show (0 : Shell p) + (1 : Shell p) * 1 * DS m = DS (0 + m)
    rw [Shell.zero_add, Shell.mul_one, Shell.one_mul, Nat.zero_add]
  | n + 1, m, h => by
    have h' : n + (m + 1) + 1 = p := by
      rw [← h, Nat.add_assoc n 1 m, Nat.add_comm 1 m]
    rw [cut_step hodd h', cut_eq hodd n (m + 1) (by exact h')]
    have e : n + (m + 1) = n + 1 + m := by rw [Nat.add_assoc n 1 m, Nat.add_comm 1 m]
    rw [e]

/-- At the last place the cut is the left factorial of the shell's cardinality: `cut q 0 = K (q + 1)`. -/
theorem cut_last {q : Nat} (hq : q + 1 = p) (hodd : p % 2 = 1) : (cut q 0 : Shell p) = KS (q + 1) := by
  have hs : (-1 : Shell p) ^ q = 1 := by
    apply eq_one_of_mul_neg_one
    rw [← Shell.pow_succ, hq]
    exact neg_one_pow_odd hodd
  show KS q + (-1 : Shell p) ^ q * factS q * (1 : Shell p) = KS q + factS q
  rw [hs, Shell.one_mul, Shell.mul_one]

/-- 24:E1 (iii), the cut law on every odd shell: `K p = K n + (-1)^n n! D m` at every cut `n + m + 1 = p`. -/
theorem cut_law {q : Nat} (hq : q + 1 = p) (hodd : p % 2 = 1) {n m : Nat} (h : n + m + 1 = p) :
    (Shell.ofNat (K p) : Shell p) = KS n + (-1 : Shell p) ^ n * factS n * DS m := by
  have e1 : (cut n m : Shell p) = DS (n + m) := cut_eq hodd n m h
  have e2 : (cut q 0 : Shell p) = DS (q + 0) := cut_eq hodd q 0 (by rw [Nat.add_zero]; exact hq)
  have e3 : n + m = q + 0 := by
    have : n + m + 1 = q + 1 := h.trans hq.symm
    exact Nat.succ.inj this
  have ek : (KS p : Shell p) = KS (q + 1) := congrArg (fun k => (KS k : Shell p)) hq.symm
  rw [← KS_eq, ek, ← cut_last hq hodd, e2, ← e3, ← e1]
  rfl

/-- 24:D1 on every odd shell: `K p = D (p - 1)`. -/
theorem left_factorial_is_derangement {q : Nat} (hq : q + 1 = p) (hodd : p % 2 = 1) :
    (Shell.ofNat (K p) : Shell p) = DS q := by
  have e2 : (cut q 0 : Shell p) = DS (q + 0) := cut_eq hodd q 0 (by rw [Nat.add_zero]; exact hq)
  have ek : (KS p : Shell p) = KS (q + 1) := congrArg (fun k => (KS k : Shell p)) hq.symm
  rw [← KS_eq, ek, ← cut_last hq hodd, e2]
  rfl

/-- 24:D2 on every odd shell: `D p = -1`. -/
theorem derangement_self {q : Nat} (hq : q + 1 = p) (hodd : p % 2 = 1) : (DS (q + 1) : Shell p) = -1 := by
  show Shell.ofNat (q + 1) * DS q + (-1 : Shell p) ^ (q + 1) = -1
  rw [hq, ofNat_self, Shell.zero_mul, Shell.zero_add]
  exact neg_one_pow_odd hodd

theorem ofNat_add_self' (n : Nat) : (Shell.ofNat (n + p) : Shell p) = Shell.ofNat n := by
  rw [← ofNat_add', ofNat_self, Shell.add_zero]

/-- 24:D6 on every odd shell: `D (n + p) = -D n`. -/
theorem derangement_antiperiodic {q : Nat} (hq : q + 1 = p) (hodd : p % 2 = 1) :
    ∀ n, (DS (n + p) : Shell p) = -DS n
  | 0 => by
    have ek : (DS p : Shell p) = DS (q + 1) := congrArg (fun k => (DS k : Shell p)) hq.symm
    rw [Nat.zero_add, ek]
    exact derangement_self hq hodd
  | n + 1 => by
    have e : n + 1 + p = n + p + 1 := by rw [Nat.add_assoc n 1 p, Nat.add_comm 1 p]; rfl
    rw [e]
    show Shell.ofNat (n + p + 1) * DS (n + p) + (-1 : Shell p) ^ (n + p + 1)
      = -(Shell.ofNat (n + 1) * DS n + (-1 : Shell p) ^ (n + 1))
    have e2 : n + p + 1 = n + 1 + p := e.symm
    rw [derangement_antiperiodic hq hodd n, e2, ofNat_add_self', Shell.pow_add, neg_one_pow_odd hodd,
      ← Shell.mul_neg, ← Shell.mul_neg, Shell.mul_one, Shell.neg_add_rev]

/-- 24:E1 (ii), the vector read downward: with `P (-n-1) = (-1)^n D n`, the equation `P (z - 1) = 1 + z P z`
holds at `z = -(n + 1)`. -/
theorem vector_down (n : Nat) :
    ((-1 : Shell p) ^ (n + 1) * DS (n + 1) : Shell p)
      = 1 + -Shell.ofNat (n + 1) * ((-1 : Shell p) ^ n * DS n) := by
  show (-1 : Shell p) ^ (n + 1) * (Shell.ofNat (n + 1) * DS n + (-1 : Shell p) ^ (n + 1))
      = 1 + -Shell.ofNat (n + 1) * ((-1 : Shell p) ^ n * DS n)
  have sq : (-1 : Shell p) ^ (n + 1) * (-1 : Shell p) ^ (n + 1) = 1 := by
    rw [← Shell.mul_pow, neg_one_sq, Shell.one_pow]
  have t : (-1 : Shell p) ^ (n + 1) * (Shell.ofNat (n + 1) * DS n)
      = -Shell.ofNat (n + 1) * ((-1 : Shell p) ^ n * DS n) := by
    rw [Shell.pow_succ, ← Shell.mul_neg ((-1 : Shell p) ^ n) 1, Shell.mul_one,
      ← Shell.neg_mul ((-1 : Shell p) ^ n) (Shell.ofNat (n + 1) * DS n),
      ← Shell.neg_mul (Shell.ofNat (n + 1)) ((-1 : Shell p) ^ n * DS n),
      Shell.mul_left_comm ((-1 : Shell p) ^ n) (Shell.ofNat (n + 1)) (DS n)]
  rw [Shell.left_distrib, sq, t, Shell.add_comm]

/-- 24:F1, the witness: the alternating sum of the factorials vanishes on the shell of 13 states. -/
def AS : Nat → Shell p
  | 0 => 0
  | n + 1 => AS n + (-1 : Shell p) ^ n * factS n

/-- 24:F1: on the shell of 13 states the alternating sum of the factorials is zero. -/
theorem alternating_sum_13 : (AS 13 : Shell 13) = 0 := by decide

/-! ### One vector (24:E1)

A vector on a shell is a function `P` on its residues with `P (z - 1) = 1 + z P z` at every residue `z`. At `z = 0`
the equation gives `P (-1) = 1`, and it then gives `P (-(n + 2))` from `P (-(n + 1))`. Every residue is `-(n + 1)` for
some count `n`, so two vectors are equal. The values on the way down are `P (-(n + 1)) = (-1)^n D n`, and these values
form a vector, so the shell has exactly one. `P 0 = K p` on a shell of odd cardinality, and on the way up
`n! P n = P 0 - K n` at every count `n`: the formula `P n = (K p - K n) / n!` without the division. -/

/-- The equation of the vector of 24:E1: `P (z - 1) = 1 + z P z` at every residue `z` of the shell. -/
def IsVector (P : Shell p → Shell p) : Prop := ∀ z : Shell p, P (z + -1) = 1 + z * P z

theorem neg_ofNat_succ (n : Nat) : (-(Shell.ofNat (n + 1)) : Shell p) = -Shell.ofNat n + -1 := by
  rw [← Shell.neg_add_rev]
  exact congrArg (fun x => -x) (ofNat_add' n 1).symm

/-- Every residue of the shell is `-(n + 1)` for some count `n`. -/
theorem exists_neg_succ (z : Shell p) : ∃ n, z = -(Shell.ofNat (n + 1) : Shell p) := by
  have hz : z = -(Shell.ofNat (-z).val : Shell p) := by rw [Shell.ofNat_val, Shell.neg_neg]
  cases h : (-z).val with
  | zero =>
    refine ⟨p - 1, ?_⟩
    rw [h] at hz
    rw [FRC.Nat.sub_add_cancel Shell.hp, ofNat_self, Shell.neg_zero]
    exact hz.trans Shell.neg_zero
  | succ k =>
    rw [h] at hz
    exact ⟨k, hz⟩

theorem vector_chain {P Q : Shell p → Shell p} (hP : IsVector P) (hQ : IsVector Q) :
    ∀ n, P (-(Shell.ofNat (n + 1))) = Q (-(Shell.ofNat (n + 1)))
  | 0 => by
    have e : (-(Shell.ofNat (0 + 1)) : Shell p) = 0 + -1 := (Shell.zero_add (-1)).symm
    rw [e, hP 0, hQ 0, Shell.zero_mul, Shell.zero_mul]
  | n + 1 => by
    rw [neg_ofNat_succ (n + 1), hP (-(Shell.ofNat (n + 1))), hQ (-(Shell.ofNat (n + 1))), vector_chain hP hQ n]

/-- **24:E1, the uniqueness.** Two vectors of a shell are equal: the equation `P (z - 1) = 1 + z P z` has at most one
solution. -/
theorem vector_unique {P Q : Shell p → Shell p} (hP : IsVector P) (hQ : IsVector Q) (z : Shell p) : P z = Q z := by
  obtain ⟨n, hn⟩ := exists_neg_succ z
  rw [hn]
  exact vector_chain hP hQ n

/-- 24:E1: the values of a vector on the way down are `P (-(n + 1)) = (-1)^n D n`. -/
theorem vector_values {P : Shell p → Shell p} (hP : IsVector P) :
    ∀ n, P (-(Shell.ofNat (n + 1))) = (-1 : Shell p) ^ n * DS n
  | 0 => by
    have e : (-(Shell.ofNat (0 + 1)) : Shell p) = 0 + -1 := (Shell.zero_add (-1)).symm
    rw [e, hP 0, Shell.zero_mul, Shell.add_zero]
    exact (Shell.one_mul 1).symm
  | n + 1 => by
    rw [neg_ofNat_succ (n + 1), hP (-(Shell.ofNat (n + 1))), vector_values hP n]
    exact (vector_down n).symm

/-- The vector of the shell: at `z = -(n + 1)`, with `n` the residue of `-z - 1`, its value is `(-1)^n D n`. -/
def vectorP (z : Shell p) : Shell p := (-1 : Shell p) ^ (-z + -1).val * DS (-z + -1).val

theorem ofNat_succ_sub_one (n : Nat) : (Shell.ofNat (n + 1) : Shell p) + -1 = Shell.ofNat n := by
  have h1 : (Shell.ofNat 1 : Shell p) + -1 = 0 := Shell.add_neg 1
  rw [← ofNat_add' n 1, Shell.add_assoc, h1, Shell.add_zero]

/-- **24:E1, the existence.** The values `(-1)^n D n` at `-(n + 1)` form a vector of the shell. -/
theorem vectorP_isVector : IsVector (vectorP : Shell p → Shell p) := fun z => by
  have ha : -(z + -1) + -1 = -z := by
    rw [Shell.neg_add_rev, Shell.neg_neg, Shell.add_assoc, Shell.add_neg, Shell.add_zero]
  show (-1 : Shell p) ^ (-(z + -1) + -1).val * DS (-(z + -1) + -1).val = 1 + z * vectorP z
  rw [ha]
  have hz : z = -(Shell.ofNat (-z).val : Shell p) := by rw [Shell.ofNat_val, Shell.neg_neg]
  cases h : (-z).val with
  | zero =>
    rw [h] at hz
    have hz0 : z = 0 := hz.trans Shell.neg_zero
    rw [hz0, Shell.zero_mul, Shell.add_zero]
    exact Shell.one_mul 1
  | succ j =>
    have hlt : (-z).val < p := (-z).lt
    rw [h] at hlt
    have hj : j < p := Nat.lt_of_succ_lt hlt
    have hidx : (-z + -1).val = j := by
      have e : -z = (Shell.ofNat (j + 1) : Shell p) := by rw [← h, Shell.ofNat_val]
      rw [e, ofNat_succ_sub_one]
      exact FRC.Nat.mod_eq_of_lt hj
    rw [h] at hz
    show (-1 : Shell p) ^ (j + 1) * DS (j + 1) = 1 + z * ((-1 : Shell p) ^ (-z + -1).val * DS (-z + -1).val)
    rw [hidx, hz]
    exact vector_down j

/-- **24:E1, one vector.** A function on the shell is a vector exactly when it is the vector `vectorP`. -/
theorem vector_iff {P : Shell p → Shell p} : IsVector P ↔ ∀ z, P z = vectorP z :=
  ⟨fun hP z => vector_unique hP vectorP_isVector z,
   fun h z => by rw [h (z + -1), h z]; exact vectorP_isVector z⟩

/-- 24:E1: on a shell of odd cardinality a vector has `P 0 = K p`. -/
theorem vector_zero {q : Nat} (hq : q + 1 = p) (hodd : p % 2 = 1) {P : Shell p → Shell p} (hP : IsVector P) :
    P 0 = Shell.ofNat (K p) := by
  have h0 : (0 : Shell p) = -(Shell.ofNat (q + 1)) := by
    rw [hq, ofNat_self, Shell.neg_zero]
  have hs : (-1 : Shell p) ^ q = 1 := by
    apply eq_one_of_mul_neg_one
    rw [← Shell.pow_succ, hq]
    exact neg_one_pow_odd hodd
  have hv := vector_values hP q
  rw [← h0, hs, Shell.one_mul] at hv
  exact hv.trans (left_factorial_is_derangement hq hodd).symm

/-- **24:E1, the formula.** A vector has `n! P n = P 0 - K n` at every count `n`. -/
theorem vector_formula {P : Shell p → Shell p} (hP : IsVector P) :
    ∀ n, factS n * P (Shell.ofNat n) = P 0 + -KS n
  | 0 => by
    show (1 : Shell p) * P 0 = P 0 + -0
    rw [Shell.one_mul, Shell.neg_zero, Shell.add_zero]
  | n + 1 => by
    have e : (Shell.ofNat n : Shell p) = Shell.ofNat (n + 1) + -1 := by
      have h1 : (Shell.ofNat 1 : Shell p) + -1 = 0 := Shell.add_neg 1
      rw [← ofNat_add' n 1, Shell.add_assoc, h1, Shell.add_zero]
    have step : P (Shell.ofNat n) = 1 + Shell.ofNat (n + 1) * P (Shell.ofNat (n + 1)) := by
      have h := hP (Shell.ofNat (n + 1))
      rw [← e] at h
      exact h
    have h1 : Shell.ofNat (n + 1) * P (Shell.ofNat (n + 1)) = P (Shell.ofNat n) + -1 := by
      rw [step, Shell.add_comm 1, Shell.add_assoc, Shell.add_neg, Shell.add_zero]
    show Shell.ofNat (n + 1) * factS n * P (Shell.ofNat (n + 1)) = P 0 + -(KS n + factS n)
    rw [Shell.mul_comm (Shell.ofNat (n + 1)) (factS n), Shell.mul_assoc, h1, Shell.left_distrib,
      vector_formula hP n, Shell.neg_add_rev, Shell.add_assoc, ← Shell.mul_neg, Shell.mul_one]

/-- **24:E1, the formula on an odd shell.** `n! P n = K p - K n` at every count `n`. -/
theorem vector_formula_K {q : Nat} (hq : q + 1 = p) (hodd : p % 2 = 1) {P : Shell p → Shell p} (hP : IsVector P)
    (n : Nat) : factS n * P (Shell.ofNat n) = Shell.ofNat (K p) + -KS n := by
  rw [vector_formula hP n, vector_zero hq hodd hP]

/-! ### The second order (24:D4): the cut law under a multiplier

On the shell of `M` states let `t` be a residue with `t * N = 0`. The cut law of the cardinality `N` then holds
after multiplication by `t`. With `M = N * N` and `t = N` this is the count `D N` modulo `N²`. -/

section second

variable {M : Nat} [Pos M]

theorem neg_one_pow_odd' {N : Nat} (hodd : N % 2 = 1) : (-1 : Shell M) ^ N = -1 := by
  rw [Shell.neg_one_pow]
  exact ite_eq_right (by rw [hodd]; exact fun e => Nat.noConfusion e)

theorem sign_cut' {N : Nat} (hodd : N % 2 = 1) {n m : Nat} (h : n + (m + 1) + 1 = N) :
    (-1 : Shell M) ^ n * (-1) ^ (m + 1) = 1 := by
  apply eq_one_of_mul_neg_one
  have e : (-1 : Shell M) ^ (n + (m + 1) + 1) = (-1) ^ n * (-1) ^ (m + 1) * -1 := by
    rw [Shell.pow_succ, Shell.pow_add]
  rw [← e, h]
  exact neg_one_pow_odd' hodd

theorem ring_three (t a f c d : Shell M) : t * (a * f * (c * d)) = t * c * (a * f * d) := by
  rw [Shell.mul_left_comm (a * f) c d, ← Shell.mul_assoc t c (a * f * d)]

theorem ring_four (t a f c c' d : Shell M) (hc : t * c' = -(t * c)) :
    t * (a * f * (c' * d)) = t * (a * f * (-c * d)) := by
  rw [ring_three t a f c' d, hc, ← Shell.neg_mul (t * c) (a * f * d), ← ring_three t a f c d,
    ← Shell.neg_mul c d, ← Shell.mul_neg (a * f) (c * d), ← Shell.mul_neg t (a * f * (c * d))]

/-- Under the multiplier the cut moves by one state without change. -/
theorem tcut_step {N : Nat} (hodd : N % 2 = 1) {t : Shell M} (ht : t * Shell.ofNat N = 0) {n m : Nat}
    (h : n + (m + 1) + 1 = N) : t * (cut (n + 1) m : Shell M) = t * cut n (m + 1) := by
  have hc : t * (Shell.ofNat (m + 1) : Shell M) = -(t * Shell.ofNat (n + 1)) := by
    apply Shell.eq_neg_of_add_eq_zero
    rw [← Shell.left_distrib, ofNat_add']
    have e : m + 1 + (n + 1) = N := by
      rw [Nat.add_comm (m + 1) (n + 1), Nat.add_assoc n 1 (m + 1), Nat.add_comm 1 (m + 1)]; exact h
    rw [e]
    exact ht
  show t * (KS n + factS n + (-1 : Shell M) ^ (n + 1) * (Shell.ofNat (n + 1) * factS n) * DS m)
    = t * (KS n + (-1 : Shell M) ^ n * factS n * (Shell.ofNat (m + 1) * DS m + (-1 : Shell M) ^ (m + 1)))
  rw [Shell.pow_succ, ring_one, Shell.left_distrib ((-1 : Shell M) ^ n * factS n),
    ring_two _ _ _ (sign_cut' hodd h),
    Shell.add_comm ((-1 : Shell M) ^ n * factS n * (Shell.ofNat (m + 1) * DS m)) (factS n),
    ← Shell.add_assoc (KS n) (factS n), Shell.left_distrib t, Shell.left_distrib t (KS n + factS n),
    ring_four t _ _ _ _ _ hc]

theorem tcut_eq {N : Nat} (hodd : N % 2 = 1) {t : Shell M} (ht : t * Shell.ofNat N = 0) :
    ∀ n m : Nat, n + m + 1 = N → t * (cut n m : Shell M) = t * DS (n + m)
  | 0, m, _ => by
    show t * ((0 : Shell M) + (1 : Shell M) * 1 * DS m) = t * DS (0 + m)
    rw [Shell.zero_add, Shell.mul_one, Shell.one_mul, Nat.zero_add]
  | n + 1, m, h => by
    have h' : n + (m + 1) + 1 = N := by
      rw [← h, Nat.add_assoc n 1 m, Nat.add_comm 1 m]
    rw [tcut_step hodd ht h', tcut_eq hodd ht n (m + 1) (by exact h')]
    have e : n + (m + 1) = n + 1 + m := by rw [Nat.add_assoc n 1 m, Nat.add_comm 1 m]
    rw [e]

theorem cut_last' {N q : Nat} (hq : q + 1 = N) (hodd : N % 2 = 1) : (cut q 0 : Shell M) = KS (q + 1) := by
  have hs : (-1 : Shell M) ^ q = 1 := by
    apply eq_one_of_mul_neg_one
    rw [← Shell.pow_succ, hq]
    exact neg_one_pow_odd' hodd
  show KS q + (-1 : Shell M) ^ q * factS q * (1 : Shell M) = KS q + factS q
  rw [hs, Shell.one_mul, Shell.mul_one]

end second

/-- 24:D4 on every odd cardinality: `D N = -1 + N K N` on the shell of `N²` states. -/
theorem derangement_second_order {N q : Nat} [Pos (N * N)] (hq : q + 1 = N) (hodd : N % 2 = 1) :
    (DS N : Shell (N * N)) = -1 + Shell.ofNat N * Shell.ofNat (K N) := by
  have ht : (Shell.ofNat N : Shell (N * N)) * Shell.ofNat N = 0 := by
    rw [ofNat_mul']; exact ofNat_self
  have e1 : (Shell.ofNat N : Shell (N * N)) * cut q 0 = Shell.ofNat N * DS (q + 0) :=
    tcut_eq hodd ht q 0 (by rw [Nat.add_zero]; exact hq)
  have e2 : (cut q 0 : Shell (N * N)) = KS (q + 1) := cut_last' hq hodd
  have eD : (DS N : Shell (N * N)) = DS (q + 1) := congrArg (fun k => (DS k : Shell (N * N))) hq.symm
  have eK : (KS (q + 1) : Shell (N * N)) = KS N := congrArg (fun k => (KS k : Shell (N * N))) hq
  have eq1 : (Shell.ofNat (q + 1) : Shell (N * N)) = Shell.ofNat N :=
    congrArg (fun k => (Shell.ofNat k : Shell (N * N))) hq
  have es : (-1 : Shell (N * N)) ^ (q + 1) = -1 := by rw [hq]; exact neg_one_pow_odd' hodd
  rw [eD]
  show Shell.ofNat (q + 1) * DS q + (-1 : Shell (N * N)) ^ (q + 1) = -1 + Shell.ofNat N * Shell.ofNat (K N)
  have e3 : (Shell.ofNat N : Shell (N * N)) * DS q = Shell.ofNat N * Shell.ofNat (K N) := by
    have e4 : (Shell.ofNat N : Shell (N * N)) * DS (q + 0) = Shell.ofNat N * DS q := rfl
    rw [← e4, ← e1, e2, eK, KS_eq]
  rw [eq1, e3, es, Shell.add_comm]

end Kurepa

end FRC
