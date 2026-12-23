import FrcCore.Shell

/-!
# FrcCore.Theme.CycloSum — a commutative ring, its powers, and the sums over the shell (the fractal theme)

The first file of the fractal theme (42-fractal, 22 December 2026). The operators of 42-fractal act on the functions on
a shell `𝔽_p` with values in a commutative ring `R`: the cyclotomic field `ℚ(ζ_p)` of the paper, or a prime field
`𝔽_q` with `q ≡ 1 (mod p)`, the laboratory's arithmetic device. This file holds the ring (`CRing`, equality, no
quotient), its powers `rpow` and its numerals `rnat`, the sums `rsum` over `l < n`, and the sums `ssum` over the `p`
residues of the shell: the single term, the exchange of two sums, and the reindexing by a bijection of the shell, proved
with indicator sums so that no function extensionality enters. No axioms.
-/

namespace FRC
namespace Cyclo

/-- A commutative ring with equality. -/
class CRing (R : Type) extends Add R, Mul R, Neg R where
  zero : R
  one : R
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, zero + a = a
  add_neg : ∀ a : R, a + -a = zero
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, one * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c

variable {R : Type} [CRing R]

instance : OfNat R 0 := ⟨CRing.zero⟩
instance : OfNat R 1 := ⟨CRing.one⟩

namespace CR
theorem add_assoc (a b c : R) : a + b + c = a + (b + c) := CRing.add_assoc a b c
theorem add_comm (a b : R) : a + b = b + a := CRing.add_comm a b
theorem zero_add (a : R) : 0 + a = a := CRing.zero_add a
theorem add_neg (a : R) : a + -a = 0 := CRing.add_neg a
theorem mul_assoc (a b c : R) : a * b * c = a * (b * c) := CRing.mul_assoc a b c
theorem mul_comm (a b : R) : a * b = b * a := CRing.mul_comm a b
theorem one_mul (a : R) : 1 * a = a := CRing.one_mul a
theorem left_distrib (a b c : R) : a * (b + c) = a * b + a * c := CRing.left_distrib a b c

theorem add_zero (a : R) : a + 0 = a := by rw [add_comm]; exact zero_add a
theorem mul_one (a : R) : a * 1 = a := by rw [mul_comm]; exact one_mul a
theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
theorem neg_add (a : R) : -a + a = 0 := by rw [add_comm]; exact add_neg a
theorem add_left_comm (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]
theorem add_add_add_comm (a b c d : R) : a + b + (c + d) = a + c + (b + d) := by
  rw [add_assoc, add_left_comm b c d, ← add_assoc]
theorem mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]
theorem mul_mul_mul_comm (a b c d : R) : a * b * (c * d) = a * c * (b * d) := by
  rw [mul_assoc, mul_left_comm b c d, ← mul_assoc]
theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have e : -a + (a + b) = -a + (a + c) := congrArg (fun t => -a + t) h
  rw [← add_assoc, neg_add, zero_add, ← add_assoc, neg_add, zero_add] at e
  exact e
theorem add_right_cancel {a b c : R} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h; exact add_left_cancel h
theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h
theorem zero_mul (a : R) : 0 * a = 0 := by rw [mul_comm]; exact mul_zero a
theorem neg_unique {a b : R} (h : a + b = 0) : -a = b := by
  have e : a + -a = a + b := by rw [add_neg, h]
  exact add_left_cancel e
theorem neg_neg (a : R) : - -a = a := neg_unique (neg_add a)
theorem neg_zero : (-0 : R) = 0 := neg_unique (zero_add 0)
theorem neg_add_rev (a b : R) : -(a + b) = -a + -b := by
  apply neg_unique
  rw [add_add_add_comm, add_neg, add_neg, zero_add]
theorem neg_mul (a b : R) : -(a * b) = -a * b := by
  apply neg_unique; rw [← right_distrib, add_neg, zero_mul]
theorem mul_neg (a b : R) : -(a * b) = a * -b := by
  apply neg_unique; rw [← left_distrib, add_neg, mul_zero]
theorem neg_mul_neg (a b : R) : -a * -b = a * b := by rw [← mul_neg, ← neg_mul, neg_neg]
theorem neg_one_mul (a : R) : -1 * a = -a := by rw [← neg_mul, one_mul]
theorem eq_of_sub_eq_zero {a b : R} (h : a + -b = 0) : a = b := by
  have e : a + -b + b = 0 + b := by rw [h]
  rw [add_assoc, neg_add, add_zero, zero_add] at e; exact e
end CR

/-! ## Powers and numerals -/

/-- `x ^ n` in the ring. -/
def rpow (x : R) : Nat → R
  | 0 => 1
  | n + 1 => rpow x n * x

theorem rpow_zero (x : R) : rpow x 0 = 1 := rfl
theorem rpow_succ (x : R) (n : Nat) : rpow x (n + 1) = rpow x n * x := rfl
theorem rpow_one (x : R) : rpow x 1 = x := by rw [rpow_succ, rpow_zero, CR.one_mul]
theorem rpow_add (x : R) (m : Nat) : ∀ n, rpow x (m + n) = rpow x m * rpow x n
  | 0 => by rw [Nat.add_zero, rpow_zero, CR.mul_one]
  | n + 1 => by rw [← Nat.add_assoc, rpow_succ, rpow_add x m n, rpow_succ, CR.mul_assoc]
theorem rpow_mul (x : R) (m : Nat) : ∀ n, rpow x (m * n) = rpow (rpow x m) n
  | 0 => rfl
  | n + 1 => by rw [Nat.mul_succ, rpow_add, rpow_mul x m n, rpow_succ]
theorem one_rpow : ∀ n, rpow (1 : R) n = 1
  | 0 => rfl
  | n + 1 => by rw [rpow_succ, one_rpow n, CR.one_mul]

/-- The numeral `n` of the ring: `1 + ⋯ + 1`. -/
def rnat : Nat → R
  | 0 => 0
  | n + 1 => rnat n + 1

theorem rnat_zero : (rnat 0 : R) = 0 := rfl
theorem rnat_succ (n : Nat) : (rnat (n + 1) : R) = rnat n + 1 := rfl
theorem rnat_add (m : Nat) : ∀ n, (rnat (m + n) : R) = rnat m + rnat n
  | 0 => by rw [Nat.add_zero, rnat_zero, CR.add_zero]
  | n + 1 => by rw [← Nat.add_assoc, rnat_succ, rnat_add m n, rnat_succ, CR.add_assoc]

/-! ## Sums over `l < n` -/

/-- `Σ_{l<n} f l`. -/
def rsum (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => rsum f n + f n

theorem rsum_zero (f : Nat → R) : rsum f 0 = 0 := rfl
theorem rsum_succ (f : Nat → R) (n : Nat) : rsum f (n + 1) = rsum f n + f n := rfl

theorem rsum_congr {f h : Nat → R} : ∀ (n : Nat), (∀ l, l < n → f l = h l) → rsum f n = rsum h n
  | 0, _ => rfl
  | n + 1, e => by
    rw [rsum_succ, rsum_succ, rsum_congr n (fun l hl => e l (Nat.lt_succ_of_lt hl)), e n (Nat.lt_succ_self n)]

theorem rsum_add (f h : Nat → R) : ∀ n, rsum (fun l => f l + h l) n = rsum f n + rsum h n
  | 0 => by rw [rsum_zero, rsum_zero, rsum_zero, CR.add_zero]
  | n + 1 => by rw [rsum_succ, rsum_succ, rsum_succ, rsum_add f h n, CR.add_add_add_comm]

theorem rsum_mul_left (c : R) (f : Nat → R) : ∀ n, rsum (fun l => c * f l) n = c * rsum f n
  | 0 => by rw [rsum_zero, rsum_zero, CR.mul_zero]
  | n + 1 => by rw [rsum_succ, rsum_succ, rsum_mul_left c f n, CR.left_distrib]

theorem rsum_mul_right (f : Nat → R) (c : R) : ∀ n, rsum (fun l => f l * c) n = rsum f n * c
  | 0 => by rw [rsum_zero, rsum_zero, CR.zero_mul]
  | n + 1 => by rw [rsum_succ, rsum_succ, rsum_mul_right f c n, CR.right_distrib]

theorem rsum_neg (f : Nat → R) : ∀ n, rsum (fun l => -(f l)) n = -(rsum f n)
  | 0 => by rw [rsum_zero, rsum_zero, CR.neg_zero]
  | n + 1 => by rw [rsum_succ, rsum_succ, rsum_neg f n, CR.neg_add_rev]

theorem rsum_eq_zero {f : Nat → R} : ∀ n, (∀ l, l < n → f l = 0) → rsum f n = 0
  | 0, _ => rfl
  | n + 1, h => by
    rw [rsum_succ, rsum_eq_zero n (fun l hl => h l (Nat.lt_succ_of_lt hl)), h n (Nat.lt_succ_self n), CR.add_zero]

theorem rsum_const (c : R) : ∀ n, rsum (fun _ => c) n = rnat n * c
  | 0 => by rw [rsum_zero, rnat_zero, CR.zero_mul]
  | n + 1 => by rw [rsum_succ, rsum_const c n, rnat_succ, CR.right_distrib, CR.one_mul]

/-- A sum with a single nonzero term. -/
theorem rsum_single {f : Nat → R} {l₀ : Nat} : ∀ {n : Nat}, l₀ < n → (∀ l, l < n → l ≠ l₀ → f l = 0) →
    rsum f n = f l₀
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, hl₀, h => by
    rw [rsum_succ]
    exact match Nat.decEq l₀ n with
      | isTrue e => by
          rw [rsum_eq_zero n (fun l hl => h l (Nat.lt_succ_of_lt hl)
              (fun e' => absurd hl (by rw [e', e]; exact Nat.lt_irrefl n))), CR.zero_add, e]
      | isFalse e => by
          rw [rsum_single (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hl₀) e)
              (fun l hl hne => h l (Nat.lt_succ_of_lt hl) hne),
            h n (Nat.lt_succ_self n) (fun e' => e e'.symm), CR.add_zero]

/-- The exchange of two sums. -/
theorem rsum_swap (f : Nat → Nat → R) (m : Nat) : ∀ n,
    rsum (fun i => rsum (fun j => f i j) n) m = rsum (fun j => rsum (fun i => f i j) m) n
  | 0 => by
    rw [rsum_zero]; exact rsum_eq_zero m (fun _ _ => rsum_zero _)
  | n + 1 => by
    rw [rsum_succ, ← rsum_swap f m n, ← rsum_add]
    exact rsum_congr m (fun i _ => rsum_succ _ n)

/-! ## Sums over the shell -/

variable {p : Nat} [Pos p]

/-- `Σ_{x ∈ 𝔽_p} f x`, over the representatives `0, …, p − 1`. -/
def ssum (f : Shell p → R) : R := rsum (fun n => f (Shell.ofNat n)) p

/-- The indicator `[x = a]` in the ring. -/
def ind (x a : Shell p) : R := if x = a then 1 else 0

theorem ssum_congr {f h : Shell p → R} (e : ∀ x, f x = h x) : ssum f = ssum h :=
  rsum_congr p (fun _ _ => e _)

theorem ssum_add (f h : Shell p → R) : ssum (fun x => f x + h x) = ssum f + ssum h := rsum_add _ _ p
theorem ssum_mul_left (c : R) (f : Shell p → R) : ssum (fun x => c * f x) = c * ssum f := rsum_mul_left c _ p
theorem ssum_mul_right (f : Shell p → R) (c : R) : ssum (fun x => f x * c) = ssum f * c := rsum_mul_right _ c p
theorem ssum_neg (f : Shell p → R) : ssum (fun x => -(f x)) = -(ssum f) := rsum_neg _ p
theorem ssum_const (c : R) : ssum (fun (_ : Shell p) => c) = rnat p * c := rsum_const c p
theorem ssum_eq_zero {f : Shell p → R} (h : ∀ x, f x = 0) : ssum f = 0 := rsum_eq_zero p (fun _ _ => h _)

theorem ssum_swap (f : Shell p → Shell p → R) :
    ssum (fun x => ssum (fun y => f x y)) = ssum (fun y => ssum (fun x => f x y)) :=
  rsum_swap (fun i j => f (Shell.ofNat i) (Shell.ofNat j)) p p

theorem ofNat_eq_iff {n : Nat} (hn : n < p) (a : Shell p) : (Shell.ofNat n : Shell p) = a → n = a.val := by
  intro h
  have e := Shell.val_injective h
  rw [Shell.val_ofNat, FRC.Nat.mod_eq_of_lt hn] at e
  exact e

/-- The single term: `Σ_x [x = a] · f x = f a`. -/
theorem ssum_single (a : Shell p) (f : Shell p → R) : ssum (fun x => ind x a * f x) = f a := by
  unfold ssum
  rw [rsum_single (l₀ := a.val) a.lt (fun l hl hne => by
    show ind (Shell.ofNat l) a * f (Shell.ofNat l) = 0
    unfold ind
    rw [ite_eq_right (fun h => hne (ofNat_eq_iff hl a h)), CR.zero_mul])]
  show ind (Shell.ofNat a.val) a * f (Shell.ofNat a.val) = f a
  rw [Shell.ofNat_val]; unfold ind; rw [ite_eq_left rfl, CR.one_mul]

theorem ssum_ind (a : Shell p) : ssum (fun x => (ind x a : R)) = 1 := by
  have e := ssum_single a (fun _ => (1 : R))
  rw [← e]; exact ssum_congr (fun x => (CR.mul_one _).symm)

/-- The reindexing by a bijection `σ` of the shell with inverse `τ`: `Σ_x f (σ x) = Σ_y f y`. -/
theorem ssum_bij (σ τ : Shell p → Shell p) (h1 : ∀ x, τ (σ x) = x) (h2 : ∀ y, σ (τ y) = y) (f : Shell p → R) :
    ssum (fun x => f (σ x)) = ssum f := by
  have e1 : ssum (fun x => f (σ x)) = ssum (fun x => ssum (fun y => ind y (σ x) * f y)) :=
    ssum_congr (fun x => (ssum_single (σ x) f).symm)
  have e2 : ∀ x y, (ind y (σ x) : R) = ind x (τ y) := by
    intro x y; unfold ind
    exact match decEq y (σ x) with
      | isTrue h => by rw [ite_eq_left h, ite_eq_left (by rw [h, h1])]
      | isFalse h => by rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [h', h2]))]
  rw [e1, ssum_swap]
  have e3 : ∀ y, ssum (fun x => ind y (σ x) * f y) = f y := by
    intro y
    rw [ssum_congr (fun x => by rw [e2 x y]), ssum_mul_right, ssum_ind, CR.one_mul]
  exact ssum_congr e3

end Cyclo
end FRC
