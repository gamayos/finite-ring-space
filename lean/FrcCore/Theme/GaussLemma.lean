import FrcCore.Theme.Euler
import FrcCore.Theme.CycloSum

/-!
# Products over a shell, and Gauss's lemma

Finite products, their exchange, a product with a single factor different from `1`, and the invariance under a
bijection of a shell (`sprod_bij`). On the prime shell `ℓ = 2h + 1`, with the half system
`S = {x : x ≠ 0, x.val ≤ h}`, the sign `sgn x = ±1` and the representative `ab x` of `±x` in `S ∪ {0}`, the map
`x ↦ sgn(x) · ab(a · ab(x))` is a bijection of the shell that permutes `S` (`half_bij`), and for `a ≠ 0`
`a^h = Π_{x ∈ S} sgn(a x)` (`gauss_lemma`). A part of the proof of the frame law of the sign (row 42:C16). No axioms.
-/

set_option linter.unusedSectionVars false

namespace FRC
namespace Cyclo
namespace Prod

variable {R : Type} [CRing R]

def rprod (f : Nat → R) : Nat → R
  | 0 => 1
  | n + 1 => rprod f n * f n

theorem rprod_zero (f : Nat → R) : rprod f 0 = 1 := rfl
theorem rprod_succ (f : Nat → R) (n : Nat) : rprod f (n + 1) = rprod f n * f n := rfl

theorem rprod_congr {f h : Nat → R} : ∀ (n : Nat), (∀ l, l < n → f l = h l) → rprod f n = rprod h n
  | 0, _ => rfl
  | n + 1, e => by
    rw [rprod_succ, rprod_succ, rprod_congr n (fun l hl => e l (Nat.lt_succ_of_lt hl)), e n (Nat.lt_succ_self n)]

theorem rprod_mul (f h : Nat → R) : ∀ n, rprod (fun l => f l * h l) n = rprod f n * rprod h n
  | 0 => by rw [rprod_zero, rprod_zero, rprod_zero, CR.mul_one]
  | n + 1 => by rw [rprod_succ, rprod_succ, rprod_succ, rprod_mul f h n, CR.mul_mul_mul_comm]

theorem rprod_eq_one {f : Nat → R} : ∀ n, (∀ l, l < n → f l = 1) → rprod f n = 1
  | 0, _ => rfl
  | n + 1, h => by
    rw [rprod_succ, rprod_eq_one n (fun l hl => h l (Nat.lt_succ_of_lt hl)), h n (Nat.lt_succ_self n), CR.mul_one]

/-- A product with a single factor different from `1`. -/
theorem rprod_single {f : Nat → R} {l₀ : Nat} : ∀ {n : Nat}, l₀ < n → (∀ l, l < n → l ≠ l₀ → f l = 1) →
    rprod f n = f l₀
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, hl₀, h => by
    rw [rprod_succ]
    exact match Nat.decEq l₀ n with
      | isTrue e => by
          rw [rprod_eq_one n (fun l hl => h l (Nat.lt_succ_of_lt hl)
              (fun e' => absurd hl (by rw [e', e]; exact Nat.lt_irrefl n))), CR.one_mul, e]
      | isFalse e => by
          rw [rprod_single (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hl₀) e)
              (fun l hl hne => h l (Nat.lt_succ_of_lt hl) hne),
            h n (Nat.lt_succ_self n) (fun e' => e e'.symm), CR.mul_one]

/-- The exchange of two products. -/
theorem rprod_swap (f : Nat → Nat → R) (m : Nat) : ∀ n,
    rprod (fun i => rprod (fun j => f i j) n) m = rprod (fun j => rprod (fun i => f i j) m) n
  | 0 => by
    rw [rprod_zero]; exact rprod_eq_one m (fun _ _ => rprod_zero _)
  | n + 1 => by
    rw [rprod_succ, ← rprod_swap f m n, ← rprod_mul]
    exact rprod_congr m (fun i _ => rprod_succ _ n)

variable {p : Nat} [Pos p]

/-- `Π_{x ∈ 𝔽_p} f x`, over the representatives `0, …, p − 1`. -/
def sprod (f : Shell p → R) : R := rprod (fun n => f (Shell.ofNat n)) p

/-- The factor `f a` at `x = a`, and `1` elsewhere. -/
def pind (x a : Shell p) (v : R) : R := if x = a then v else 1

theorem sprod_congr {f h : Shell p → R} (e : ∀ x, f x = h x) : sprod f = sprod h :=
  rprod_congr p (fun _ _ => e _)

theorem sprod_swap (f : Shell p → Shell p → R) :
    sprod (fun x => sprod (fun y => f x y)) = sprod (fun y => sprod (fun x => f x y)) :=
  rprod_swap (fun i j => f (Shell.ofNat i) (Shell.ofNat j)) p p

theorem sprod_single (a : Shell p) (v : R) : sprod (fun x => pind x a v) = v := by
  unfold sprod
  rw [rprod_single (l₀ := a.val) a.lt (fun l hl hne => by
    unfold pind
    exact ite_eq_right (fun e => hne (by rw [← e]; exact (FRC.Nat.mod_eq_of_lt hl).symm)))]
  show pind (Shell.ofNat a.val) a v = v
  rw [Shell.ofNat_val]
  unfold pind
  exact ite_eq_left rfl

/-- The invariance of a product under a bijection of the shell. -/
theorem sprod_bij (σ τ : Shell p → Shell p) (h1 : ∀ x, τ (σ x) = x) (h2 : ∀ y, σ (τ y) = y) (f : Shell p → R) :
    sprod (fun x => f (σ x)) = sprod f := by
  have e1 : sprod (fun x => f (σ x)) = sprod (fun x => sprod (fun y => pind y (σ x) (f y))) :=
    sprod_congr (fun x => by
      have := sprod_single (σ x) (f (σ x))
      rw [← this]
      exact sprod_congr (fun y => by
        unfold pind
        exact match decEq y (σ x) with
          | isTrue e => by rw [ite_eq_left e, ite_eq_left e, e]
          | isFalse e => by rw [ite_eq_right e, ite_eq_right e]))
  rw [e1, sprod_swap]
  refine sprod_congr (fun y => ?_)
  show sprod (fun x => pind y (σ x) (f y)) = f y
  refine Eq.trans ?_ (sprod_single (τ y) (f y))
  exact sprod_congr (fun x => by
    unfold pind
    exact match decEq x (τ y) with
      | isTrue e => by rw [ite_eq_left e, ite_eq_left (by rw [e, h2])]
      | isFalse e => by
          rw [ite_eq_right e, ite_eq_right (fun e' => e (by rw [e', h1]))])


end Prod

namespace GaussLemma
open FRC.Cyclo.Prod

variable {p : Nat} [Pos p]

/-- The shell as a commutative ring of values. -/
instance shellCRing : CRing (Shell p) where
  zero := 0
  one := 1
  add_assoc := Shell.add_assoc
  add_comm := Shell.add_comm
  zero_add := Shell.zero_add
  add_neg := Shell.add_neg
  mul_assoc := Shell.mul_assoc
  mul_comm := Shell.mul_comm
  one_mul := Shell.one_mul
  left_distrib := Shell.left_distrib

theorem rprod_add_range (f : Nat → Shell p) (a : Nat) : ∀ b, rprod f (a + b) = rprod f a * rprod (fun j => f (a + j)) b
  | 0 => by rw [Nat.add_zero, rprod_zero]; exact (Shell.mul_one _).symm
  | b + 1 => by rw [← Nat.add_assoc, rprod_succ, rprod_add_range f a b, rprod_succ, Shell.mul_assoc]

theorem rprod_const (a : Shell p) : ∀ n, rprod (fun _ => a) n = a ^ n
  | 0 => rfl
  | n + 1 => by rw [rprod_succ, rprod_const a n]; rfl

theorem sprod_mul (f g : Shell p → Shell p) : sprod (fun x => f x * g x) = sprod f * sprod g :=
  rprod_mul (fun n => f (Shell.ofNat n)) (fun n => g (Shell.ofNat n)) p

def sgn (h : Nat) (x : Shell p) : Shell p := if x.val ≤ h then 1 else -1
def ab (h : Nat) (x : Shell p) : Shell p := if x.val ≤ h then x else -x

theorem sgn_ab (h : Nat) (x : Shell p) : sgn h x * ab h x = x := by
  unfold sgn ab
  exact match Nat.decLe x.val h with
    | isTrue e => by rw [ite_eq_left e, ite_eq_left e, Shell.one_mul]
    | isFalse e => by rw [ite_eq_right e, ite_eq_right e, Shell.neg_mul_neg, Shell.one_mul]

theorem sgn_cases (h : Nat) (x : Shell p) : sgn h x = 1 ∨ sgn h x = -1 := by
  unfold sgn
  exact match Nat.decLe x.val h with
    | isTrue e => Or.inl (ite_eq_left e)
    | isFalse e => Or.inr (ite_eq_right e)

theorem sgn_sq (h : Nat) (x : Shell p) : sgn h x * sgn h x = 1 :=
  match sgn_cases h x with
  | Or.inl e => by rw [e, Shell.one_mul]
  | Or.inr e => by rw [e, Shell.neg_mul_neg, Shell.one_mul]

theorem ab_zero (h : Nat) : ab h (0 : Shell p) = 0 := by
  unfold ab; exact ite_eq_left (Nat.zero_le h)

theorem sgn_zero (h : Nat) : sgn h (0 : Shell p) = 1 := by
  unfold sgn; exact ite_eq_left (Nat.zero_le h)

section half
variable (hp : FRC.Nat.isPrime p) {h : Nat} (hh : p = h + h + 1)
include hp hh

theorem val_neg_of {x : Shell p} (hx : x ≠ 0) : (-x).val = p - x.val := by
  show (p - x.val) % p = p - x.val
  exact FRC.Nat.mod_eq_of_lt (Nat.sub_lt Pos.pos (Shell.Prime.val_pos hx))

theorem ne_zero_of_big {x : Shell p} (hv : ¬ x.val ≤ h) : x ≠ 0 := fun e => hv (by rw [e]; exact Nat.zero_le h)

/-- `ab x` lies in the half system or is `0`. -/
theorem ab_half (x : Shell p) : (ab h x).val ≤ h := by
  unfold ab
  exact match Nat.decLe x.val h with
    | isTrue e => by rw [ite_eq_left e]; exact e
    | isFalse e => by
        rw [ite_eq_right e, val_neg_of hp hh (ne_zero_of_big hp hh e)]
        refine FRC.Nat.sub_le_of_le_add ?_
        exact Nat.le_trans (Nat.le_of_eq (hh.trans (Nat.add_assoc h h 1))) (Nat.add_le_add_left (Nat.lt_of_not_le e) h)

theorem neg_big {y : Shell p} (hy : y ≠ 0) (hv : y.val ≤ h) : ¬ (-y).val ≤ h := fun hle => by
  rw [val_neg_of hp hh hy] at hle
  have h1 : p ≤ h + y.val := FRC.Nat.le_add_of_sub_le (Nat.le_of_lt y.lt) hle
  have h2 : h + y.val ≤ h + h := Nat.add_le_add_left hv h
  have h3 : h + h + 1 ≤ h + h := Nat.le_trans (Nat.le_of_eq hh.symm) (Nat.le_trans h1 h2)
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self (h + h)) h3)

theorem ab_small {y : Shell p} (hv : y.val ≤ h) : ab h y = y := by unfold ab; exact ite_eq_left hv
theorem sgn_small {y : Shell p} (hv : y.val ≤ h) : sgn h y = 1 := by unfold sgn; exact ite_eq_left hv
theorem ab_neg_small {y : Shell p} (hy : y ≠ 0) (hv : y.val ≤ h) : ab h (-y) = y := by
  unfold ab; rw [ite_eq_right (neg_big hp hh hy hv), Shell.neg_neg]
theorem sgn_neg_small {y : Shell p} (hy : y ≠ 0) (hv : y.val ≤ h) : sgn h (-y) = -1 := by
  unfold sgn; exact ite_eq_right (neg_big hp hh hy hv)

theorem ab_ne_zero {x : Shell p} (hx : x ≠ 0) : ab h x ≠ 0 := by
  unfold ab
  exact match Nat.decLe x.val h with
    | isTrue e => by rw [ite_eq_left e]; exact hx
    | isFalse e => by
        rw [ite_eq_right e]
        exact fun e2 => hx (by rw [← Shell.neg_neg x, e2, Shell.neg_zero])

theorem ab_neg_eq (x : Shell p) : ab h (-x) = ab h x :=
  match decEq x 0 with
  | isTrue e => by rw [e, Shell.neg_zero]
  | isFalse hx => match Nat.decLe x.val h with
    | isTrue e => by rw [ab_neg_small hp hh hx e, ab_small hp hh e]
    | isFalse e => by
        have hv : (-x).val ≤ h := by
          have := ab_half hp hh x
          unfold ab at this; rw [ite_eq_right e] at this; exact this
        rw [ab_small hp hh hv]
        unfold ab; rw [ite_eq_right e]

theorem ab_idem (x : Shell p) : ab h (ab h x) = ab h x := ab_small hp hh (ab_half hp hh x)

theorem ab_pm (s : Shell p) (x : Shell p) (hs : s = 1 ∨ s = -1) : ab h (s * x) = ab h x :=
  match hs with
  | Or.inl e => by rw [e, Shell.one_mul]
  | Or.inr e => by rw [e, ← Shell.neg_mul, Shell.one_mul, ab_neg_eq hp hh]

/-- The map `x ↦ sgn(x) · ab(a · ab(x))`. -/
def hmap (h : Nat) (a : Shell p) (x : Shell p) : Shell p := sgn h x * ab h (a * ab h x)

theorem hmap_inv {a a' : Shell p} (haa : a * a' = 1) (x : Shell p) : hmap h a' (hmap h a x) = x := by
  have ha : a ≠ 0 := fun e => Shell.Prime.one_ne_zero hp (by rw [← haa, e, Shell.zero_mul])
  unfold hmap
  exact match decEq x 0 with
  | isTrue e => by rw [e, ab_zero, Shell.mul_zero, ab_zero, Shell.mul_zero, ab_zero, Shell.mul_zero, ab_zero,
      Shell.mul_zero]
  | isFalse hx => by
      have hs : ab h x ≠ 0 := ab_ne_zero hp hh hx
      have has : a * ab h x ≠ 0 := Shell.Prime.mul_ne_zero hp ha hs
      have hw : ab h (a * ab h x) ≠ 0 := ab_ne_zero hp hh has
      have hwv : (ab h (a * ab h x)).val ≤ h := ab_half hp hh _
      -- `ab` and `sgn` of `σ x`
      have e1 : ab h (sgn h x * ab h (a * ab h x)) = ab h (a * ab h x) := by
        rw [ab_pm hp hh _ _ (sgn_cases h x), ab_idem hp hh]
      have e2 : sgn h (sgn h x * ab h (a * ab h x)) = sgn h x :=
        match sgn_cases h x with
        | Or.inl e => by rw [e, Shell.one_mul, sgn_small hp hh hwv]
        | Or.inr e => by rw [e, ← Shell.neg_mul, Shell.one_mul, sgn_neg_small hp hh hw hwv]
      -- `a' · ab(a s) = ± s`
      have e3 : a' * ab h (a * ab h x) = sgn h (a * ab h x) * ab h x := by
        have e4 : ab h (a * ab h x) = sgn h (a * ab h x) * (a * ab h x) := by
          calc ab h (a * ab h x) = (sgn h (a * ab h x) * sgn h (a * ab h x)) * ab h (a * ab h x) := by
                rw [sgn_sq, Shell.one_mul]
            _ = sgn h (a * ab h x) * (sgn h (a * ab h x) * ab h (a * ab h x)) := Shell.mul_assoc _ _ _
            _ = sgn h (a * ab h x) * (a * ab h x) := by rw [sgn_ab]
        rw [e4, Shell.mul_left_comm, ← Shell.mul_assoc a' a, Shell.mul_comm a' a, haa, Shell.one_mul]
      rw [e1, e2, e3, ab_pm hp hh _ _ (sgn_cases h _), ab_idem hp hh, sgn_ab]

/-- The half system. -/
def inS (h : Nat) (x : Shell p) : Prop := x ≠ 0 ∧ x.val ≤ h

instance (h : Nat) (x : Shell p) : Decidable (inS h x) := by unfold inS; exact inferInstance

/-- Gauss's lemma: `a^h = Π_{x ∈ S} sgn(a x)` for `a ≠ 0`. -/
theorem gauss_lemma {a : Shell p} (ha : a ≠ 0) :
    a ^ h = sprod (fun x => if inS h x then sgn h (a * x) else 1) := by
  have h1 : 1 ≤ p - 1 := FRC.Nat.le_sub_of_add_le hp.1
  have ea : p - 1 - 1 + 1 = p - 1 := FRC.Nat.sub_add_cancel h1
  have haa : a * a ^ (p - 1 - 1) = 1 := by
    rw [Shell.mul_comm, ← Shell.pow_succ, ea]; exact Shell.Prime.fermat hp ha
  have ha'a : a ^ (p - 1 - 1) * a = 1 := by rw [Shell.mul_comm]; exact haa
  let F : Shell p → Shell p := fun x => if inS h x then x else 1
  have hbij := sprod_bij (hmap h a) (hmap h (a ^ (p - 1 - 1))) (hmap_inv hp hh haa) (hmap_inv hp hh ha'a) F
  -- `F ∘ σ` on the half system
  have hFG : ∀ x : Shell p, F (hmap h a x) = if inS h x then ab h (a * x) else 1 := by
    intro x
    show (if inS h (hmap h a x) then hmap h a x else 1) = _
    exact match decEq x 0 with
    | isTrue e => by
        have e0 : hmap h a x = 0 := by
          unfold hmap; rw [e, ab_zero, Shell.mul_zero, ab_zero, Shell.mul_zero]
        rw [e0, ite_eq_right (fun hs : inS h (0 : Shell p) => hs.1 rfl),
          ite_eq_right (fun hs : inS h x => hs.1 e)]
    | isFalse hx => match Nat.decLe x.val h with
      | isTrue hv => by
          have e0 : hmap h a x = ab h (a * x) := by
            unfold hmap; rw [sgn_small hp hh hv, ab_small hp hh hv, Shell.one_mul]
          have hin : inS h (ab h (a * x)) :=
            ⟨ab_ne_zero hp hh (Shell.Prime.mul_ne_zero hp ha hx), ab_half hp hh _⟩
          rw [e0, ite_eq_left hin, ite_eq_left (show inS h x from ⟨hx, hv⟩)]
      | isFalse hv => by
          have hs : ab h x ≠ 0 := ab_ne_zero hp hh hx
          have hw : ab h (a * ab h x) ≠ 0 := ab_ne_zero hp hh (Shell.Prime.mul_ne_zero hp ha hs)
          have e0 : hmap h a x = -(ab h (a * ab h x)) := by
            unfold hmap sgn; rw [ite_eq_right hv, ← Shell.neg_mul, Shell.one_mul]
          rw [e0, ite_eq_right (fun hs' : inS h (-(ab h (a * ab h x))) => neg_big hp hh hw (ab_half hp hh _) hs'.2),
            ite_eq_right (fun hs' : inS h x => hv hs'.2)]
  -- the two factorisations of `Π_{x ∈ S} a x`
  have hH1 : ∀ x : Shell p, (if inS h x then a * x else 1) = (if inS h x then a else 1) * F x := by
    intro x
    show _ = (if inS h x then a else 1) * (if inS h x then x else 1)
    exact match decEq x 0 with
    | _ => if hs : inS h x then by rw [ite_eq_left hs, ite_eq_left hs, ite_eq_left hs]
      else by rw [ite_eq_right hs, ite_eq_right hs, ite_eq_right hs, Shell.one_mul]
  have hH2 : ∀ x : Shell p, (if inS h x then a * x else 1)
      = (if inS h x then sgn h (a * x) else 1) * (if inS h x then ab h (a * x) else 1) := by
    intro x
    exact if hs : inS h x then by rw [ite_eq_left hs, ite_eq_left hs, ite_eq_left hs, sgn_ab]
      else by rw [ite_eq_right hs, ite_eq_right hs, ite_eq_right hs, Shell.one_mul]
  -- `Π_{x ∈ S} a = a^h`
  have hA : sprod (fun x : Shell p => if inS h x then a else 1) = a ^ h := by
    let B : Nat → Shell p := fun n => if 0 < n ∧ n ≤ h then a else 1
    have eB : sprod (fun x : Shell p => if inS h x then a else 1) = rprod B p := by
      unfold sprod
      refine rprod_congr p (fun n hn => ?_)
      have hv : (Shell.ofNat n : Shell p).val = n := FRC.Nat.mod_eq_of_lt hn
      show (if inS h (Shell.ofNat n : Shell p) then a else 1) = (if 0 < n ∧ n ≤ h then a else 1)
      exact if hs : 0 < n ∧ n ≤ h then by
          rw [ite_eq_left hs, ite_eq_left (show inS h (Shell.ofNat n : Shell p) from
            ⟨Shell.Prime.ofNat_ne_zero hs.1 hn, by rw [hv]; exact hs.2⟩)]
        else by
          rw [ite_eq_right hs, ite_eq_right (fun hin : inS h (Shell.ofNat n : Shell p) => hs
            ⟨Nat.pos_of_ne_zero (fun e => hin.1 (by rw [e]; rfl)), by rw [← hv]; exact hin.2⟩)]
    rw [eB]
    have key : ∀ N, N = (h + 1) + h → rprod B N = a ^ h := by
      intro N hN
      have k1 : rprod (fun j => B (1 + h + j)) h = 1 := rprod_eq_one h (fun j _ => by
        show (if 0 < 1 + h + j ∧ 1 + h + j ≤ h then a else 1) = 1
        exact ite_eq_right (fun hc => Nat.lt_irrefl h (Nat.lt_of_lt_of_le
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self h) (by rw [Nat.add_comm 1 h]; exact Nat.le_add_right _ _)) hc.2)))
      have k2 : rprod (fun j => B (1 + j)) h = rprod (fun _ => a) h := rprod_congr h (fun j hj => by
        show (if 0 < 1 + j ∧ 1 + j ≤ h then a else 1) = a
        exact ite_eq_left ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 j), by rw [Nat.add_comm]; exact hj⟩)
      rw [hN, rprod_add_range, Nat.add_comm h 1, rprod_add_range, k1, k2, rprod_const, Shell.mul_one]
      show 1 * (if 0 < 0 ∧ 0 ≤ h then a else 1) * a ^ h = a ^ h
      rw [ite_eq_right (fun hc => Nat.lt_irrefl 0 hc.1), Shell.one_mul, Shell.one_mul]
    exact key p (by rw [hh, Nat.add_assoc, Nat.add_comm h (h + 1)])
  -- the product of the half system is not zero
  have hF0 : sprod F ≠ 0 := by
    unfold sprod
    have gen : ∀ N, rprod (fun n => F (Shell.ofNat n)) N ≠ 0 := by
      intro N
      induction N with
      | zero => exact Shell.Prime.one_ne_zero hp
      | succ k ih =>
        rw [rprod_succ]
        refine Shell.Prime.mul_ne_zero hp ih ?_
        show (if inS h (Shell.ofNat k : Shell p) then Shell.ofNat k else 1) ≠ 0
        exact if hs : inS h (Shell.ofNat k : Shell p) then by rw [ite_eq_left hs]; exact hs.1
          else by rw [ite_eq_right hs]; exact Shell.Prime.one_ne_zero hp
    exact gen p
  -- combine
  have c1 := sprod_congr hH1
  have c2 := sprod_congr hH2
  rw [sprod_mul, hA] at c1
  rw [sprod_mul, ← sprod_congr hFG, hbij] at c2
  have c3 : sprod F * a ^ h = sprod F * sprod (fun x => if inS h x then sgn h (a * x) else 1) := by
    rw [Shell.mul_comm, ← c1, c2, Shell.mul_comm]
  exact Shell.Prime.mul_left_cancel hp hF0 c3

end half

end GaussLemma
end Cyclo
end FRC
