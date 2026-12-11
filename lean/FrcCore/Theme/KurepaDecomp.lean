import FrcCore.Theme.KurepaBell

/-!
# FrcCore.Theme.KurepaDecomp — the decomposition `K = U + u V` and its mirror (24-kurepa)

On an odd prime shell `p = 2h + 1` put `u = h!`. Wilson's reflection pairs the term `k!` of the left factorial with
the term `(p - 1 - k)! = -(-1)^k / k!`, so `K = Σ_{k<h} G_k(k!) + u` with `G_k(x) = x - (-1)^k / x` (`pair_sum`).
For `j + r + 1 = h` the factorial `r!` is `u d_j`, where `d_0 = -2` and `(2j + 3) d_(j+1) = -2 d_j` (`fact_d`), and
`G_r(u d_j) = u G_j(d_j)` (`pair_term`). So `K = U + u V` for every split `c + m = h`, with
`U = Σ_{k<c} G_k(k!)` and `V = 1 + Σ_{j<m} G_j(d_j)` (`mirror_decomposition`, `mirror`). Neither `U` nor `V`
contains `u`: the recurrence of `d` does not. The mirror `U - u V` vanishes on the shells of 103 and of 181 states
(`mirror_103`, `mirror_181`), by a computation of the kernel. No axioms.
-/

namespace FRC

namespace Kurepa

variable {p : Nat} [Pos p]

theorem sum_reflect (A B : Nat → Shell p) : ∀ m, (∀ j t, j + t + 1 = m → A t = B j) →
    Shell.sumRange A m = Shell.sumRange B m
  | 0, _ => rfl
  | m + 1, h => by
    have e1 : Shell.sumRange A (m + 1) = A 0 + Shell.sumRange (fun t => A (t + 1)) m := Shell.sumRange_succ' A m
    have ih : Shell.sumRange (fun t => A (t + 1)) m = Shell.sumRange B m :=
      sum_reflect (fun t => A (t + 1)) B m (fun j t hjt => h j (t + 1) (congrArg Nat.succ hjt))
    have e0 : A 0 = B m := h m 0 rfl
    show Shell.sumRange A (m + 1) = Shell.sumRange B m + B m
    rw [e1, ih, e0]
    exact Shell.add_comm _ _

omit [Pos p] in
theorem h_lt {q h : Nat} (hq : q + 2 = p) (hh : h + h = q + 1) : h < p := by
  have h1 : h ≤ q + 1 := by rw [← hh]; exact Nat.le_add_right h h
  rw [← hq]
  exact Nat.lt_succ_of_le h1

theorem two_half {q x : Nat} (hq : q + 2 = p) (hx : x + x = q + 1) :
    (Shell.ofNat x : Shell p) * -(1 + 1) = 1 := by
  rw [← Shell.mul_neg, Shell.left_distrib, Shell.mul_one, ofNat_add' x x, hx, ofNat_q hq, Shell.neg_neg]

/-- Wilson's reflection folds the left factorial onto the first half: `K = Σ_{k<h} (k! - (-1)^k / k!) + h!`. -/
theorem pair_sum {q a : Nat} (hq : q + 2 = p) (hh : (a + 1) + (a + 1) = q + 1) (hp : FRC.Nat.isPrime p)
    (hodd : p % 2 = 1) (c : Nat → Shell p) (hc : ∀ j, j < p → factS j * c j = 1) :
    (Shell.ofNat (K p) : Shell p) =
      Shell.sumRange (fun k => factS k + -(c k * (-1 : Shell p) ^ k)) (a + 1) + factS (a + 1) := by
  have hvz : ∀ j m, j + m = q + 1 → (factS m : Shell p) = -(c j * (-1 : Shell p) ^ j) := fun j m h => by
    have e := refl_term hq hp hodd c hc (Shell.one_mul (1 : Shell p)) h
    rw [e, Shell.neg_neg, Shell.one_pow, Shell.mul_one]
  have ham : a + (a + 1 + 1) = q + 1 := (congrArg Nat.succ (Nat.succ_add a a)).symm.trans hh
  have hpp : (a + 1) + (a + 1 + 1) = p := (congrArg Nat.succ hh).trans hq
  have e1 : (Shell.ofNat (K p) : Shell p) =
      Shell.sumRange (fun k => (factS k : Shell p)) ((a + 1) + (a + 1 + 1)) := by
    rw [hpp, KS_sum, KS_eq]
  have e2 : Shell.sumRange (fun k => (factS k : Shell p)) ((a + 1) + (a + 1 + 1)) =
      Shell.sumRange (fun k => (factS k : Shell p)) (a + 1) +
      Shell.sumRange (fun t => (factS (a + 1 + t) : Shell p)) (a + 1 + 1) :=
    Shell.sum_split (fun k => (factS k : Shell p)) (a + 1) (a + 1 + 1)
  have e3 : Shell.sumRange (fun t => (factS (a + 1 + t) : Shell p)) (a + 1 + 1) =
      factS (a + 1) + Shell.sumRange (fun t => (factS (a + 1 + (t + 1)) : Shell p)) (a + 1) :=
    Shell.sumRange_succ' (fun t => (factS (a + 1 + t) : Shell p)) (a + 1)
  have e4 : ∀ t, t < a + 1 → (factS (a + 1 + (t + 1)) : Shell p) = factS (a + 1 + 1 + t) := fun t _ =>
    congrArg (fun n => (factS n : Shell p)) (Nat.succ_add (a + 1) t).symm
  have e5 : Shell.sumRange (fun k => (factS (a + 1 + 1 + k) : Shell p)) (a + 1) =
      -Shell.sumRange (fun j => c j * (-1 : Shell p) ^ j) (a + 1) :=
    tail_prefix (fun m => (factS m : Shell p)) (fun j => c j * (-1 : Shell p) ^ j) hvz a (a + 1 + 1) ham
  have e6 : Shell.sumRange (fun k => factS k + -(c k * (-1 : Shell p) ^ k)) (a + 1) =
      Shell.sumRange (fun k => (factS k : Shell p)) (a + 1) +
      -Shell.sumRange (fun j => c j * (-1 : Shell p) ^ j) (a + 1) :=
    (Shell.sum_add (fun k => (factS k : Shell p)) (fun k => -(c k * (-1 : Shell p) ^ k)) (a + 1)).trans
      (congrArg (fun x => Shell.sumRange (fun k => (factS k : Shell p)) (a + 1) + x)
        (Shell.sum_neg (fun j => c j * (-1 : Shell p) ^ j) (a + 1)))
  rw [e1, e2, e3, Shell.sum_congr (a + 1) e4, e5, e6,
    Shell.add_assoc (Shell.sumRange (fun k => (factS k : Shell p)) (a + 1)),
    Shell.add_comm (factS (a + 1))]

/-- The factorials below the half factorial: `r! = h! d_j` for `j + r + 1 = h`. -/
theorem fact_d {q h : Nat} (hq : q + 2 = p) (hh : h + h = q + 1) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1)
    (d : Nat → Shell p) (hd0 : d 0 = -(1 + 1))
    (hd : ∀ j, j + 2 ≤ h → Shell.ofNat (j + j + 3) * d (j + 1) = -((1 + 1) * d j)) :
    ∀ j r, j + r + 1 = h → (factS r : Shell p) = factS h * d j
  | 0, r, hjr => by
    have hr : r + 1 = h := (congrArg Nat.succ (Nat.zero_add r)).symm.trans hjr
    subst hr
    rw [hd0]
    show (factS r : Shell p) = Shell.ofNat (r + 1) * factS r * -(1 + 1)
    rw [Shell.mul_assoc, Shell.mul_comm (factS r), ← Shell.mul_assoc, two_half hq hh, Shell.one_mul]
  | j + 1, r, hjr => by
    have hjr' : j + (r + 1) + 1 = h := (congrArg (fun x => x + 1) (Nat.add_right_comm j 1 r)).symm.trans hjr
    have ih : (Shell.ofNat (r + 1) : Shell p) * factS r = factS h * d j :=
      fact_d hq hh hp hodd d hd0 hd j (r + 1) hjr'
    have hj2 : j + 2 ≤ h := Nat.le.intro ((Nat.add_right_comm (j + 1) 1 r).trans hjr)
    have hrec := hd j hj2
    have hJR : (Shell.ofNat (j + 1) : Shell p) + Shell.ofNat (r + 1) = Shell.ofNat h := by
      rw [ofNat_add' (j + 1) (r + 1)]
      exact congrArg (fun n => (Shell.ofNat n : Shell p)) hjr
    have hHH : (Shell.ofNat h : Shell p) + Shell.ofNat h = -1 := by
      rw [ofNat_add' h h, hh]
      exact ofNat_q hq
    have hN : (Shell.ofNat (j + j + 3) : Shell p) = Shell.ofNat (j + 1) + Shell.ofNat (j + 1) + 1 := by
      show (Shell.ofNat (j + j + 3) : Shell p) = Shell.ofNat (j + 1) + Shell.ofNat (j + 1) + Shell.ofNat 1
      rw [ofNat_add' (j + 1) (j + 1), ofNat_add' ((j + 1) + (j + 1)) 1]
      exact congrArg (fun n => (Shell.ofNat n : Shell p)) (congrArg (fun x => x + 2) (Nat.succ_add j j)).symm
    have esum : (Shell.ofNat (j + 1) : Shell p) + Shell.ofNat (j + 1) + 1 +
        (Shell.ofNat (r + 1) + Shell.ofNat (r + 1)) = 0 := by
      rw [Shell.add_assoc ((Shell.ofNat (j + 1) : Shell p) + Shell.ofNat (j + 1)) 1,
        Shell.add_comm 1 ((Shell.ofNat (r + 1) : Shell p) + Shell.ofNat (r + 1)),
        ← Shell.add_assoc ((Shell.ofNat (j + 1) : Shell p) + Shell.ofNat (j + 1)),
        Shell.add_add_add_comm (Shell.ofNat (j + 1) : Shell p) (Shell.ofNat (j + 1)), hJR, hHH]
      exact Shell.neg_add 1
    have hN3 : (Shell.ofNat (j + j + 3) : Shell p) = -((1 + 1) * Shell.ofNat (r + 1)) := by
      apply Shell.eq_neg_of_add_eq_zero
      rw [hN, Shell.right_distrib 1 1 (Shell.ofNat (r + 1) : Shell p), Shell.one_mul]
      exact esum
    have hR : (Shell.ofNat (r + 1) : Shell p) ≠ 0 :=
      Shell.Prime.ofNat_ne_zero (Nat.zero_lt_succ r)
        (Nat.lt_of_le_of_lt (Nat.le.intro ((Nat.add_comm (r + 1) (j + 1)).trans hjr)) (h_lt hq hh))
    have h2 : (1 : Shell p) + 1 ≠ 0 := fun e =>
      Shell.Prime.ofNat_ne_zero (Nat.zero_lt_succ 1) (two_lt hq hodd) ((ofNat_add' 1 1).symm.trans e)
    have hN0 : (Shell.ofNat (j + j + 3) : Shell p) ≠ 0 := fun e => by
      have e' : (1 + 1) * (Shell.ofNat (r + 1) : Shell p) = 0 := by
        rw [← Shell.neg_neg ((1 + 1) * (Shell.ofNat (r + 1) : Shell p)), ← hN3, e, Shell.neg_zero]
      exact Shell.Prime.mul_ne_zero hp h2 hR e'
    apply Shell.Prime.mul_left_cancel hp hN0
    rw [Shell.mul_left_comm (Shell.ofNat (j + j + 3)) (factS h) (d (j + 1)), hrec, hN3, ← Shell.neg_mul,
      ← Shell.mul_neg, Shell.mul_assoc ((1 : Shell p) + 1) (Shell.ofNat (r + 1)) (factS r), ih,
      Shell.mul_left_comm (factS h) ((1 : Shell p) + 1) (d j)]

/-- One reflected pair: `G_r(r!) = h! G_j(d_j)` for `j + r + 1 = h`. -/
theorem pair_term {q h m : Nat} (hq : q + 2 = p) (hh : h + h = q + 1) (hp : FRC.Nat.isPrime p)
    (hodd : p % 2 = 1) (c : Nat → Shell p) (hc : ∀ j, j < p → factS j * c j = 1)
    (d : Nat → Shell p) (hd0 : d 0 = -(1 + 1))
    (hd : ∀ j, j + 2 ≤ h → Shell.ofNat (j + j + 3) * d (j + 1) = -((1 + 1) * d j))
    (e : Nat → Shell p) (he : ∀ j, j < m → d j * e j = 1) {j r : Nat} (hj : j < m) (hjr : j + r + 1 = h) :
    (factS r : Shell p) + -(c r * (-1 : Shell p) ^ r) = factS h * (d j + -((-1 : Shell p) ^ j * e j)) := by
  have hfd := fact_d hq hh hp hodd d hd0 hd j r hjr
  have hr : r < p :=
    Nat.lt_of_le_of_lt (Nat.le.intro (show r + (j + 1) = h from (congrArg Nat.succ (Nat.add_comm r j)).trans hjr)) (h_lt hq hh)
  have hne : (factS r : Shell p) ≠ 0 := fun e0 => by
    have h1 := hc r hr
    rw [e0, Shell.zero_mul] at h1
    exact Shell.Prime.one_ne_zero hp h1.symm
  have hsq : (factS h : Shell p) * factS h = (-1) ^ (h + 1) := half_factorial_square hq hh hp hodd
  have hsign : (-1 : Shell p) ^ (h + 1) * (-1 : Shell p) ^ j = (-1 : Shell p) ^ r := by
    have eh : (-1 : Shell p) ^ h = (-1 : Shell p) ^ j * (-1 : Shell p) ^ r * -1 := by
      rw [← hjr, Shell.pow_succ, Shell.pow_add]
    rw [Shell.pow_succ, eh, Shell.mul_assoc ((-1 : Shell p) ^ j * (-1 : Shell p) ^ r) (-1) (-1), neg_one_sq,
      Shell.mul_one, Shell.mul_comm ((-1 : Shell p) ^ j) ((-1 : Shell p) ^ r),
      Shell.mul_assoc ((-1 : Shell p) ^ r) ((-1 : Shell p) ^ j) ((-1 : Shell p) ^ j), neg_one_pow_double,
      Shell.mul_one]
  have key : c r * (-1 : Shell p) ^ r = factS h * ((-1 : Shell p) ^ j * e j) := by
    apply Shell.Prime.mul_left_cancel hp hne
    rw [← Shell.mul_assoc (factS r) (c r), hc r hr, Shell.one_mul, hfd,
      Shell.mul_mul_mul_comm (factS h) (d j) (factS h), hsq, Shell.mul_left_comm (d j), he j hj, Shell.mul_one,
      hsign]
  rw [key, hfd, Shell.mul_neg (factS h), ← Shell.left_distrib]

/-- 24:F2: `K = U + u V` on an odd prime shell `p = 2h + 1`, for every split `c + m = h`, every sequence `c` of
inverse factorials, every sequence `d` with `d 0 = -2` and `(2j + 3) d (j+1) = -2 d j`, and inverses `e` of `d`. -/
theorem mirror_decomposition {q h cc m : Nat} (hq : q + 2 = p) (hh : h + h = q + 1) (hcm : cc + m = h)
    (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) (c : Nat → Shell p) (hc : ∀ j, j < p → factS j * c j = 1)
    (d : Nat → Shell p) (hd0 : d 0 = -(1 + 1))
    (hd : ∀ j, j + 2 ≤ h → Shell.ofNat (j + j + 3) * d (j + 1) = -((1 + 1) * d j))
    (e : Nat → Shell p) (he : ∀ j, j < m → d j * e j = 1) :
    (Shell.ofNat (K p) : Shell p) =
      Shell.sumRange (fun k => factS k + -(c k * (-1 : Shell p) ^ k)) cc +
      factS h * (1 + Shell.sumRange (fun j => d j + -((-1 : Shell p) ^ j * e j)) m) := by
  cases h with
  | zero => exact absurd hh.symm (Nat.succ_ne_zero q)
  | succ a =>
    have e1 := pair_sum hq hh hp hodd c hc
    have e2 : Shell.sumRange (fun k => factS k + -(c k * (-1 : Shell p) ^ k)) (a + 1) =
        Shell.sumRange (fun k => factS k + -(c k * (-1 : Shell p) ^ k)) cc +
        Shell.sumRange (fun t => factS (cc + t) + -(c (cc + t) * (-1 : Shell p) ^ (cc + t))) m := by
      have h0 := Shell.sum_split (fun k => factS k + -(c k * (-1 : Shell p) ^ k)) cc m
      rw [hcm] at h0
      exact h0
    have e3 : Shell.sumRange (fun t => factS (cc + t) + -(c (cc + t) * (-1 : Shell p) ^ (cc + t))) m =
        Shell.sumRange (fun j => factS (a + 1) * (d j + -((-1 : Shell p) ^ j * e j))) m :=
      sum_reflect (fun t => factS (cc + t) + -(c (cc + t) * (-1 : Shell p) ^ (cc + t)))
        (fun j => factS (a + 1) * (d j + -((-1 : Shell p) ^ j * e j))) m
        (fun j t hjt => pair_term hq hh hp hodd c hc d hd0 hd e he
          (Nat.le.intro ((Nat.add_right_comm j 1 t).trans hjt))
          ((congrArg Nat.succ (Nat.add_left_comm j cc t)).trans ((congrArg (fun x => cc + x) hjt).trans hcm)))
    have e4 : Shell.sumRange (fun j => factS (a + 1) * (d j + -((-1 : Shell p) ^ j * e j))) m =
        factS (a + 1) * Shell.sumRange (fun j => d j + -((-1 : Shell p) ^ j * e j)) m :=
      Shell.sum_mul_left (fun j => d j + -((-1 : Shell p) ^ j * e j)) (factS (a + 1)) m
    rw [e1, e2, e3, e4, Shell.left_distrib (factS (a + 1)) 1, Shell.mul_one,
      Shell.add_assoc (Shell.sumRange (fun k => factS k + -(c k * (-1 : Shell p) ^ k)) cc),
      Shell.add_comm (factS (a + 1)) (factS (a + 1) * Shell.sumRange (fun j => d j + -((-1 : Shell p) ^ j * e j)) m)]

/-! ### The sequences on a shell -/

/-- The inverse of a nonzero residue of a prime shell, by Fermat's theorem. -/
def inv (x : Shell p) : Shell p := x ^ (p - 2)

theorem mul_inv {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) {x : Shell p} (hx : x ≠ 0) :
    x * inv x = 1 := by
  have h := Shell.Prime.fermat hp hx
  rw [pred_eq hq] at h
  have e : (inv x : Shell p) = x ^ q :=
    congrArg (fun n => x ^ n) (by rw [← hq]; exact FRC.Nat.add_sub_cancel q 2)
  rw [e, Shell.mul_comm x (x ^ q)]
  exact h

/-- The sequence `d`: `d 0 = -2`, `d (j+1) = -2 d j / (2j + 3)`. -/
def dM : Nat → Shell p
  | 0 => -(1 + 1)
  | j + 1 => -((1 + 1) * dM j) * inv (Shell.ofNat (j + j + 3))

/-- `U = Σ_{k<c} (k! - (-1)^k / k!)`. -/
def UM (cc : Nat) : Shell p :=
  Shell.sumRange (fun k => factS k + -(inv (factS k) * (-1 : Shell p) ^ k)) cc

/-- `V = 1 + Σ_{j<m} (d_j - (-1)^j / d_j)`. -/
def VM (m : Nat) : Shell p :=
  1 + Shell.sumRange (fun j => dM j + -((-1 : Shell p) ^ j * inv (dM j))) m

theorem factS_ne_zero {q : Nat} (hq : q + 2 = p) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) {r : Nat}
    (hr : r < p) : (factS r : Shell p) ≠ 0 := fun e0 => by
  obtain ⟨c, hc⟩ := exists_inv_fact hq hp hodd
  have h1 := hc r hr
  rw [e0, Shell.zero_mul] at h1
  exact Shell.Prime.one_ne_zero hp h1.symm

omit [Pos p] in
theorem odd_lt {q h j : Nat} (hq : q + 2 = p) (hh : h + h = q + 1) (hj : j + 2 ≤ h) : j + j + 3 < p := by
  have e : (j + 2) + (j + 2) = j + j + 4 :=
    congrArg (fun x => x + 2) ((Nat.succ_add (j + 1) j).trans (congrArg Nat.succ (Nat.succ_add j j)))
  have h1 : j + j + 4 ≤ q + 1 := by rw [← e, ← hh]; exact Nat.add_le_add hj hj
  rw [← hq]
  exact Nat.lt_succ_of_le (Nat.le_of_lt h1)

theorem dM_rec {q h : Nat} (hq : q + 2 = p) (hh : h + h = q + 1) (hp : FRC.Nat.isPrime p) (j : Nat)
    (hj : j + 2 ≤ h) : Shell.ofNat (j + j + 3) * (dM (j + 1) : Shell p) = -((1 + 1) * dM j) := by
  have hN : (Shell.ofNat (j + j + 3) : Shell p) ≠ 0 :=
    Shell.Prime.ofNat_ne_zero (Nat.zero_lt_succ (j + j + 2)) (odd_lt hq hh hj)
  show Shell.ofNat (j + j + 3) * (-((1 + 1) * (dM j : Shell p)) * inv (Shell.ofNat (j + j + 3))) = -((1 + 1) * dM j)
  rw [Shell.mul_left_comm, mul_inv hq hp hN, Shell.mul_one]

/-- 24:F2: `K = U + u V` on an odd prime shell `p = 2h + 1`, for every split `c + m = h`. The residues `U` and `V`
are defined with no reference to `u = h!`. -/
theorem mirror {q h cc m : Nat} (hq : q + 2 = p) (hh : h + h = q + 1) (hcm : cc + m = h)
    (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) :
    (Shell.ofNat (K p) : Shell p) = UM cc + factS h * VM m := by
  have hc : ∀ j, j < p → (factS j : Shell p) * inv (factS j) = 1 := fun j hj =>
    mul_inv hq hp (factS_ne_zero hq hp hodd hj)
  have hd := dM_rec (p := p) hq hh hp
  have he : ∀ j, j < m → (dM j : Shell p) * inv (dM j) = 1 := fun j hj => by
    have hjh : j + 1 ≤ h := Nat.le_trans hj (Nat.le.intro ((Nat.add_comm m cc).trans hcm))
    obtain ⟨r, hr⟩ := Nat.le.dest hjh
    have hjr : j + r + 1 = h := (Nat.add_right_comm j r 1).trans hr
    have hfd := fact_d hq hh hp hodd (dM : Nat → Shell p) rfl hd j r hjr
    have hrp : r < p :=
      Nat.lt_of_le_of_lt (Nat.le.intro (show r + (j + 1) = h from (congrArg Nat.succ (Nat.add_comm r j)).trans hjr)) (h_lt hq hh)
    have hne : (dM j : Shell p) ≠ 0 := fun e0 => by
      rw [e0, Shell.mul_zero] at hfd
      exact factS_ne_zero hq hp hodd hrp hfd
    exact mul_inv hq hp hne
  exact mirror_decomposition hq hh hcm hp hodd (fun j => inv (factS j)) hc dM rfl hd (fun j => inv (dM j)) he

/-! ### The mirror on two shells -/

/-- 24:F2: the mirror `U - u V` vanishes on the shell of 103 states (`h = 51`, `c = 26`, `m = 25`). -/
theorem mirror_103 : (UM 26 + -(factS 51 * VM 25) : Shell 103) = 0 := by decide +kernel

/-- 24:F2: the mirror `U - u V` vanishes on the shell of 181 states (`h = 90`, `c = 45`, `m = 45`). -/
theorem mirror_181 : (UM 45 + -(factS 90 * VM 45) : Shell 181) = 0 := by decide +kernel

end Kurepa

end FRC
