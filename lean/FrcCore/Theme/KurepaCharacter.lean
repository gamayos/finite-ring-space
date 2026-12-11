import FrcCore.Theme.KurepaDecomp
import FrcCore.Theme.KurepaBellRec

/-!
# FrcCore.Theme.KurepaCharacter — the characters of the factorials on a prime `4m + 3` (24-kurepa)

On a prime shell `p = 2h + 1` the quadratic character of a nonzero residue is `x ↦ x^h`, with the values `1` and
`-1` (Euler's form). Let `S` be the number of `k < p` whose factorial has the character `1`, and `N` the number of
those with the character `-1`. On a prime `p = 4n + 3`, where `h = 2n + 1` and `u = h!` is `1` or `-1`,
`S - N ≡ u + h - 1 (mod 4)` (`character_count`, `character_count_mod`). The reflection
`χ((p - 1 - k)!) = (-1)^(k+1) χ(k!)` pairs the factorials: a pair with `k` even holds one of each character, and a
pair with `k` odd holds two of the same. No axioms.
-/

namespace FRC

namespace Kurepa

variable {p : Nat} [Pos p]

/-! ### Indicators -/

/-- The indicator of an equality of residues. -/
def is (x y : Shell p) : Nat := if x = y then 1 else 0

omit [Pos p] in
theorem is_self (x : Shell p) : is x x = 1 := ite_eq_left rfl

omit [Pos p] in
theorem is_ne {x y : Shell p} (h : x ≠ y) : is x y = 0 := ite_eq_right h

theorem is_neg_one (y : Shell p) : is (-y) 1 = is y (-1) :=
  match decEq y (-1) with
  | isTrue e => by rw [e, Shell.neg_neg, is_self, is_self]
  | isFalse e => by rw [is_ne e, is_ne (fun h => e (by rw [← h, Shell.neg_neg]))]

theorem is_neg_neg (y : Shell p) : is (-y) (-1) = is y 1 :=
  match decEq y 1 with
  | isTrue e => by rw [e, is_self, is_self]
  | isFalse e => by rw [is_ne e, is_ne (fun h => e (by rw [← Shell.neg_neg y, h, Shell.neg_neg]))]

theorem is_pm_sum (h1 : (-1 : Shell p) ≠ 1) {y : Shell p} (hy : y = 1 ∨ y = -1) :
    is y 1 + is y (-1) = 1 := by
  cases hy with
  | inl e => rw [e, is_self, is_ne (fun h => h1 h.symm)]
  | inr e => rw [e, is_self, is_ne h1]

theorem pm_of_sq (hp : FRC.Nat.isPrime p) {y : Shell p} (h : y * y = 1) : y = 1 ∨ y = -1 := by
  have e : (y + 1) * (y + -1) = 0 := by rw [diff_squares, h, Shell.one_mul, Shell.add_neg]
  cases Shell.Prime.mul_eq_zero hp e with
  | inl e1 => exact Or.inr (Shell.eq_neg_of_add_eq_zero e1)
  | inr e2 => exact Or.inl (Shell.Prime.eq_of_sub_eq_zero e2)

/-! ### Sums of counts -/

theorem sumN_split (φ : Nat → Nat) (n : Nat) : ∀ k, sumN φ (n + k) = sumN φ n + sumN (fun t => φ (n + t)) k
  | 0 => rfl
  | k + 1 => by
    show sumN φ (n + k) + φ (n + k) = sumN φ n + (sumN (fun t => φ (n + t)) k + φ (n + k))
    rw [sumN_split φ n k, Nat.add_assoc]

theorem sumN_reflect (A B : Nat → Nat) : ∀ m, (∀ j t, j + t + 1 = m → A t = B j) → sumN A m = sumN B m
  | 0, _ => rfl
  | m + 1, h => by
    have e1 : sumN A (m + 1) = A 0 + sumN (fun t => A (t + 1)) m := sumN_succ' A m
    have ih : sumN (fun t => A (t + 1)) m = sumN B m :=
      sumN_reflect (fun t => A (t + 1)) B m (fun j t hjt => h j (t + 1) (congrArg Nat.succ hjt))
    have e0 : A 0 = B m := h m 0 rfl
    show sumN A (m + 1) = sumN B m + B m
    rw [e1, ih, e0]
    exact Nat.add_comm _ _

theorem sumN_pairs (g : Nat → Nat) : ∀ n, sumN g (n + n) = sumN (fun i => g (i + i) + g (i + i + 1)) n
  | 0 => rfl
  | n + 1 => by
    have e : sumN g (n + 1 + (n + 1)) = sumN g (n + n) + g (n + n) + g (n + n + 1) :=
      congrArg (fun k => sumN g (k + 1)) (Nat.add_right_comm n 1 n)
    show sumN g (n + 1 + (n + 1)) = sumN (fun i => g (i + i) + g (i + i + 1)) n + (g (n + n) + g (n + n + 1))
    rw [e, sumN_pairs g n, Nat.add_assoc]

/-- A sum over `h + (h + 1)` indices, folded onto the first `h` by a reflection. -/
theorem sumN_fold (φ ψ : Nat → Nat) (h : Nat) (hr : ∀ j t, j + t + 1 = h → φ (h + (t + 1)) = ψ j) :
    sumN φ (h + (h + 1)) = φ h + sumN (fun j => φ j + ψ j) h := by
  have e1 := sumN_split φ h (h + 1)
  have e2 : sumN (fun t => φ (h + t)) (h + 1) = φ h + sumN (fun t => φ (h + (t + 1))) h :=
    sumN_succ' (fun t => φ (h + t)) h
  have e3 : sumN (fun t => φ (h + (t + 1))) h = sumN ψ h := sumN_reflect (fun t => φ (h + (t + 1))) ψ h hr
  rw [e1, e2, e3, sumN_add φ ψ h]
  exact Nat.add_left_comm _ _ _

/-- The count behind 24:F4: with `a i + b i = 1`, `Σ (1 + 2 a i) + 4 Σ b i = Σ (1 + 2 b i) + 2n`. -/
theorem count_alg (a b : Nat → Nat) : ∀ n, (∀ i, i < n → a i + b i = 1) →
    sumN (fun i => 1 + (a i + a i)) n + ((sumN b n + sumN b n) + (sumN b n + sumN b n)) =
      sumN (fun i => 1 + (b i + b i)) n + (n + n)
  | 0, _ => rfl
  | n + 1, h => by
    have ih := count_alg a b n (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hn := h n (Nat.lt_succ_self n)
    have eterm : (1 + (a n + a n)) + ((b n + b n) + (b n + b n)) = (1 + (b n + b n)) + 2 := by
      rw [Nat.add_assoc 1 (a n + a n), ← Nat.add_assoc (a n + a n) (b n + b n) (b n + b n),
        FRC.Nat.add_add_add_comm (a n) (a n) (b n) (b n), hn, Nat.add_comm (1 + 1) (b n + b n),
        ← Nat.add_assoc 1 (b n + b n) (1 + 1)]
    have eQ : (sumN b n + b n + (sumN b n + b n)) + (sumN b n + b n + (sumN b n + b n)) =
        ((sumN b n + sumN b n) + (sumN b n + sumN b n)) + ((b n + b n) + (b n + b n)) := by
      rw [FRC.Nat.add_add_add_comm (sumN b n) (b n) (sumN b n) (b n),
        FRC.Nat.add_add_add_comm (sumN b n + sumN b n) (b n + b n) (sumN b n + sumN b n) (b n + b n)]
    have en : n + 1 + (n + 1) = n + n + 2 := congrArg Nat.succ (Nat.succ_add n n)
    show sumN (fun i => 1 + (a i + a i)) n + (1 + (a n + a n)) +
        ((sumN b n + b n + (sumN b n + b n)) + (sumN b n + b n + (sumN b n + b n))) =
      sumN (fun i => 1 + (b i + b i)) n + (1 + (b n + b n)) + (n + 1 + (n + 1))
    rw [eQ, FRC.Nat.add_add_add_comm (sumN (fun i => 1 + (a i + a i)) n) (1 + (a n + a n)), ih, eterm, en,
      FRC.Nat.add_add_add_comm (sumN (fun i => 1 + (b i + b i)) n) (n + n)]

/-! ### The character -/

/-- The character of `k!` in Euler's form: `(k!)^h`. -/
def chiF (h k : Nat) : Shell p := (factS k : Shell p) ^ h

/-- The indicator that `k!` has the character `v`. -/
def I (h : Nat) (v : Shell p) (k : Nat) : Nat := is (chiF h k) v

/-- The indicator that the reflected factorial `(p - 1 - k)!` has the character `v`. -/
def RI (h : Nat) (v : Shell p) (k : Nat) : Nat := is ((-1 : Shell p) ^ (k + 1) * chiF h k) v

theorem chiF_sq {q h : Nat} (hq : q + 2 = p) (hh : h + h = q + 1) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1)
    {k : Nat} (hk : k < p) : (chiF h k : Shell p) * chiF h k = 1 := by
  have hf := Shell.Prime.fermat hp (factS_ne_zero hq hp hodd hk)
  rw [pred_eq hq, ← hh, Shell.pow_add] at hf
  exact hf

theorem sign_pow {h : Nat} (hs : (-1 : Shell p) ^ h = -1) :
    ∀ k : Nat, ((-1 : Shell p) ^ k) ^ h = (-1 : Shell p) ^ k
  | 0 => Shell.one_pow h
  | k + 1 => by
    show ((-1 : Shell p) ^ k * -1) ^ h = (-1 : Shell p) ^ k * -1
    rw [Shell.mul_pow, sign_pow hs k, hs]

/-- The reflection of the character: `χ(m!) = (-1)^(j+1) χ(j!)` for `j + m = p - 1`. -/
theorem chiF_reflect {q h : Nat} (hq : q + 2 = p) (hh : h + h = q + 1) (hp : FRC.Nat.isPrime p)
    (hodd : p % 2 = 1) (hs : (-1 : Shell p) ^ h = -1) {j m : Nat} (hjm : j + m = q + 1) :
    (chiF h m : Shell p) = (-1 : Shell p) ^ (j + 1) * chiF h j := by
  have hj : j < p := by
    rw [← hq]
    exact Nat.lt_succ_of_le (Nat.le.intro hjm)
  have e1 : (chiF h j : Shell p) * chiF h m = (-1 : Shell p) ^ (j + 1) := by
    show (factS j : Shell p) ^ h * (factS m : Shell p) ^ h = (-1 : Shell p) ^ (j + 1)
    rw [← Shell.mul_pow, wilson_reflection hq hp hodd j m hjm, sign_pow hs (j + 1)]
  calc (chiF h m : Shell p) = (chiF h j * chiF h j) * chiF h m := by
        rw [chiF_sq hq hh hp hodd hj, Shell.one_mul]
    _ = chiF h j * (chiF h j * chiF h m) := Shell.mul_assoc _ _ _
    _ = (-1 : Shell p) ^ (j + 1) * chiF h j := by rw [e1, Shell.mul_comm]

theorem RI_even (h : Nat) (v : Shell p) (i : Nat) : RI h v (i + i) = is (-(chiF h (i + i) : Shell p)) v := by
  show is ((-1 : Shell p) ^ (i + i + 1) * chiF h (i + i)) v = is (-(chiF h (i + i) : Shell p)) v
  rw [Shell.pow_succ, neg_one_pow_even, Shell.one_mul, Shell.neg_one_mul]

theorem RI_odd (h : Nat) (v : Shell p) (i : Nat) : RI h v (i + i + 1) = I h v (i + i + 1) := by
  show is ((-1 : Shell p) ^ (i + i + 1 + 1) * chiF h (i + i + 1)) v = is (chiF h (i + i + 1)) v
  rw [Shell.pow_succ, Shell.pow_succ, neg_one_pow_even, Shell.one_mul, neg_one_sq, Shell.one_mul]

/-- The count of the factorials with the character `v`, folded onto the first half. -/
theorem I_fold {q h : Nat} (hq : q + 2 = p) (hh : h + h = q + 1) (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1)
    (hs : (-1 : Shell p) ^ h = -1) (v : Shell p) :
    sumN (I h v) p = I h v h + sumN (fun j => I h v j + RI h v j) h := by
  have hpp : h + (h + 1) = p := (congrArg Nat.succ hh).trans hq
  have hr : ∀ j t, j + t + 1 = h → I h v (h + (t + 1)) = RI h v j := fun j t hjt => by
    have hjm : j + (h + (t + 1)) = q + 1 :=
      (Nat.add_left_comm j h (t + 1)).trans ((congrArg (fun x => h + x) hjt).trans hh)
    show is (chiF h (h + (t + 1))) v = is ((-1 : Shell p) ^ (j + 1) * chiF h j) v
    rw [chiF_reflect hq hh hp hodd hs hjm]
  have e := sumN_fold (I h v) (RI h v) h hr
  rw [hpp] at e
  exact e

/-- The first half in pairs, for `h = 2n + 1`. -/
theorem I_pairs {q h n : Nat} (hq : q + 2 = p) (hh : h + h = q + 1) (hn : n + n + 1 = h)
    (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) (v : Shell p)
    (hv : ∀ y : Shell p, y = 1 ∨ y = -1 → is y v + is (-y) v = 1) :
    sumN (fun j => I h v j + RI h v j) h =
      sumN (fun i => 1 + (I h v (i + i + 1) + I h v (i + i + 1))) n + 1 := by
  have hlt : ∀ j, j < h → j < p := fun j hj => Nat.lt_trans hj (h_lt hq hh)
  have hev : ∀ i, i + i < h → I h v (i + i) + RI h v (i + i) = 1 := fun i hi => by
    rw [RI_even]
    exact hv (chiF h (i + i)) (pm_of_sq hp (chiF_sq hq hh hp hodd (hlt (i + i) hi)))
  have hterm : ∀ i, i < n → (I h v (i + i) + RI h v (i + i)) + (I h v (i + i + 1) + RI h v (i + i + 1)) =
      1 + (I h v (i + i + 1) + I h v (i + i + 1)) := fun i hi => by
    have hi2 : i + i < h := by
      rw [← hn]
      exact Nat.lt_succ_of_le (Nat.add_le_add (Nat.le_of_lt hi) (Nat.le_of_lt hi))
    rw [hev i hi2, RI_odd]
  have e0 : sumN (fun j => I h v j + RI h v j) h =
      sumN (fun j => I h v j + RI h v j) (n + n) + (I h v (n + n) + RI h v (n + n)) :=
    congrArg (sumN (fun j => I h v j + RI h v j)) hn.symm
  rw [e0, sumN_pairs (fun j => I h v j + RI h v j) n, sumN_congr n hterm,
    hev n (by rw [← hn]; exact Nat.lt_succ_self (n + n))]

/-! ### The count -/

/-- 24:F4: on a prime `p = 4n + 3`, with `h = 2n + 1` and `u = h!`. `S` counts the `k < p` whose factorial has
the character `1`, `N` those with the character `-1`, and `Q` the odd `k < h` with the character `-1`.
If `u = 1` then `S + 4Q = N + h`. If `u = -1` then `S + 2 + 4Q = N + h`. -/
theorem character_count {q h n : Nat} (hq : q + 2 = p) (hh : h + h = q + 1) (hn : n + n + 1 = h)
    (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) :
    ((factS h : Shell p) = 1 ∧
      sumN (I h (1 : Shell p)) p +
        ((sumN (fun i => I h (-1 : Shell p) (i + i + 1)) n + sumN (fun i => I h (-1 : Shell p) (i + i + 1)) n) +
         (sumN (fun i => I h (-1 : Shell p) (i + i + 1)) n + sumN (fun i => I h (-1 : Shell p) (i + i + 1)) n)) =
      sumN (I h (-1 : Shell p)) p + h) ∨
    ((factS h : Shell p) = -1 ∧
      sumN (I h (1 : Shell p)) p + 2 +
        ((sumN (fun i => I h (-1 : Shell p) (i + i + 1)) n + sumN (fun i => I h (-1 : Shell p) (i + i + 1)) n) +
         (sumN (fun i => I h (-1 : Shell p) (i + i + 1)) n + sumN (fun i => I h (-1 : Shell p) (i + i + 1)) n)) =
      sumN (I h (-1 : Shell p)) p + h) := by
  have h1 : (-1 : Shell p) ≠ 1 := Shell.Prime.neg_one_ne_one (two_lt hq hodd)
  have hs : (-1 : Shell p) ^ h = -1 := by rw [← hn, Shell.pow_succ, neg_one_pow_even, Shell.one_mul]
  have hu : (factS h : Shell p) = 1 ∨ (factS h : Shell p) = -1 := by
    apply pm_of_sq hp
    rw [half_factorial_square hq hh hp hodd, Shell.pow_succ, hs]
    exact neg_one_sq
  have hv1 : ∀ y : Shell p, y = 1 ∨ y = -1 → is y 1 + is (-y) 1 = 1 := fun y hy => by
    rw [is_neg_one]; exact is_pm_sum h1 hy
  have hv2 : ∀ y : Shell p, y = 1 ∨ y = -1 → is y (-1) + is (-y) (-1) = 1 := fun y hy => by
    rw [is_neg_neg, Nat.add_comm]; exact is_pm_sum h1 hy
  have eS := (I_fold hq hh hp hodd hs (1 : Shell p)).trans
    (congrArg (fun x => I h (1 : Shell p) h + x) (I_pairs hq hh hn hp hodd (1 : Shell p) hv1))
  have eN := (I_fold hq hh hp hodd hs (-1 : Shell p)).trans
    (congrArg (fun x => I h (-1 : Shell p) h + x) (I_pairs hq hh hn hp hodd (-1 : Shell p) hv2))
  have hab : ∀ i, i < n → I h (1 : Shell p) (i + i + 1) + I h (-1 : Shell p) (i + i + 1) = 1 := fun i hi => by
    have hlt : i + i + 1 < p := by
      have h3 : i + i + 1 < h := by
        rw [← hn]
        exact Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi i) (Nat.add_le_add (Nat.le_of_lt hi) (Nat.le_refl n)))
      exact Nat.lt_trans h3 (h_lt hq hh)
    exact is_pm_sum h1 (pm_of_sq hp (chiF_sq hq hh hp hodd hlt))
  have halg := count_alg (fun i => I h (1 : Shell p) (i + i + 1)) (fun i => I h (-1 : Shell p) (i + i + 1)) n hab
  cases hu with
  | inl e =>
    refine Or.inl ⟨e, ?_⟩
    have e1 : I h (1 : Shell p) h = 1 := by
      show is ((factS h : Shell p) ^ h) 1 = 1
      rw [e, Shell.one_pow]; exact is_self 1
    have e2 : I h (-1 : Shell p) h = 0 := by
      show is ((factS h : Shell p) ^ h) (-1) = 0
      rw [e, Shell.one_pow]; exact is_ne (fun x => h1 x.symm)
    rw [eS, eN, e1, e2, Nat.zero_add, Nat.add_assoc 1,
      Nat.add_right_comm (sumN (fun i => 1 + (I h (1 : Shell p) (i + i + 1) + I h (1 : Shell p) (i + i + 1))) n) 1,
      halg, ← hn]
    exact (Nat.add_comm 1 _).trans (congrArg Nat.succ (Nat.add_right_comm _ (n + n) 1))
  | inr e =>
    refine Or.inr ⟨e, ?_⟩
    have e1 : I h (1 : Shell p) h = 0 := by
      show is ((factS h : Shell p) ^ h) 1 = 0
      rw [e, hs]; exact is_ne h1
    have e2 : I h (-1 : Shell p) h = 1 := by
      show is ((factS h : Shell p) ^ h) (-1) = 1
      rw [e, hs]; exact is_self (-1)
    rw [eS, eN, e1, e2, Nat.zero_add,
      Nat.add_right_comm (sumN (fun i => 1 + (I h (1 : Shell p) (i + i + 1) + I h (1 : Shell p) (i + i + 1))) n + 1) 2,
      Nat.add_right_comm (sumN (fun i => 1 + (I h (1 : Shell p) (i + i + 1) + I h (1 : Shell p) (i + i + 1))) n) 1,
      halg, ← hn, Nat.add_assoc 1]
    exact (congrArg (fun x => x + 2) (Nat.add_right_comm _ (n + n) 1)).trans (Nat.add_comm _ 1)

theorem four_mul (Q : Nat) : 4 * Q = (Q + Q) + (Q + Q) := by
  rw [Nat.mul_comm]
  show (((0 + Q) + Q) + Q) + Q = (Q + Q) + (Q + Q)
  rw [Nat.zero_add, Nat.add_assoc (Q + Q) Q Q]

theorem mod_four_drop (S Q : Nat) : (S + ((Q + Q) + (Q + Q))) % 4 = S % 4 := by
  rw [← four_mul, Nat.add_comm]
  exact FRC.Nat.add_mul_mod_self_left S Q 4 (by decide)

/-- 24:F4, modulo 4: `S - N ≡ u + h - 1`. If `u = 1` then `S ≡ N + h`. If `u = -1` then `S + 2 ≡ N + h`. -/
theorem character_count_mod {q h n : Nat} (hq : q + 2 = p) (hh : h + h = q + 1) (hn : n + n + 1 = h)
    (hp : FRC.Nat.isPrime p) (hodd : p % 2 = 1) :
    ((factS h : Shell p) = 1 ∧ sumN (I h (1 : Shell p)) p % 4 = (sumN (I h (-1 : Shell p)) p + h) % 4) ∨
    ((factS h : Shell p) = -1 ∧ (sumN (I h (1 : Shell p)) p + 2) % 4 = (sumN (I h (-1 : Shell p)) p + h) % 4) := by
  cases character_count hq hh hn hp hodd with
  | inl e => exact Or.inl ⟨e.1, (mod_four_drop _ _).symm.trans (congrArg (fun x => x % 4) e.2)⟩
  | inr e => exact Or.inr ⟨e.1, (mod_four_drop _ _).symm.trans (congrArg (fun x => x % 4) e.2)⟩

end Kurepa

end FRC
