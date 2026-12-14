import FrcCore.Nat

/-!
# FrcCore.Theme.KurepaBound — the bound on a short vector (24-kurepa, 24:F3)

A vector of integers is given by two vectors of natural numbers, its positive and its negative part. `dotN n f g` is
the product `Σ_{i<n} f i * g i` of two vectors of natural coordinates. `cauchy` is the inequality
`(f·g)² ≤ (f·f)(g·g)`. `short_vector_bound` is the general statement that the certificate of Theorem 6.3 applies: if
`z = k b + r` with `k ≥ 1`, and `w` has product `0` with `r` and product `N` or `-N` with `b`, then
`N² ≤ (|w|·|w|)(|z|·|z|)`, where `|x|` is the sum of the two parts of `x`. For a vector whose two parts are never both
nonzero at one place, `|x|·|x|` is the sum of the squares of its entries. No axioms.
-/

namespace FRC

namespace Kurepa

/-- The product `Σ_{i<n} f i * g i` of two vectors of `n` natural coordinates. -/
def dotN : Nat → (Nat → Nat) → (Nat → Nat) → Nat
  | 0, _, _ => 0
  | n + 1, f, g => dotN n f g + f n * g n

theorem dotN_congr (f : Nat → Nat) {g h : Nat → Nat} :
    ∀ n, (∀ i, i < n → g i = h i) → dotN n f g = dotN n f h
  | 0, _ => rfl
  | n + 1, H => by
      show dotN n f g + f n * g n = dotN n f h + f n * h n
      rw [dotN_congr f n (fun i hi => H i (Nat.lt_succ_of_lt hi)), H n (Nat.lt_succ_self n)]

theorem dotN_add (f g h : Nat → Nat) : ∀ n, dotN n f (fun i => g i + h i) = dotN n f g + dotN n f h
  | 0 => rfl
  | n + 1 => by
      show dotN n f (fun i => g i + h i) + f n * (g n + h n) = dotN n f g + f n * g n + (dotN n f h + f n * h n)
      rw [dotN_add f g h n, Nat.mul_add, FRC.Nat.add_add_add_comm]

theorem dotN_add_left (f f' g : Nat → Nat) : ∀ n, dotN n (fun i => f i + f' i) g = dotN n f g + dotN n f' g
  | 0 => rfl
  | n + 1 => by
      show dotN n (fun i => f i + f' i) g + (f n + f' n) * g n = dotN n f g + f n * g n + (dotN n f' g + f' n * g n)
      rw [dotN_add_left f f' g n, FRC.Nat.add_mul, FRC.Nat.add_add_add_comm]

theorem dotN_smul (f g : Nat → Nat) (k : Nat) : ∀ n, dotN n f (fun i => k * g i) = k * dotN n f g
  | 0 => rfl
  | n + 1 => by
      show dotN n f (fun i => k * g i) + f n * (k * g n) = k * (dotN n f g + f n * g n)
      rw [dotN_smul f g k n, Nat.mul_add, FRC.Nat.mul_left_comm (f n) k (g n)]

/-! ### The inequality of Cauchy and Schwarz on natural numbers -/

theorem nat_mul_mul_mul_comm (a b c d : Nat) : a * b * (c * d) = a * c * (b * d) := by
  rw [FRC.Nat.mul_assoc a b (c * d), FRC.Nat.mul_left_comm b c d, ← FRC.Nat.mul_assoc a c (b * d)]

theorem two_mul_le_sq_of_le {x y : Nat} (h : x ≤ y) : 2 * (x * y) ≤ x * x + y * y := by
  cases Nat.le.dest h with
  | intro d hd =>
    subst hd
    have h1 : (x + d) * (x + d) = x * (x + d) + d * (x + d) := FRC.Nat.add_mul x d (x + d)
    have h2 : d * x ≤ d * (x + d) := Nat.mul_le_mul_left d (Nat.le_add_right x d)
    have h3 : x * x + d * x = x * (x + d) := by
      rw [← FRC.Nat.add_mul x d x, Nat.mul_comm (x + d) x]
    have h4 : 2 * (x * (x + d)) = x * x + (x * (x + d) + d * x) := by
      rw [Nat.two_mul, Nat.add_left_comm (x * x) (x * (x + d)) (d * x), h3]
    rw [h4, h1]
    exact Nat.add_le_add_left (Nat.add_le_add_left h2 _) _

theorem two_mul_le_sq (x y : Nat) : 2 * (x * y) ≤ x * x + y * y := by
  cases Nat.le_total x y with
  | inl h => exact two_mul_le_sq_of_le h
  | inr h =>
    have := two_mul_le_sq_of_le h
    rw [Nat.mul_comm y x, Nat.add_comm (y * y) (x * x)] at this
    exact this

/-- For all `s` and `t`: `2 (s t) (f·g) ≤ s² (f·f) + t² (g·g)`. -/
theorem dotN_weighted (f g : Nat → Nat) (s t : Nat) :
    ∀ n, 2 * (s * t * dotN n f g) ≤ s * s * dotN n f f + t * t * dotN n g g
  | 0 => Nat.le_refl _
  | n + 1 => by
      show 2 * (s * t * (dotN n f g + f n * g n))
        ≤ s * s * (dotN n f f + f n * f n) + t * t * (dotN n g g + g n * g n)
      have ih := dotN_weighted f g s t n
      have tm := two_mul_le_sq (s * f n) (t * g n)
      rw [nat_mul_mul_mul_comm s (f n) t (g n), nat_mul_mul_mul_comm s (f n) s (f n),
        nat_mul_mul_mul_comm t (g n) t (g n)] at tm
      rw [Nat.mul_add (s * t), Nat.mul_add 2, Nat.mul_add (s * s), Nat.mul_add (t * t),
        FRC.Nat.add_add_add_comm]
      exact Nat.add_le_add ih tm

theorem add_eq_zero_left : ∀ {a b : Nat}, a + b = 0 → a = 0
  | _, 0, h => h
  | _, _ + 1, h => Nat.noConfusion h

theorem add_eq_zero_right : ∀ {a b : Nat}, a + b = 0 → b = 0
  | _, 0, _ => rfl
  | _, _ + 1, h => Nat.noConfusion h

theorem mul_self_eq_zero : ∀ {x : Nat}, x * x = 0 → x = 0
  | 0, _ => rfl
  | x + 1, h => by
      have h' : (x + 1) * x + x + 1 = 0 := h
      exact Nat.noConfusion h'

theorem dotN_zero_of_sq_zero (f g : Nat → Nat) : ∀ n, dotN n g g = 0 → dotN n f g = 0
  | 0, _ => rfl
  | n + 1, h => by
      have h' : dotN n g g + g n * g n = 0 := h
      have hg : g n = 0 := mul_self_eq_zero (add_eq_zero_right h')
      show dotN n f g + f n * g n = 0
      rw [dotN_zero_of_sq_zero f g n (add_eq_zero_left h'), hg, Nat.mul_zero]

theorem le_of_mul_le_mul_left' {a b c : Nat} (ha : 0 < a) (h : a * b ≤ a * c) : b ≤ c := by
  cases Nat.lt_or_ge c b with
  | inl hlt =>
    have : c * a < b * a := FRC.Nat.mul_lt_mul_of_lt_of_pos hlt ha
    rw [Nat.mul_comm c a, Nat.mul_comm b a] at this
    exact absurd (Nat.lt_of_lt_of_le this h) (Nat.lt_irrefl _)
  | inr hge => exact hge

/-- 24:F3, the inequality of Cauchy and Schwarz: `(f·g)² ≤ (f·f)(g·g)`. -/
theorem cauchy (f g : Nat → Nat) (n : Nat) :
    dotN n f g * dotN n f g ≤ dotN n f f * dotN n g g := by
  cases Nat.lt_or_ge 0 (dotN n g g) with
  | inr h0 =>
    have hz : dotN n g g = 0 := Nat.le_antisymm h0 (Nat.zero_le _)
    rw [dotN_zero_of_sq_zero f g n hz]
    exact Nat.zero_le _
  | inl hpos =>
    have h := dotN_weighted f g (dotN n g g) (dotN n f g) n
    -- with B = g·g, D = f·g, A = f·f :  2 (B D D) ≤ B B A + D D B
    rw [Nat.two_mul, FRC.Nat.mul_assoc (dotN n g g) (dotN n f g) (dotN n f g),
      FRC.Nat.mul_assoc (dotN n g g) (dotN n g g) (dotN n f f),
      Nat.mul_comm (dotN n f g * dotN n f g) (dotN n g g)] at h
    have h2 := FRC.Nat.le_of_add_le_add_right h
    have h3 := le_of_mul_le_mul_left' hpos h2
    rw [Nat.mul_comm (dotN n g g) (dotN n f f)] at h3
    exact h3

/-! ### The bound -/

theorem sum_of_three (x1 y1 z1 x2 y2 z2 : Nat) :
    x1 + y1 + z1 + (x2 + y2 + z2) = x1 + x2 + (y1 + y2) + (z1 + z2) := by
  rw [FRC.Nat.add_add_add_comm (x1 + y1) z1 (x2 + y2) z2, FRC.Nat.add_add_add_comm x1 y1 x2 y2]

/-- The arithmetic of the bound: from the two products of `z = k b + r` with the parts of `w`. -/
theorem bound_balance {a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 k N : Nat}
    (E1 : a1 + k * b1 + c1 = a2 + k * b2 + c2) (E2 : a3 + k * b3 + c3 = a4 + k * b4 + c4)
    (hr : c2 + c3 = c1 + c4) (hb : b2 + b3 = b1 + b4 + N ∨ b1 + b4 = b2 + b3 + N) :
    k * N ≤ a1 + a4 + (a2 + a3) := by
  have S : a1 + k * b1 + c1 + (a4 + k * b4 + c4) = a2 + k * b2 + c2 + (a3 + k * b3 + c3) := by
    rw [E1, E2]
  have S1 : a1 + a4 + (k * b1 + k * b4) + (c1 + c4) = a2 + a3 + (k * b2 + k * b3) + (c2 + c3) := by
    rw [← sum_of_three, ← sum_of_three]; exact S
  rw [hr] at S1
  have T := FRC.Nat.add_right_cancel S1
  rw [← Nat.mul_add, ← Nat.mul_add] at T
  cases hb with
  | inl h =>
    rw [h, Nat.mul_add k (b1 + b4) N] at T
    have T' : a1 + a4 + k * (b1 + b4) = a2 + a3 + k * N + k * (b1 + b4) := by
      rw [Nat.add_assoc (a2 + a3) (k * N) (k * (b1 + b4)), Nat.add_comm (k * N) (k * (b1 + b4))]; exact T
    have U := FRC.Nat.add_right_cancel T'
    rw [U]
    exact Nat.le_trans (Nat.le_add_left (k * N) (a2 + a3)) (Nat.le_add_right _ _)
  | inr h =>
    rw [h, Nat.mul_add k (b2 + b3) N] at T
    have T' : a1 + a4 + k * N + k * (b2 + b3) = a2 + a3 + k * (b2 + b3) := by
      rw [Nat.add_assoc (a1 + a4) (k * N) (k * (b2 + b3)), Nat.add_comm (k * N) (k * (b2 + b3))]; exact T
    have U := FRC.Nat.add_right_cancel T'
    rw [← U]
    exact Nat.le_trans (Nat.le_add_left (k * N) (a1 + a4)) (Nat.le_add_left _ _)

/-- 24:F3, the bound on a short vector. The vectors `w`, `z`, `b`, `r` of `n` integers are given by their positive
and negative parts. Let `z = k b + r` with `k ≥ 1`, let the product of `w` with `r` be `0`, and let the product of `w`
with `b` be `N` or `-N`. Then `N² ≤ (|w|·|w|)(|z|·|z|)`. -/
theorem short_vector_bound (n k N : Nat) (wp wn zp zn bp bn rp rn : Nat → Nat) (hk : 1 ≤ k)
    (hz : ∀ i, i < n → zp i + k * bn i + rn i = zn i + k * bp i + rp i)
    (hr : dotN n wp rp + dotN n wn rn = dotN n wp rn + dotN n wn rp)
    (hb : dotN n wp bp + dotN n wn bn = dotN n wp bn + dotN n wn bp + N
        ∨ dotN n wp bn + dotN n wn bp = dotN n wp bp + dotN n wn bn + N) :
    N * N ≤ dotN n (fun i => wp i + wn i) (fun i => wp i + wn i)
        * dotN n (fun i => zp i + zn i) (fun i => zp i + zn i) := by
  have lin : ∀ u : Nat → Nat, dotN n u zp + k * dotN n u bn + dotN n u rn
      = dotN n u zn + k * dotN n u bp + dotN n u rp := by
    intro u
    have e := dotN_congr u n hz
    have l1 : dotN n u (fun i => zp i + k * bn i + rn i) = dotN n u zp + k * dotN n u bn + dotN n u rn := by
      rw [dotN_add u (fun i => zp i + k * bn i) rn n, dotN_add u zp (fun i => k * bn i) n, dotN_smul u bn k n]
    have l2 : dotN n u (fun i => zn i + k * bp i + rp i) = dotN n u zn + k * dotN n u bp + dotN n u rp := by
      rw [dotN_add u (fun i => zn i + k * bp i) rp n, dotN_add u zn (fun i => k * bp i) n, dotN_smul u bp k n]
    rw [← l1, ← l2]; exact e
  have hkN := bound_balance (lin wp) (lin wn) hr hb
  -- the product of |w| with |z|
  have hT : dotN n (fun i => wp i + wn i) (fun i => zp i + zn i)
      = dotN n wp zp + dotN n wn zn + (dotN n wp zn + dotN n wn zp) := by
    rw [dotN_add_left wp wn (fun i => zp i + zn i) n, dotN_add wp zp zn n, dotN_add wn zp zn n,
      Nat.add_comm (dotN n wn zp) (dotN n wn zn), FRC.Nat.add_add_add_comm]
  have hN : N ≤ dotN n (fun i => wp i + wn i) (fun i => zp i + zn i) := by
    rw [hT]
    have h1 : N ≤ k * N := by
      have := Nat.mul_le_mul_right N hk
      rw [Nat.one_mul] at this
      exact this
    exact Nat.le_trans h1 hkN
  exact Nat.le_trans (Nat.mul_le_mul hN hN) (cauchy _ _ n)

/-- 24:F3: for a vector whose positive and negative parts are never both nonzero at one place, `|x|·|x|` is the sum of the
squares of the two parts: the sum of the squares of the entries of the integer vector. -/
theorem norm_of_parts (wp wn : Nat → Nat) :
    ∀ n, (∀ i, i < n → wp i = 0 ∨ wn i = 0) →
      dotN n (fun i => wp i + wn i) (fun i => wp i + wn i) = dotN n wp wp + dotN n wn wn
  | 0, _ => rfl
  | n + 1, H => by
      show dotN n (fun i => wp i + wn i) (fun i => wp i + wn i) + (wp n + wn n) * (wp n + wn n)
          = dotN n wp wp + wp n * wp n + (dotN n wn wn + wn n * wn n)
      rw [norm_of_parts wp wn n (fun i hi => H i (Nat.lt_succ_of_lt hi))]
      cases H n (Nat.lt_succ_self n) with
      | inl h => rw [h, Nat.zero_add, Nat.zero_mul, Nat.add_zero, Nat.add_assoc]
      | inr h => rw [h, Nat.add_zero (wp n), Nat.zero_mul, Nat.add_zero, Nat.add_right_comm]

end Kurepa

end FRC
