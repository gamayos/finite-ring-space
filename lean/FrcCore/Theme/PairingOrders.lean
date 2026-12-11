/-!
# The orders of a pairing with a conjugation (48-monster, row F3)

The two orders of ledger row 48:F3, proved from the properties of the pairing that rows 48:A8 and
48:A9 import.  No curve is constructed here.  The theorems hold for every abelian group with a
conjugation and a pairing that have the properties named in the hypotheses.  Lean core only.
-/
namespace FRC.PairingOrders

universe u v

/-- An abelian group, written additively. -/
structure Group (E : Type u) where
  add : E → E → E
  zero : E
  neg : E → E
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add : ∀ a, add (neg a) a = zero

variable {E : Type u} {V : Type v}

/-- `k` copies of a point. -/
def Group.nsmul (G : Group E) : Nat → E → E
  | 0, _ => G.zero
  | k + 1, R => G.add (G.nsmul k R) R

theorem Group.add_zero (G : Group E) (a : E) : G.add a G.zero = a := by
  rw [G.add_comm]; exact G.zero_add a

theorem Group.cancel (G : Group E) {a b c : E} (h : G.add a b = G.add a c) : b = c := by
  have h1 : G.add (G.neg a) (G.add a b) = G.add (G.neg a) (G.add a c) :=
    congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.neg_add, G.zero_add, G.zero_add] at h1
  exact h1

theorem Group.shuffle (G : Group E) (a b c d : E) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [G.add_assoc a b (G.add c d), ← G.add_assoc b c d, G.add_comm b c, G.add_assoc c b d,
    ← G.add_assoc a c (G.add b d)]

theorem Group.nsmul_zero (G : Group E) (k : Nat) : G.nsmul k G.zero = G.zero := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show G.add (G.nsmul k G.zero) G.zero = G.zero
    rw [ih]; exact G.zero_add _

theorem Group.nsmul_add (G : Group E) (a b : Nat) (R : E) :
    G.nsmul (a + b) R = G.add (G.nsmul a R) (G.nsmul b R) := by
  induction b with
  | zero =>
    show G.nsmul a R = G.add (G.nsmul a R) G.zero
    exact (G.add_zero _).symm
  | succ b ih =>
    show G.add (G.nsmul (a + b) R) R = G.add (G.nsmul a R) (G.add (G.nsmul b R) R)
    rw [ih, G.add_assoc]

theorem Group.nsmul_dist (G : Group E) (k : Nat) (R S : E) :
    G.nsmul k (G.add R S) = G.add (G.nsmul k R) (G.nsmul k S) := by
  induction k with
  | zero =>
    show G.zero = G.add G.zero G.zero
    exact (G.zero_add _).symm
  | succ k ih =>
    show G.add (G.nsmul k (G.add R S)) (G.add R S)
      = G.add (G.add (G.nsmul k R) R) (G.add (G.nsmul k S) S)
    rw [ih]; exact G.shuffle _ _ _ _

theorem Group.nsmul_mul (G : Group E) (a b : Nat) (R : E) :
    G.nsmul (a * b) R = G.nsmul a (G.nsmul b R) := by
  induction a with
  | zero => rw [Nat.zero_mul]; rfl
  | succ a ih =>
    rw [Nat.succ_mul, G.nsmul_add, ih]; rfl

/-- An additive map sends the neutral point to itself. -/
theorem Group.map_zero (G : Group E) (f : E → E)
    (hf : ∀ R S, f (G.add R S) = G.add (f R) (f S)) : f G.zero = G.zero := by
  have h : G.add (f G.zero) (f G.zero) = G.add (f G.zero) G.zero := by
    rw [← hf, G.zero_add, G.add_zero]
  exact G.cancel h

theorem Group.map_nsmul (G : Group E) (f : E → E)
    (hf : ∀ R S, f (G.add R S) = G.add (f R) (f S)) (k : Nat) (R : E) :
    f (G.nsmul k R) = G.nsmul k (f R) := by
  induction k with
  | zero => exact G.map_zero f hf
  | succ k ih =>
    show f (G.add (G.nsmul k R) R) = G.add (G.nsmul k (f R)) (f R)
    rw [hf, ih]

/-- The power of a value. -/
def npow (mul : V → V → V) (one : V) (x : V) : Nat → V
  | 0 => one
  | k + 1 => mul (npow mul one x k) x

section pairing

variable (G : Group E) (mul : V → V → V) (one : V) (e : E → E → V)
variable (he0 : ∀ R, e R G.zero = one)
variable (heA : ∀ R S T, e R (G.add S T) = mul (e R S) (e R T))

include he0 heA in
/-- The power of a value of the pairing is the value at the multiple. -/
theorem pow_eq (R S : E) (k : Nat) : npow mul one (e R S) k = e R (G.nsmul k S) := by
  induction k with
  | zero => exact (he0 R).symm
  | succ k ih =>
    show mul (npow mul one (e R S) k) (e R S) = e R (G.add (G.nsmul k S) S)
    rw [heA, ih]

include he0 heA in
/-- A point pairs trivially with its own multiples. -/
theorem self_multiple (h11 : mul one one = one) (P : E) (hPP : e P P = one) (j : Nat) :
    e P (G.nsmul j P) = one := by
  induction j with
  | zero => exact he0 P
  | succ j ih =>
    show e P (G.add (G.nsmul j P) P) = one
    rw [heA, ih, hPP]; exact h11

theorem mul_assoc' (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    show a * b * c + a * b = a * (b * c + b)
    rw [Nat.left_distrib, ih]

theorem half (m j c : Nat) (h : j + j = 2 * m * c) : j = m * c := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [Nat.two_mul j, h, mul_assoc']

theorem third (t j c : Nat) (h : j + (j + j) = 3 * t * c) : j = t * c := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
  have h3 : 3 * j = j + (j + j) := by
    rw [Nat.succ_mul 2 j, Nat.two_mul, Nat.add_comm (j + j) j]
  rw [h3, h, mul_assoc']

include he0 heA in
/-- Row 48:F3, the first order, in its first form.  `σ` is the conjugation.  `P` generates the points that `σ` fixes, and
`σ` inverts `Q`, a point of order `2m`.  The pairing is linear in its second argument, `e P P = 1`,
and `e P R = 1` only for a multiple `R` of `P`.  Then `e P Q` has the order `m`. -/
theorem pairing_order (h11 : mul one one = one)
    (σ : E → E) (hσ : ∀ R S, σ (G.add R S) = G.add (σ R) (σ S))
    (P Q : E) (m : Nat)
    (hPP : e P P = one)
    (hP : σ P = P)
    (genP : ∀ R, σ R = R → ∃ j, R = G.nsmul j P)
    (hQ : G.add Q (σ Q) = G.zero)
    (nQ : G.nsmul (2 * m) Q = G.zero)
    (ordQ : ∀ j, G.nsmul j Q = G.zero → ∃ c, j = 2 * m * c)
    (nondeg : ∀ R, e P R = one → ∃ j, R = G.nsmul j P)
    (k : Nat) :
    npow mul one (e P Q) k = one ↔ ∃ c, k = m * c := by
  have fixP : ∀ j, σ (G.nsmul j P) = G.nsmul j P := fun j =>
    (G.map_nsmul σ hσ j P).trans (congrArg (G.nsmul j) hP)
  have inv : ∀ k, G.add (G.nsmul k Q) (G.nsmul k (σ Q)) = G.zero := by
    intro k
    rw [← G.nsmul_dist, hQ]; exact G.nsmul_zero k
  constructor
  · intro h
    rw [pow_eq G mul one e he0 heA] at h
    obtain ⟨j, hj⟩ := nondeg _ h
    have hfix : σ (G.nsmul k Q) = G.nsmul k Q := by
      rw [hj]; exact fixP j
    have h1 : G.nsmul k (σ Q) = G.nsmul k Q := (G.map_nsmul σ hσ k Q).symm.trans hfix
    have h2 := inv k
    rw [h1, ← G.nsmul_add] at h2
    obtain ⟨c, hc⟩ := ordQ _ h2
    exact ⟨c, half m k c hc⟩
  · intro h
    obtain ⟨c, hc⟩ := h
    subst hc
    rw [pow_eq G mul one e he0 heA]
    have h3 : G.add (G.nsmul m Q) (G.nsmul m Q) = G.zero := by
      rw [← G.nsmul_add, ← Nat.two_mul]; exact nQ
    have hm : σ (G.nsmul m Q) = G.nsmul m Q := by
      rw [G.map_nsmul σ hσ]
      exact G.cancel ((inv m).trans h3.symm)
    obtain ⟨j, hj⟩ := genP _ hm
    rw [Nat.mul_comm m c, G.nsmul_mul, hj, ← G.nsmul_mul]
    exact self_multiple G mul one e he0 heA h11 P hPP _

include he0 heA in
/-- Row 48:F3, the second order, in its first form.  `φ` is the map `(x, y) ↦ (ωx, y)`: additive, injective, with
`R + φR + φφR = 0` and `σφ = φφσ`.  `P` is fixed by `σ` and has the order `3t`, and `φ` fixes the
point `tP`.  Then `e P (φP)` has the order `t`. -/
theorem distortion_order (h11 : mul one one = one)
    (σ : E → E) (hσ : ∀ R S, σ (G.add R S) = G.add (σ R) (σ S))
    (φ : E → E) (hφ : ∀ R S, φ (G.add R S) = G.add (φ R) (φ S))
    (hφσ : ∀ R, σ (φ R) = φ (φ (σ R)))
    (φ_inj : ∀ R S, φ R = φ S → R = S)
    (φ_cubic : ∀ R, G.add R (G.add (φ R) (φ (φ R))) = G.zero)
    (P : E) (t : Nat)
    (hPP : e P P = one)
    (hP : σ P = P)
    (ordP : ∀ j, G.nsmul j P = G.zero → ∃ c, j = 3 * t * c)
    (hT : φ (G.nsmul t P) = G.nsmul t P)
    (nondeg : ∀ R, e P R = one → ∃ j, R = G.nsmul j P)
    (k : Nat) :
    npow mul one (e P (φ P)) k = one ↔ ∃ c, k = t * c := by
  have fixP : ∀ j, σ (G.nsmul j P) = G.nsmul j P := fun j =>
    (G.map_nsmul σ hσ j P).trans (congrArg (G.nsmul j) hP)
  constructor
  · intro h
    rw [pow_eq G mul one e he0 heA, ← G.map_nsmul φ hφ] at h
    obtain ⟨j, hj⟩ := nondeg _ h
    have hfix : σ (φ (G.nsmul k P)) = φ (G.nsmul k P) := by
      rw [hj]; exact fixP j
    rw [hφσ, fixP k] at hfix
    have hk : φ (G.nsmul k P) = G.nsmul k P := φ_inj _ _ hfix
    have hc := φ_cubic (G.nsmul k P)
    rw [hk, hk, ← G.nsmul_add, ← G.nsmul_add] at hc
    obtain ⟨c, hc'⟩ := ordP _ hc
    exact ⟨c, third t k c hc'⟩
  · intro h
    obtain ⟨c, hc⟩ := h
    subst hc
    rw [pow_eq G mul one e he0 heA, ← G.map_nsmul φ hφ, Nat.mul_comm t c, G.nsmul_mul,
      G.map_nsmul φ hφ, hT, ← G.nsmul_mul]
    exact self_multiple G mul one e he0 heA h11 P hPP _

end pairing


section symmetric

variable (mul : V → V → V) (one : V)
variable (hA : ∀ a b c : V, mul (mul a b) c = mul a (mul b c))
variable (hr : ∀ a : V, mul a one = a) (hl : ∀ a : V, mul one a = a)

include hA hr in
theorem npow_add (x : V) (a b : Nat) :
    npow mul one x (a + b) = mul (npow mul one x a) (npow mul one x b) := by
  induction b with
  | zero => exact (hr _).symm
  | succ b ih =>
    show mul (npow mul one x (a + b)) x = mul (npow mul one x a) (mul (npow mul one x b) x)
    rw [ih, hA]

include hA hr in
theorem npow_mul (x : V) (a b : Nat) :
    npow mul one x (a * b) = npow mul one (npow mul one x a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    show npow mul one x (a * b + a) = mul (npow mul one (npow mul one x a) b) (npow mul one x a)
    rw [npow_add mul one hA hr, ih]

include hl in
theorem npow_one (k : Nat) : npow mul one one k = one := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show mul (npow mul one one k) one = one
    rw [ih]; exact hl one

include hA hr in
theorem npow_comm (x : V) (a b : Nat) :
    npow mul one (npow mul one x a) b = npow mul one (npow mul one x b) a := by
  rw [← npow_mul mul one hA hr, ← npow_mul mul one hA hr, Nat.mul_comm a b]

variable (G : Group E) (e : E → E → V)
variable (he0 : ∀ R, e R G.zero = one)
variable (heA : ∀ R S T, e R (G.add S T) = mul (e R S) (e R T))
variable (heL0 : ∀ S, e G.zero S = one)
variable (heLA : ∀ R T S, e (G.add R T) S = mul (e R S) (e T S))

include heL0 heLA in
theorem pow_eq_left (R S : E) (k : Nat) : npow mul one (e R S) k = e (G.nsmul k R) S := by
  induction k with
  | zero => exact (heL0 S).symm
  | succ k ih =>
    show mul (npow mul one (e R S) k) (e R S) = e (G.add (G.nsmul k R) R) S
    rw [heLA, ih]

include he0 heA heL0 heLA in
/-- The value of the second pairing on two multiples of `P`. -/
theorem distortion_value (φ : E → E) (hφ : ∀ R S, φ (G.add R S) = G.add (φ R) (φ S))
    (P : E) (a b : Nat) :
    e (G.nsmul a P) (φ (G.nsmul b P)) = npow mul one (npow mul one (e P (φ P)) a) b := by
  rw [G.map_nsmul φ hφ, ← pow_eq G mul one e he0 heA, ← pow_eq_left mul one G e heL0 heLA]

include hA hr he0 heA heL0 heLA in
/-- Row 48:F3, the symmetry.  The pairing `(R, S) ↦ e R (φ S)` is symmetric on the multiples of `P`. -/
theorem distortion_symmetric (φ : E → E) (hφ : ∀ R S, φ (G.add R S) = G.add (φ R) (φ S))
    (P : E) (a b : Nat) :
    e (G.nsmul a P) (φ (G.nsmul b P)) = e (G.nsmul b P) (φ (G.nsmul a P)) := by
  rw [distortion_value mul one G e he0 heA heL0 heLA φ hφ P a b,
    distortion_value mul one G e he0 heA heL0 heLA φ hφ P b a]
  exact npow_comm mul one hA hr _ a b

include hl he0 heA heL0 heLA in
/-- Row 48:F3, the kernel.  If `e P (φP)` has the order `t`, the multiple `aP` pairs trivially
with every multiple of `P` exactly when `t` divides `a`. -/
theorem distortion_kernel
    (φ : E → E) (hφ : ∀ R S, φ (G.add R S) = G.add (φ R) (φ S))
    (P : E) (t : Nat)
    (ord : ∀ a, npow mul one (e P (φ P)) a = one ↔ ∃ c, a = t * c)
    (a : Nat) :
    (∀ b, e (G.nsmul a P) (φ (G.nsmul b P)) = one) ↔ ∃ c, a = t * c := by
  constructor
  · intro h
    have h1 := h 1
    rw [distortion_value mul one G e he0 heA heL0 heLA φ hφ P a 1] at h1
    exact (ord a).mp ((hl _).symm.trans h1)
  · intro h b
    rw [distortion_value mul one G e he0 heA heL0 heLA φ hφ P a b, (ord a).mpr h]
    exact npow_one mul one hl b

/-- The multiples `aP` with `t` dividing `a` are the multiples of `P` that three copies annul. -/
theorem three_torsion (P : E) (t : Nat)
    (nP : G.nsmul (3 * t) P = G.zero)
    (ordP : ∀ j, G.nsmul j P = G.zero → ∃ c, j = 3 * t * c) (a : Nat) :
    G.nsmul 3 (G.nsmul a P) = G.zero ↔ ∃ c, a = t * c := by
  constructor
  · intro h
    rw [← G.nsmul_mul] at h
    obtain ⟨c, hc⟩ := ordP _ h
    refine ⟨c, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) ?_⟩
    rw [hc, mul_assoc']
  · intro h
    obtain ⟨c, hc⟩ := h
    subst hc
    rw [← G.nsmul_mul, ← mul_assoc', Nat.mul_comm (3 * t) c, G.nsmul_mul, nP]
    exact G.nsmul_zero c

end symmetric

section weak

variable (mul : V → V → V) (one : V)
variable (hA : ∀ a b c : V, mul (mul a b) c = mul a (mul b c))
variable (hr : ∀ a : V, mul a one = a) (hl : ∀ a : V, mul one a = a)
variable (G : Group E) (e : E → E → V)
variable (he0 : ∀ R, e R G.zero = one)
variable (heA : ∀ R S T, e R (G.add S T) = mul (e R S) (e R T))
variable (heL0 : ∀ S, e G.zero S = one)
variable (heLA : ∀ R T S, e (G.add R T) S = mul (e R S) (e T S))
variable (halt : ∀ R, e R R = one)

include hr hl heA heLA halt in
/-- An alternating pairing is skew. -/
theorem skew (R S : E) : mul (e R S) (e S R) = one := by
  have h := halt (G.add R S)
  rw [heLA, heA, heA, halt, halt, hl, hr] at h
  exact h

include hA hr hl in
theorem inv_unique {a b c : V} (hab : mul a b = one) (hbc : mul b c = one) : a = c := by
  have h : mul (mul a b) c = mul a (mul b c) := hA a b c
  rw [hab, hbc, hl, hr] at h
  exact h.symm

include hA hr hl he0 heA heL0 heLA halt in
/-- A point `S` that the conjugation inverts and that pairs trivially with `P` pairs trivially with
every double `R + R`. -/
theorem inverted_trivial
    (σ : E → E) (hσ : ∀ R S, σ (G.add R S) = G.add (σ R) (σ S)) (hσσ : ∀ R, σ (σ R) = R)
    (equiv : ∀ R S, mul (e (σ R) (σ S)) (e R S) = one)
    (P : E) (genP : ∀ R, σ R = R → ∃ j, R = G.nsmul j P)
    (S : E) (hS : G.add S (σ S) = G.zero) (hPS : e P S = one) (R : E) :
    e S (G.add R R) = one := by
  have hSP : e S P = one := by
    have h := skew mul one hr hl G e heA heLA halt P S
    rw [hPS, hl] at h; exact h
  have h1 : e S (σ R) = e S R := by
    apply inv_unique mul one hA hr hl (b := e (σ S) (σ R))
    · rw [← heLA, hS]; exact heL0 _
    · exact equiv S R
  have hfix : σ (G.add R (σ R)) = G.add R (σ R) := by
    rw [hσ, hσσ, G.add_comm]
  obtain ⟨j, hj⟩ := genP _ hfix
  have h2 : mul (e S R) (e S R) = e S (G.add R (σ R)) := by rw [heA, h1]
  rw [heA, h2, hj, ← pow_eq G mul one e he0 heA, hSP]
  exact npow_one mul one hl j

include hA hr hl he0 heA heL0 heLA halt in
/-- Row 48:F3, the first order, from the properties of row 48:A8.  The pairing is bilinear, alternating
and nondegenerate, and `e (σR) (σS)` is the inverse of `e R S`.  `σ` is an additive involution, `P`
generates the points that `σ` fixes, and `σ` inverts `Q`, a point of order `2m`.  Then `e P Q` has
the order `m`. -/
theorem pairing_order_weak
    (σ : E → E) (hσ : ∀ R S, σ (G.add R S) = G.add (σ R) (σ S)) (hσσ : ∀ R, σ (σ R) = R)
    (equiv : ∀ R S, mul (e (σ R) (σ S)) (e R S) = one)
    (P Q : E) (m : Nat)
    (genP : ∀ R, σ R = R → ∃ j, R = G.nsmul j P)
    (hQ : G.add Q (σ Q) = G.zero)
    (nQ : G.nsmul (2 * m) Q = G.zero)
    (ordQ : ∀ j, G.nsmul j Q = G.zero → ∃ c, j = 2 * m * c)
    (nondeg : ∀ R, (∀ S, e R S = one) → R = G.zero)
    (k : Nat) :
    npow mul one (e P Q) k = one ↔ ∃ c, k = m * c := by
  have inv : ∀ k, G.add (G.nsmul k Q) (G.nsmul k (σ Q)) = G.zero := by
    intro k
    rw [← G.nsmul_dist, hQ]; exact G.nsmul_zero k
  constructor
  · intro h
    rw [pow_eq G mul one e he0 heA] at h
    have hS : G.add (G.nsmul k Q) (σ (G.nsmul k Q)) = G.zero := by
      rw [G.map_nsmul σ hσ]; exact inv k
    have h2 : G.add (G.nsmul k Q) (G.nsmul k Q) = G.zero := by
      apply nondeg
      intro R
      rw [heLA, ← heA]
      exact inverted_trivial mul one hA hr hl G e he0 heA heL0 heLA halt σ hσ hσσ equiv P genP
        (G.nsmul k Q) hS h R
    rw [← G.nsmul_add] at h2
    obtain ⟨c, hc⟩ := ordQ _ h2
    exact ⟨c, half m k c hc⟩
  · intro h
    obtain ⟨c, hc⟩ := h
    subst hc
    rw [pow_eq G mul one e he0 heA]
    have h3 : G.add (G.nsmul m Q) (G.nsmul m Q) = G.zero := by
      rw [← G.nsmul_add, ← Nat.two_mul]; exact nQ
    have hm : σ (G.nsmul m Q) = G.nsmul m Q := by
      rw [G.map_nsmul σ hσ]
      exact G.cancel ((inv m).trans h3.symm)
    obtain ⟨j, hj⟩ := genP _ hm
    rw [Nat.mul_comm m c, G.nsmul_mul, hj, ← G.nsmul_mul]
    exact self_multiple G mul one e he0 heA (hl one) P (halt P) _

end weak

theorem Group.double_triple (G : Group E) (a b c : E) (h : G.add a (G.add b c) = G.zero) :
    G.add (G.add a (G.add b b)) (G.add a (G.add c c)) = G.zero := by
  rw [G.shuffle a (G.add b b) a (G.add c c), G.shuffle b b c c,
    G.shuffle a a (G.add b c) (G.add b c), h]
  exact G.zero_add _

theorem parity (c : Nat) : ∃ d, c = 2 * d ∨ c = 2 * d + 1 := by
  induction c with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ c ih =>
    obtain ⟨d, h | h⟩ := ih
    · exact ⟨d, Or.inr (congrArg (· + 1) h)⟩
    · exact ⟨d + 1, Or.inl (congrArg (· + 1) h)⟩

section weak2

variable (mul : V → V → V) (one : V)
variable (hA : ∀ a b c : V, mul (mul a b) c = mul a (mul b c))
variable (hr : ∀ a : V, mul a one = a) (hl : ∀ a : V, mul one a = a)
variable (G : Group E) (e : E → E → V)
variable (he0 : ∀ R, e R G.zero = one)
variable (heA : ∀ R S T, e R (G.add S T) = mul (e R S) (e R T))
variable (heL0 : ∀ S, e G.zero S = one)
variable (heLA : ∀ R T S, e (G.add R T) S = mul (e R S) (e T S))
variable (halt : ∀ R, e R R = one)
variable (σ : E → E) (hσ : ∀ R S, σ (G.add R S) = G.add (σ R) (σ S)) (hσσ : ∀ R, σ (σ R) = R)
variable (equiv : ∀ R S, mul (e (σ R) (σ S)) (e R S) = one)
variable (φ : E → E) (hφ : ∀ R S, φ (G.add R S) = G.add (φ R) (φ S))
variable (hφσ : ∀ R, σ (φ R) = φ (φ (σ R)))
variable (φ_inj : ∀ R S, φ R = φ S → R = S)
variable (φ_cubic : ∀ R, G.add R (G.add (φ R) (φ (φ R))) = G.zero)
variable (P : E) (genP : ∀ R, σ R = R → ∃ j, R = G.nsmul j P)
variable (nondeg : ∀ R, (∀ S, e R S = one) → R = G.zero)

include hA hr hl he0 heA heL0 heLA halt hσ hσσ equiv hφ hφσ φ_inj φ_cubic genP nondeg in
/-- A point `A` that `σ` fixes, with `e P A = 1` and `e P (φA) = 1`, has `6A = O`. -/
theorem distortion_step (A : E) (hA1 : σ A = A) (hPA : e P A = one) (hx : e P (φ A) = one) :
    G.add (G.add A A) (G.add (G.add A A) (G.add A A)) = G.zero := by
  have hPS : e P (G.add A (G.add (φ A) (φ A))) = one := by
    rw [heA, heA, hx, hPA, hl, hl]
  have hS : G.add (G.add A (G.add (φ A) (φ A))) (σ (G.add A (G.add (φ A) (φ A)))) = G.zero := by
    rw [hσ, hσ, hφσ, hA1]
    exact G.double_triple A (φ A) (φ (φ A)) (φ_cubic A)
  have hSS : G.add (G.add A (G.add (φ A) (φ A))) (G.add A (G.add (φ A) (φ A))) = G.zero := by
    apply nondeg
    intro R
    rw [heLA, ← heA]
    exact inverted_trivial mul one hA hr hl G e he0 heA heL0 heLA halt σ hσ hσσ equiv P genP
      _ hS hPS R
  rw [G.shuffle A (G.add (φ A) (φ A)) A (G.add (φ A) (φ A)), ← hφ] at hSS
  have h1 : G.add (φ (G.add A A)) (φ (G.add A A)) = G.add (φ (G.add A A)) (φ (φ (G.add A A))) :=
    G.cancel (hSS.trans (φ_cubic (G.add A A)).symm)
  have hB : G.add A A = φ (G.add A A) := φ_inj _ _ (G.cancel h1)
  have hc := φ_cubic (G.add A A)
  rw [← hB, ← hB] at hc
  exact hc

include hA hr hl he0 heA heL0 heLA halt hσ hσσ equiv hφ hφσ φ_cubic genP nondeg in
/-- A point `T` with `2T = O` that `σ` fixes and with `e P (φT) = 1` is the neutral point. -/
theorem half_point (T : E) (hT2 : G.add T T = G.zero) (hσT : σ T = T) (hPT : e P (φ T) = one) :
    T = G.zero := by
  have key : ∀ R, e T (σ R) = one := by
    intro R
    have hUP : e (φ T) P = one := by
      have h := skew mul one hr hl G e heA heLA halt P (φ T)
      rw [hPT, hl] at h; exact h
    have hfix : σ (G.add R (σ R)) = G.add R (σ R) := by
      rw [hσ, hσσ, G.add_comm]
    obtain ⟨j, hj⟩ := genP _ hfix
    have h1 : mul (e (φ T) R) (e (φ T) (σ R)) = one := by
      rw [← heA, hj, ← pow_eq G mul one e he0 heA, hUP]; exact npow_one mul one hl j
    have h2 : mul (e (φ (φ T)) (σ R)) (e (φ T) R) = one := by
      have h := equiv (φ T) R
      rw [hφσ, hσT] at h; exact h
    have h3 : e (φ (φ T)) (σ R) = e (φ T) (σ R) := inv_unique mul one hA hr hl h2 h1
    have h4 : mul (e (φ T) (σ R)) (e (φ T) (σ R)) = one := by
      rw [← heLA, ← hφ, hT2, G.map_zero φ hφ]; exact heL0 _
    have h5 : e (G.add T (G.add (φ T) (φ (φ T)))) (σ R) = one := by
      rw [φ_cubic]; exact heL0 _
    rw [heLA, heLA, h3, h4, hr] at h5
    exact h5
  apply nondeg
  intro S
  have h := key (σ S)
  rw [hσσ] at h; exact h

include hA hr hl he0 heA heL0 heLA halt hσ hσσ equiv hφ hφσ φ_inj φ_cubic genP nondeg in
/-- Row 48:F3, the second order, from the properties of rows 48:A8 and 48:A9.  `φ` is the map `(x, y) ↦ (ωx, y)`.
`P` generates the points that `σ` fixes and has the order `6u`, and `φ` fixes the point `2u P`.
Then `e P (φP)` has the order `2u`. -/
theorem distortion_order_weak (u : Nat)
    (hP : σ P = P)
    (nP : G.nsmul (2 * (3 * u)) P = G.zero)
    (ordP : ∀ j, G.nsmul j P = G.zero → ∃ c, j = 3 * (2 * u) * c)
    (hhalf : G.nsmul (3 * u) P ≠ G.zero)
    (hT : φ (G.nsmul (2 * u) P) = G.nsmul (2 * u) P)
    (k : Nat) :
    npow mul one (e P (φ P)) k = one ↔ ∃ c, k = 2 * u * c := by
  have fixP : ∀ j, σ (G.nsmul j P) = G.nsmul j P := fun j =>
    (G.map_nsmul σ hσ j P).trans (congrArg (G.nsmul j) hP)
  have selfP : ∀ j, e P (G.nsmul j P) = one :=
    self_multiple G mul one e he0 heA (hl one) P (halt P)
  have mult : ∀ c, npow mul one (e P (φ P)) (2 * u * c) = one := by
    intro c
    rw [pow_eq G mul one e he0 heA, ← G.map_nsmul φ hφ, Nat.mul_comm (2 * u) c, G.nsmul_mul,
      G.map_nsmul φ hφ, hT, ← G.nsmul_mul]
    exact selfP _
  constructor
  · intro h
    have hx := h
    rw [pow_eq G mul one e he0 heA, ← G.map_nsmul φ hφ] at hx
    have h6 := distortion_step mul one hA hr hl G e he0 heA heL0 heLA halt σ hσ hσσ equiv φ hφ hφσ
      φ_inj φ_cubic P genP nondeg (G.nsmul k P) (fixP k) (selfP k) hx
    rw [← G.nsmul_add, ← G.nsmul_add, ← G.nsmul_add] at h6
    obtain ⟨c, hc⟩ := ordP _ h6
    have hk : k = u * c := half u k c (third (2 * u) (k + k) c hc)
    obtain ⟨d, hd | hd⟩ := parity c
    · refine ⟨d, ?_⟩
      rw [hk, hd, ← mul_assoc', Nat.mul_comm u 2]
    · exfalso
      rw [hk, hd, npow_mul mul one hA hr] at h
      have hy2 : mul (npow mul one (e P (φ P)) u) (npow mul one (e P (φ P)) u) = one := by
        have h2 : npow mul one (e P (φ P)) (u * 2) = one := by
          rw [Nat.mul_comm u 2, ← Nat.mul_one (2 * u)]; exact mult 1
        rw [npow_mul mul one hA hr] at h2
        have h2' : mul (mul one (npow mul one (e P (φ P)) u)) (npow mul one (e P (φ P)) u) = one := h2
        rw [hl] at h2'; exact h2'
      have e1 : npow mul one (npow mul one (e P (φ P)) u) (2 * d) = one := by
        rw [npow_mul mul one hA hr]
        have e2 : npow mul one (npow mul one (e P (φ P)) u) 2 = one := by
          show mul (mul one (npow mul one (e P (φ P)) u)) (npow mul one (e P (φ P)) u) = one
          rw [hl]; exact hy2
        rw [e2]; exact npow_one mul one hl d
      have hy : npow mul one (e P (φ P)) u = one := by
        have h' : mul (npow mul one (npow mul one (e P (φ P)) u) (2 * d))
            (npow mul one (e P (φ P)) u) = one := h
        rw [e1, hl] at h'; exact h'
      have h3 : npow mul one (e P (φ P)) (u * 3) = one := by
        rw [npow_mul mul one hA hr, hy]; exact npow_one mul one hl 3
      rw [Nat.mul_comm u 3, pow_eq G mul one e he0 heA, ← G.map_nsmul φ hφ] at h3
      have hT2 : G.add (G.nsmul (3 * u) P) (G.nsmul (3 * u) P) = G.zero := by
        rw [← G.nsmul_add, ← Nat.two_mul]; exact nP
      exact hhalf (half_point mul one hA hr hl G e he0 heA heL0 heLA halt σ hσ hσσ equiv φ hφ hφσ
        φ_cubic P genP nondeg _ hT2 (fixP (3 * u)) h3)
  · intro h
    obtain ⟨c, hc⟩ := h
    subst hc
    exact mult c

end weak2

section conjugation

variable (mul : V → V → V) (one : V) (G : Group E) (e : E → E → V)
variable (heL0 : ∀ S, e G.zero S = one)
variable (heLA : ∀ R T S, e (G.add R T) S = mul (e R S) (e T S))

include heL0 heLA in
/-- The hypothesis `equiv` from row F1.  If `n` copies annul every point, if the pairing commutes
with the conjugation, and if `z̄ z = z^n` in the value ring (row F1, `n = p + 1`), then
`e (σR) (σS)` is the inverse of `e R S`. -/
theorem equiv_of_conj (σ : E → E) (n : Nat) (conj : V → V)
    (hF1 : ∀ z, mul (conj z) z = npow mul one z n)
    (hexp : ∀ R, G.nsmul n R = G.zero)
    (hconj : ∀ R S, e (σ R) (σ S) = conj (e R S)) (R S : E) :
    mul (e (σ R) (σ S)) (e R S) = one := by
  rw [hconj, hF1, pow_eq_left mul one G e heL0 heLA, hexp]
  exact heL0 S

end conjugation

end FRC.PairingOrders

