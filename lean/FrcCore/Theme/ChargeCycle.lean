import FrcCore.Theme.Unipotent
import FrcCore.Theme.Euler

/-!
# FrcCore.Theme.ChargeCycle — the Frobenius on the quadratic extension and the charge cycle (the countlaw theme)

On an odd prime shell `p` with a nonsquare `ν` the power `p` of the extension `𝔽_p[w]/(w² − ν)` is the conjugation:
`z^p = z̄` (`frobenius`). The proof is generator-free. The extension is a ring of operators with equality as its
congruence, so the binomial theorem of `Theme/Unipotent.lean` applies; `p` divides the middle binomial coefficients
because the shell has no zero divisors (`Field.mul_eq_zero`); `a^p = a` is Fermat's theorem; and `w^p = ν^h w = −w`
with `p = 2h + 1` is Euler's criterion (`Shell.Prime.euler_criterion`). The consequences are the two statements of 48-monster
on the charge cycle: `z^(p+1) = z z̄ = N(z)`, so the roots of unity of order `p + 1` are the elements of norm one
(48:F1), and an element of norm one fixed by the conjugation is `1` or `−1` (48:F2). No axioms.
-/

namespace FRC.ChargeCycle

open FRC.Shell FRC.Extension FRC.Dirac.Operator

variable {p : Nat} [Pos p] {ν : Shell p}

/-! ## The extension as a ring of operators -/

theorem ext_add_assoc (x y z : Ext p ν) : x + y + z = x + (y + z) :=
  Ext.ext (Shell.add_assoc _ _ _) (Shell.add_assoc _ _ _)

theorem ext_zero_add (x : Ext p ν) : 0 + x = x := Ext.ext (Shell.zero_add _) (Shell.zero_add _)

theorem ext_add_neg (x : Ext p ν) : x + -x = 0 := Ext.ext (Shell.add_neg _) (Shell.add_neg _)

theorem ext_add_mul (x y z : Ext p ν) : (x + y) * z = x * z + y * z := by
  rw [Ext.mul_comm, ext_mul_add, Ext.mul_comm z x, Ext.mul_comm z y]

/-- The extension is a ring of operators, the congruence being equality. -/
instance instOpRingExt : OpRing (Ext p ν) where
  eq := Eq
  refl := fun _ => rfl
  symm := Eq.symm
  trans := Eq.trans
  add_congr := fun h h' => h ▸ h' ▸ rfl
  mul_congr := fun h h' => h ▸ h' ▸ rfl
  neg_congr := fun h => h ▸ rfl
  add_comm := ext_add_comm
  add_assoc := ext_add_assoc
  zero_add := ext_zero_add
  add_neg := ext_add_neg
  mul_assoc := Ext.mul_assoc
  one_mul := Ext.one_mul
  mul_one := Ext.mul_one
  left_distrib := ext_mul_add
  right_distrib := ext_add_mul

theorem eq_of_equiv {a b : Ext p ν} (h : a ≈ b) : a = b := h

theorem opow_eq (z : Ext p ν) : ∀ n : Nat, opow z n = z ^ n
  | 0 => rfl
  | n + 1 => by show opow z n * z = z ^ n * z; rw [opow_eq z n]

theorem nsmul_one : ∀ n : Nat, nsmul n (1 : Ext p ν) = Ext.ofShell (ofNat n)
  | 0 => rfl
  | n + 1 => by
    show nsmul n (1 : Ext p ν) + 1 = Ext.ofShell (ofNat (n + 1))
    rw [nsmul_one n]
    exact Ext.ext (Shell.Prime.ofNat_add_ofNat n 1) (Shell.add_zero 0)

/-- The extension has characteristic `p`. -/
theorem char_p : nsmul p (1 : Ext p ν) ≈ 0 := by
  show nsmul p (1 : Ext p ν) = 0
  rw [nsmul_one, Shell.Prime.ofNat_self]; rfl

/-! ## The Frobenius, generator-free -/

/-- `p ∣ C(p, k)` for `0 < k < p` on a prime shell. -/
theorem choose_mod_prime (hp : FRC.Nat.isPrime p) {k : Nat} (h0 : 0 < k) (hk : k < p) : choose p k % p = 0 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (FRC.Nat.sub_add_cancel h0).symm⟩
  obtain ⟨p', hp'⟩ : ∃ p', p = p' + 1 :=
    ⟨p - 1, (FRC.Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) hk)).symm⟩
  have hid : (k' + 1) * choose p (k' + 1) = p * choose p' k' := by rw [hp']; exact succ_mul_choose_succ p' k'
  have hsh : (ofNat (k' + 1) : Shell p) * ofNat (choose p (k' + 1)) = 0 := by
    rw [Shell.Prime.ofNat_mul, hid, ← Shell.Prime.ofNat_mul, Shell.Prime.ofNat_self, Shell.zero_mul]
  rcases Shell.Prime.mul_eq_zero hp hsh with h | h
  · exact absurd h (Shell.Prime.ofNat_ne_zero h0 hk)
  · have := val_injective h
    rw [val_ofNat, val_zero] at this
    exact this

/-- The Frobenius is additive on commuting elements of a ring of operators of characteristic `p`, for a prime `p`
with no generator named: `(x + y)^p ≈ x^p + y^p`. -/
theorem frobenius_add_ring {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [OpRing R] {p : Nat} [Pos p]
    (hp : FRC.Nat.isPrime p) (hch : nsmul p (1 : R) ≈ 0) {x y : R} (h : Comm x y) :
    opow (x + y) p ≈ opow x p + opow y p := by
  obtain ⟨p', hp'⟩ : ∃ p', p = p' + 1 := ⟨p - 1, (FRC.Nat.sub_add_cancel (Pos.pos : 0 < p)).symm⟩
  have hmid : ∀ k, k < p' → nsmul (choose p (k + 1)) (opow x (k + 1) * opow y (p - (k + 1))) ≈ 0 := fun k hk => by
    obtain ⟨q, hq⟩ := FRC.Nat.mod_spec p Pos.pos (choose p (k + 1))
    rw [choose_mod_prime hp (Nat.zero_lt_succ k) (hp' ▸ Nat.succ_lt_succ hk)] at hq
    have hq' : choose p (k + 1) = p * q := hq
    calc nsmul (choose p (k + 1)) (opow x (k + 1) * opow y (p - (k + 1)))
        ≈ nsmul (p * q) (opow x (k + 1) * opow y (p - (k + 1))) := eq_of_eq (by rw [← hq'])
      _ ≈ nsmul p (nsmul q (opow x (k + 1) * opow y (p - (k + 1)))) := mul_nsmul _ _ _
      _ ≈ nsmul p 1 * nsmul q (opow x (k + 1) * opow y (p - (k + 1))) := nsmul_eq_mul_one _ _
      _ ≈ 0 * nsmul q (opow x (k + 1) * opow y (p - (k + 1))) := mul_congr_left _ hch
      _ ≈ 0 := zero_mul _
  calc opow (x + y) p ≈ binom x y p := binomial h p
    _ ≈ nsmul (choose p 0) (opow x 0 * opow y (p - 0)) +
          osum (fun k => nsmul (choose p (k + 1)) (opow x (k + 1) * opow y (p - (k + 1)))) p := osum_succ_left _ _
    _ ≈ opow y p + (osum (fun k => nsmul (choose p (k + 1)) (opow x (k + 1) * opow y (p - (k + 1)))) p' +
          nsmul (choose p (p' + 1)) (opow x (p' + 1) * opow y (p - (p' + 1)))) := by
        refine OpRing.add_congr ?_ (eq_of_eq (by rw [hp']; rfl))
        rw [choose_zero_right, Nat.sub_zero]
        show nsmul 1 (1 * opow y p) ≈ opow y p
        exact eq_trans (OpRing.zero_add _) (OpRing.one_mul _)
    _ ≈ opow y p + (0 + opow x p) := by
        refine add_congr_right _ (OpRing.add_congr (osum_eq_zero p' hmid) ?_)
        rw [← hp', choose_self, Nat.sub_self]
        show nsmul 1 (opow x p * 1) ≈ opow x p
        exact eq_trans (OpRing.zero_add _) (OpRing.mul_one _)
    _ ≈ opow x p + opow y p := eq_trans (add_congr_right _ (OpRing.zero_add _)) (OpRing.add_comm _ _)

/-- The Frobenius is additive on the extension of a prime shell: `(x + y)^p = x^p + y^p`. -/
theorem frobenius_add (hp : FRC.Nat.isPrime p) (x y : Ext p ν) : (x + y) ^ p = x ^ p + y ^ p := by
  have key := eq_of_equiv (frobenius_add_ring hp (char_p (ν := ν)) (Ext.mul_comm x y : Comm x y))
  rw [opow_eq, opow_eq, opow_eq] at key
  exact key

/-- Fermat's theorem with the zero residue: `a^p = a` on a prime shell. -/
theorem pow_p (hp : FRC.Nat.isPrime p) (a : Shell p) : a ^ p = a := by
  obtain ⟨p', hp'⟩ : ∃ p', p = p' + 1 := ⟨p - 1, (FRC.Nat.sub_add_cancel (Pos.pos : 0 < p)).symm⟩
  have hpow : a ^ p = a ^ (p - 1) * a := by
    have : a ^ p = a ^ (p' + 1) := by rw [← hp']
    rw [this]
    have : p - 1 = p' := by rw [hp']; rfl
    rw [this]; rfl
  by_cases ha : a = 0
  · rw [hpow, ha, Shell.mul_zero]
  · rw [hpow, Shell.Prime.fermat hp ha, Shell.one_mul]

theorem decomp (z : Ext p ν) : z = Ext.ofShell z.re + Ext.ofShell z.im * Ext.w := by
  rw [Ext.ofShell_mul_eq]
  exact Ext.ext (by show z.re = z.re + z.im * 0; rw [Shell.mul_zero, Shell.add_zero])
    (by show z.im = 0 + z.im * 1; rw [Shell.mul_one, Shell.zero_add])

/-- `w^p = −w` on the prime shell `p = 2h + 1` with `ν` a nonsquare. -/
theorem w_pow_p (hp : FRC.Nat.isPrime p) {h : Nat} (hh : p = h + h + 1) (hν : ¬ ∃ y : Shell p, y * y = ν) :
    (Ext.w : Ext p ν) ^ p = Ext.ofShell (-1) * Ext.w := by
  have e : (Ext.w : Ext p ν) ^ p = Ext.w ^ (h + h) * Ext.w := congrArg (fun n => (Ext.w : Ext p ν) ^ n) hh
  rw [e, Ext.pow_add, ← ext_mul_pow, Ext.w_sq, ext_ofShell_pow, Shell.Prime.nonsquare_pow_half hp hh hν]

/-- 48:F1, the Frobenius: on the prime shell `p = 2h + 1` with `ν` a nonsquare, the power `p` of the extension is the
conjugation, `z^p = z̄`. -/
theorem frobenius (hp : FRC.Nat.isPrime p) {h : Nat} (hh : p = h + h + 1) (hν : ¬ ∃ y : Shell p, y * y = ν)
    (z : Ext p ν) : z ^ p = Ext.conj z := by
  have e : z ^ p = (Ext.ofShell z.re + Ext.ofShell z.im * Ext.w) ^ p := by rw [← decomp z]
  rw [e, frobenius_add hp, ext_mul_pow, ext_ofShell_pow, ext_ofShell_pow, pow_p hp, pow_p hp, w_pow_p hp hh hν,
    Ext.ofShell_mul_eq, Ext.ofShell_mul_eq]
  exact Ext.ext
    (by show z.re + z.im * (-1 * 0) = z.re; rw [Shell.mul_zero, Shell.mul_zero, Shell.add_zero])
    (by show 0 + z.im * (-1 * 1) = -z.im; rw [Shell.mul_one, Shell.zero_add, ← Shell.mul_neg, Shell.mul_one])

/-- 48:F1: `z^(p+1) = z z̄ = N(z)`, an element of the shell. -/
theorem pow_succ_p (hp : FRC.Nat.isPrime p) {h : Nat} (hh : p = h + h + 1) (hν : ¬ ∃ y : Shell p, y * y = ν)
    (z : Ext p ν) : z ^ (p + 1) = Ext.ofShell (Ext.norm z) := by
  show z ^ p * z = Ext.ofShell (Ext.norm z)
  rw [frobenius hp hh hν, Ext.mul_comm, Ext.mul_conj]

/-- 48:F1: the roots of unity of order `p + 1` in the extension are the elements of norm one. -/
theorem root_of_unity_iff (hp : FRC.Nat.isPrime p) {h : Nat} (hh : p = h + h + 1) (hν : ¬ ∃ y : Shell p, y * y = ν)
    (z : Ext p ν) : z ^ (p + 1) = 1 ↔ Ext.norm z = 1 := by
  rw [pow_succ_p hp hh hν]
  exact ⟨fun e => Ext.re_congr e, fun e => by rw [e]; rfl⟩

/-- 48:F1 on the Subject's shell `p = 4κ + 1` with `ν` a nonsquare: `z^(p+1) = z z̄ = N(z)`, and `z^(p+1) = 1` exactly
when `N(z) = 1`. -/
theorem charge_cycle {κ : Nat} (hp : FRC.Nat.isPrime p) (hκ : p = 4 * κ + 1) (hν : ¬ ∃ y : Shell p, y * y = ν)
    (z : Ext p ν) : z ^ (p + 1) = Ext.ofShell (Ext.norm z) ∧ (z ^ (p + 1) = 1 ↔ Ext.norm z = 1) := by
  have hh : p = 2 * κ + 2 * κ + 1 := by
    rw [hκ, ← Nat.two_mul, ← FRC.Nat.mul_assoc]
  exact ⟨pow_succ_p hp hh hν z, root_of_unity_iff hp hh hν z⟩

/-! ## The fixed points of the conjugation on the charge cycle -/

/-- 48:F2: on an odd prime shell an element of norm one fixed by the conjugation is `1` or `−1`. -/
theorem fixed_on_cycle (hp : FRC.Nat.isPrime p) (h2 : 2 < p) (z : Ext p ν) (hn : Ext.norm z = 1)
    (hc : Ext.conj z = z) : z = 1 ∨ z = -1 := by
  have him : z.im = 0 := by
    have e : -z.im = z.im := Ext.im_congr hc
    have e2 : (1 + 1) * z.im = 0 := by
      rw [Shell.right_distrib, Shell.one_mul]
      have : z.im + z.im = z.im + -z.im := by rw [e]
      rw [this, Shell.add_neg]
    rcases Shell.Prime.mul_eq_zero hp e2 with h | h
    · exact absurd h (by
        have := Shell.Prime.ofNat_ne_zero (p := p) (k := 2) (Nat.zero_lt_succ 1) h2
        rw [← Shell.Prime.ofNat_add_ofNat 1 1] at this
        exact this)
    · exact h
  have hre : z.re * z.re = 1 := by
    have : Ext.norm z = z.re * z.re := by
      show z.re * z.re + -(ν * (z.im * z.im)) = z.re * z.re
      rw [him, Shell.zero_mul, Shell.mul_zero, Shell.neg_zero, Shell.add_zero]
    rw [← this]; exact hn
  rcases Shell.Prime.sq_eq_one hp hre with h | h
  · exact .inl (Ext.ext h him)
  · exact .inr (Ext.ext h (by rw [him]; exact Shell.neg_zero.symm))

/-- 48:F2 on the Subject's shell `p = 4κ + 1`: an element of norm one that the conjugation fixes is `1` or `−1`. -/
theorem fixed_on_charge_cycle {κ : Nat} (hp : FRC.Nat.isPrime p) (hκ : p = 4 * κ + 1) (z : Ext p ν)
    (hn : Ext.norm z = 1) (hc : Ext.conj z = z) : z = 1 ∨ z = -1 :=
  fixed_on_cycle hp (Shell.Prime.chart_gt_two hp hκ) z hn hc

/-- 48:F2, the corollary on maps: a map into the elements of norm one that commutes with the conjugation takes the
value `1` or `−1` at every point that its own involution fixes. The base points of a curve over the shell are such
points. -/
theorem equivariant_value {κ : Nat} (hp : FRC.Nat.isPrime p) (hκ : p = 4 * κ + 1) {X : Type} (σ : X → X)
    (f : X → Ext p ν) (hf : ∀ x, f (σ x) = Ext.conj (f x)) (hn : ∀ x, Ext.norm (f x) = 1) {x : X} (hx : σ x = x) :
    f x = 1 ∨ f x = -1 :=
  fixed_on_charge_cycle hp hκ (f x) (hn x) (by rw [← hf x, hx])

end FRC.ChargeCycle
