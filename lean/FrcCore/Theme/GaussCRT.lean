import FrcCore.Theme.Gauss
import FrcCore.Theme.Euler

/-!
# The Chinese remainder factorisation of Gauss sums

For `m = n₁ n₂` with a Bezout certificate (`n₂ t ≡ 1 (mod n₁)`, `n₁ s ≡ 1 (mod n₂)`, `n₂ t + n₁ s ≡ 1 (mod m)`), the
map `(a, b) ↦ n₂ a + n₁ b` is a bijection `ℤ/n₁ × ℤ/n₂ → ℤ/m` (`crt_back1`, `crt_back2`, `crt_back`), a sum over
`ℤ/m` is the double sum (`ssum_pair`), and for `ζ` with `ζ^m = 1`
`S_ζ(c; m) = S_{ζ^{n₂}}(c n₂; n₁) · S_{ζ^{n₁}}(c n₁; n₂)` (`gauss_crt`). The certificates come from the inverse
modulo `N` of a count that shares no divisor from `2` on with `N` (`coprime_unit`, by Euclid's algorithm), and the
factorisations of the moduli from the prime factor of every count from `2` on (`prime_factor`). A part of the proof of the frame law of the sign (row 42:C16). No axioms.
-/

set_option linter.unusedSectionVars false

namespace FRC
namespace Cyclo
namespace GaussCRT

variable {R : Type} [CRing R]

theorem crt_id {q : Nat} [Pos q] (c n1 n2 a b : Shell q) :
    (c * (((n2 * a) + (n1 * b)) * ((n2 * a) + (n1 * b)))) = (((n2 * ((c * n2) * (a * a))) + (n1 * ((c * n1) * (b * b)))) + (((((1 + 1) * c) * a) * b) * (n1 * n2))) :=
  Shell.Frame.RE.sound (Shell.Frame.look [c, n1, n2, a, b])
    (.mul (.var 0) (.mul (.add (.mul (.var 2) (.var 3)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2) (.var 3)) (.mul (.var 1) (.var 4)))))
    (.add (.add (.mul (.var 2) (.mul (.mul (.var 0) (.var 2)) (.mul (.var 3) (.var 3)))) (.mul (.var 1) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 4) (.var 4))))) (.mul (.mul (.mul (.mul (.add .one .one) (.var 0)) (.var 3)) (.var 4)) (.mul (.var 1) (.var 2)))) (by decide +kernel)

/-- Sums over two shells commute. -/
theorem ssum_swap2 {n1 n2 : Nat} [Pos n1] [Pos n2] (F : Shell n1 → Shell n2 → R) :
    ssum (fun a => ssum (fun b => F a b)) = ssum (fun b => ssum (fun a => F a b)) :=
  rsum_swap (fun i j => F (Shell.ofNat i) (Shell.ofNat j)) n1 n2

theorem ssum_mul_ssum2 {n1 n2 : Nat} [Pos n1] [Pos n2] (f : Shell n1 → R) (h : Shell n2 → R) :
    ssum f * ssum h = ssum (fun a => ssum (fun b => f a * h b)) := by
  rw [← ssum_mul_right]
  exact ssum_congr (fun a => (ssum_mul_left (f a) h).symm)

/-- A bijection `Shell n₁ × Shell n₂ → Shell m`, given by its two inverse coordinates, turns the sum over `Shell m`
into the double sum. -/
theorem ssum_pair {n1 n2 m : Nat} [Pos n1] [Pos n2] [Pos m] (Φ : Shell n1 → Shell n2 → Shell m)
    (P1 : Shell m → Shell n1) (P2 : Shell m → Shell n2) (h1 : ∀ a b, P1 (Φ a b) = a) (h2 : ∀ a b, P2 (Φ a b) = b)
    (h3 : ∀ w, Φ (P1 w) (P2 w) = w) (f : Shell m → R) :
    ssum (fun a => ssum (fun b => f (Φ a b))) = ssum f := by
  have count : ∀ (w : Shell m) (a : Shell n1) (b : Shell n2), (ind w (Φ a b) : R) = ind a (P1 w) * ind b (P2 w) := by
    intro w a b
    unfold ind
    exact match decEq w (Φ a b) with
      | isTrue e => by rw [ite_eq_left e, ite_eq_left (by rw [e, h1]), ite_eq_left (by rw [e, h2]), CR.mul_one]
      | isFalse e => match decEq a (P1 w) with
        | isTrue ea => match decEq b (P2 w) with
          | isTrue eb => absurd (by rw [ea, eb, h3]) e
          | isFalse eb => by rw [ite_eq_right e, ite_eq_right eb, CR.mul_zero]
        | isFalse ea => by rw [ite_eq_right e, ite_eq_right ea, CR.zero_mul]
  have e1 : ssum (fun a => ssum (fun b => f (Φ a b)))
      = ssum (fun a => ssum (fun b => ssum (fun w => ind w (Φ a b) * f w))) :=
    ssum_congr (fun a => ssum_congr (fun b => (ssum_single (Φ a b) f).symm))
  rw [e1, ssum_congr (fun a => ssum_swap2 (fun b w => (ind w (Φ a b) : R) * f w)), ssum_swap2]
  refine ssum_congr (fun w => ?_)
  show ssum (fun a => ssum (fun b => (ind w (Φ a b) : R) * f w)) = f w
  rw [ssum_congr (fun a => ssum_mul_right (fun b => (ind w (Φ a b) : R)) (f w)), ssum_mul_right]
  rw [ssum_congr (fun a => ssum_congr (fun b => count w a b)),
    ssum_congr (fun a => ssum_mul_left (ind a (P1 w) : R) (fun b => ind b (P2 w))),
    ssum_congr (fun a => by rw [ssum_ind]), ssum_congr (fun a => CR.mul_one (ind a (P1 w) : R)), ssum_ind, CR.one_mul]

section crt
variable {n1 n2 m : Nat} [Pos n1] [Pos n2] [Pos m] (hm : m = n1 * n2)
include hm

theorem modmod1 (X : Nat) : X % m % n1 = X % n1 :=
  match FRC.Nat.mod_spec m Pos.pos X with
  | ⟨q, hq⟩ => by
    have e : X = n1 * (n2 * q) + X % m := by rw [← FRC.Nat.mul_assoc, ← hm]; exact hq
    calc X % m % n1 = (n1 * (n2 * q) + X % m) % n1 := (FRC.Nat.add_mul_mod_self_left (X % m) (n2 * q) n1 Pos.pos).symm
      _ = X % n1 := by rw [← e]

theorem modmod2 (X : Nat) : X % m % n2 = X % n2 :=
  match FRC.Nat.mod_spec m Pos.pos X with
  | ⟨q, hq⟩ => by
    have e : X = n2 * (n1 * q) + X % m := by rw [← FRC.Nat.mul_assoc, Nat.mul_comm n2 n1, ← hm]; exact hq
    calc X % m % n2 = (n2 * (n1 * q) + X % m) % n2 := (FRC.Nat.add_mul_mod_self_left (X % m) (n1 * q) n2 Pos.pos).symm
      _ = X % n2 := by rw [← e]

/-- `n₂ (X mod n₁) ≡ n₂ X (mod n₁ n₂)`. -/
theorem lift2 (X : Nat) : (Shell.ofNat (n2 * (X % n1)) : Shell m) = Shell.ofNat (n2 * X) :=
  match FRC.Nat.mod_spec n1 Pos.pos X with
  | ⟨q, hq⟩ => by
    apply Shell.ext
    show (n2 * (X % n1)) % m = (n2 * X) % m
    have e : n2 * X = m * q + n2 * (X % n1) := by
      conv => lhs; rw [hq]
      rw [Nat.left_distrib, ← FRC.Nat.mul_assoc, Nat.mul_comm n2 n1, ← hm]
    rw [e, FRC.Nat.add_mul_mod_self_left _ _ _ Pos.pos]

theorem lift1 (X : Nat) : (Shell.ofNat (n1 * (X % n2)) : Shell m) = Shell.ofNat (n1 * X) :=
  match FRC.Nat.mod_spec n2 Pos.pos X with
  | ⟨q, hq⟩ => by
    apply Shell.ext
    show (n1 * (X % n2)) % m = (n1 * X) % m
    have e : n1 * X = m * q + n1 * (X % n2) := by
      conv => lhs; rw [hq]
      rw [Nat.left_distrib, ← FRC.Nat.mul_assoc, ← hm]
    rw [e, FRC.Nat.add_mul_mod_self_left _ _ _ Pos.pos]

theorem lift2' {X X' : Nat} (e : X % n1 = X' % n1) : (Shell.ofNat (n2 * X) : Shell m) = Shell.ofNat (n2 * X') := by
  rw [← lift2 hm X, e, lift2 hm X']

theorem lift1' {X X' : Nat} (e : X % n2 = X' % n2) : (Shell.ofNat (n1 * X) : Shell m) = Shell.ofNat (n1 * X') := by
  rw [← lift1 hm X, e, lift1 hm X']

/-- The Chinese remainder map `(a, b) ↦ n₂ a + n₁ b`. -/
def crt (n1 n2 : Nat) (a : Shell n1) (b : Shell n2) : Shell m := Shell.ofNat (n2 * a.val + n1 * b.val)

def back {k : Nat} [Pos k] (t : Nat) (w : Shell m) : Shell k := Shell.ofNat (w.val * t)

theorem ofNat_mod_mul1 (Y t : Nat) : (Shell.ofNat (Y % m * t) : Shell n1) = Shell.ofNat (Y * t) := by
  apply Shell.ext
  show (Y % m * t) % n1 = (Y * t) % n1
  rw [FRC.Nat.mul_mod_left' (Y % m) t n1 Pos.pos, modmod1 hm, ← FRC.Nat.mul_mod_left' Y t n1 Pos.pos]

theorem ofNat_mod_mul2 (Y t : Nat) : (Shell.ofNat (Y % m * t) : Shell n2) = Shell.ofNat (Y * t) := by
  apply Shell.ext
  show (Y % m * t) % n2 = (Y * t) % n2
  rw [FRC.Nat.mul_mod_left' (Y % m) t n2 Pos.pos, modmod2 hm, ← FRC.Nat.mul_mod_left' Y t n2 Pos.pos]

theorem crt_back1 {t : Nat} (ht : (Shell.ofNat (n2 * t) : Shell n1) = 1) (a : Shell n1) (b : Shell n2) :
    (back t (crt n1 n2 a b : Shell m) : Shell n1) = a := by
  unfold back crt
  show (Shell.ofNat ((n2 * a.val + n1 * b.val) % m * t) : Shell n1) = a
  rw [ofNat_mod_mul1 hm, ← Shell.Prime.ofNat_mul, ← Shell.Prime.ofNat_add_ofNat, ← Shell.Prime.ofNat_mul,
    ← Shell.Prime.ofNat_mul, Shell.Prime.ofNat_self, Shell.zero_mul, Shell.add_zero, Shell.ofNat_val, Shell.mul_assoc,
    Shell.mul_comm a, ← Shell.mul_assoc, Shell.Prime.ofNat_mul, ht, Shell.one_mul]

theorem crt_back2 {s : Nat} (hs : (Shell.ofNat (n1 * s) : Shell n2) = 1) (a : Shell n1) (b : Shell n2) :
    (back s (crt n1 n2 a b : Shell m) : Shell n2) = b := by
  unfold back crt
  show (Shell.ofNat ((n2 * a.val + n1 * b.val) % m * s) : Shell n2) = b
  rw [ofNat_mod_mul2 hm, ← Shell.Prime.ofNat_mul, ← Shell.Prime.ofNat_add_ofNat, ← Shell.Prime.ofNat_mul,
    ← Shell.Prime.ofNat_mul, Shell.Prime.ofNat_self, Shell.zero_mul, Shell.zero_add, Shell.ofNat_val, Shell.mul_assoc,
    Shell.mul_comm b, ← Shell.mul_assoc, Shell.Prime.ofNat_mul, hs, Shell.one_mul]

theorem crt_back {t s : Nat} (hb : (Shell.ofNat (n2 * t + n1 * s) : Shell m) = 1) (w : Shell m) :
    crt n1 n2 (back t w : Shell n1) (back s w : Shell n2) = w := by
  unfold crt back
  show (Shell.ofNat (n2 * ((w.val * t) % n1) + n1 * ((w.val * s) % n2)) : Shell m) = w
  have e : n2 * (w.val * t) + n1 * (w.val * s) = w.val * (n2 * t + n1 * s) := by
    rw [FRC.Nat.mul_left_comm n2, FRC.Nat.mul_left_comm n1, ← Nat.left_distrib]
  rw [← Shell.Prime.ofNat_add_ofNat, lift2 hm, lift1 hm, Shell.Prime.ofNat_add_ofNat, e, ← Shell.Prime.ofNat_mul, hb,
    Shell.mul_one, Shell.ofNat_val]

/-- The factorisation: `S_ζ(c; n₁ n₂) = S_{ζ^{n₂}}(c n₂; n₁) · S_{ζ^{n₁}}(c n₁; n₂)`. -/
theorem gauss_crt {t s : Nat} (ht : (Shell.ofNat (n2 * t) : Shell n1) = 1) (hs : (Shell.ofNat (n1 * s) : Shell n2) = 1)
    (hb : (Shell.ofNat (n2 * t + n1 * s) : Shell m) = 1) {z : R} (hz : rpow z m = 1) (c : Shell m) :
    gsum z c = gsum (rpow z n2) (Shell.ofNat (c.val * n2) : Shell n1)
      * gsum (rpow z n1) (Shell.ofNat (c.val * n1) : Shell n2) := by
  unfold gsum
  rw [ssum_mul_ssum2, ← ssum_pair (crt n1 n2) (back t) (back s) (crt_back1 hm ht) (crt_back2 hm hs) (crt_back hm hb)]
  refine ssum_congr (fun a => ssum_congr (fun b => ?_))
  -- the right side as one character of `Shell m`
  have r1 : ∀ (Y : Shell n1), psi (rpow z n2) Y = psi z (Shell.ofNat (n2 * Y.val) : Shell m) := fun Y => by
    show rpow (rpow z n2) Y.val = rpow z ((n2 * Y.val) % m)
    rw [← rpow_mul, ← rpow_mod hz]
  have r2 : ∀ (Y : Shell n2), psi (rpow z n1) Y = psi z (Shell.ofNat (n1 * Y.val) : Shell m) := fun Y => by
    show rpow (rpow z n1) Y.val = rpow z ((n1 * Y.val) % m)
    rw [← rpow_mul, ← rpow_mod hz]
  rw [r1, r2, ← psi_add hz]
  congr 1
  -- the exponent identity in `Shell m`
  have v1 : (Shell.ofNat (c.val * n2) * (a * a) : Shell n1).val % n1 = (c.val * n2 * (a.val * a.val)) % n1 := by
    show ((c.val * n2) % n1 * ((a.val * a.val) % n1)) % n1 % n1 = _
    rw [FRC.Nat.mod_mod _ _ Pos.pos, ← FRC.Nat.mul_mod _ _ _ Pos.pos]
  have v2 : (Shell.ofNat (c.val * n1) * (b * b) : Shell n2).val % n2 = (c.val * n1 * (b.val * b.val)) % n2 := by
    show ((c.val * n1) % n2 * ((b.val * b.val) % n2)) % n2 % n2 = _
    rw [FRC.Nat.mod_mod _ _ Pos.pos, ← FRC.Nat.mul_mod _ _ _ Pos.pos]
  rw [lift2' hm v1, lift1' hm v2]
  have hN : (Shell.ofNat n1 : Shell m) * Shell.ofNat n2 = 0 := by rw [Shell.Prime.ofNat_mul, ← hm, Shell.Prime.ofNat_self]
  have e1 : (Shell.ofNat (n2 * (c.val * n2 * (a.val * a.val))) : Shell m)
      = Shell.ofNat n2 * ((Shell.ofNat c.val * Shell.ofNat n2) * (Shell.ofNat a.val * Shell.ofNat a.val)) := by
    rw [Shell.Prime.ofNat_mul, Shell.Prime.ofNat_mul, Shell.Prime.ofNat_mul, Shell.Prime.ofNat_mul]
  have e2 : (Shell.ofNat (n1 * (c.val * n1 * (b.val * b.val))) : Shell m)
      = Shell.ofNat n1 * ((Shell.ofNat c.val * Shell.ofNat n1) * (Shell.ofNat b.val * Shell.ofNat b.val)) := by
    rw [Shell.Prime.ofNat_mul, Shell.Prime.ofNat_mul, Shell.Prime.ofNat_mul, Shell.Prime.ofNat_mul]
  show c * (Shell.ofNat (n2 * a.val + n1 * b.val) * Shell.ofNat (n2 * a.val + n1 * b.val)) = _
  rw [e1, e2, ← Shell.Prime.ofNat_add_ofNat, ← Shell.Prime.ofNat_mul, ← Shell.Prime.ofNat_mul, Shell.ofNat_val, crt_id,
    hN, Shell.mul_zero, Shell.add_zero]

end crt

/-! ### The inverse modulo `N` and the prime factor -/

/-- One step of Euclid's algorithm: if `N N' = r t + 1`, then `t (N − 1)` inverts `r` modulo `N`. -/
theorem unit_step {N r N' t : Nat} (hN : 0 < N) (h : N * N' = r * t + 1) :
    (r * (t * (N - 1))) % N = 1 % N := by
  have hA : r * t * (N - 1) + r * t = N * (r * t) := by
    have e : r * t * (N - 1) + r * t = r * t * (N - 1 + 1) := by rw [Nat.left_distrib, Nat.mul_one]
    rw [e, FRC.Nat.sub_add_cancel (m := 1) hN, Nat.mul_comm (r * t) N]
  have e : r * (t * (N - 1)) + N * N' = N * (r * t) + 1 := by
    rw [h, ← Nat.add_assoc, ← FRC.Nat.mul_assoc r t (N - 1), hA]
  calc (r * (t * (N - 1))) % N = (N * N' + r * (t * (N - 1))) % N :=
        (FRC.Nat.add_mul_mod_self_left _ N' N hN).symm
    _ = (N * (r * t) + 1) % N := by rw [Nat.add_comm, e]
    _ = 1 % N := FRC.Nat.add_mul_mod_self_left 1 (r * t) N hN

/-- Euclid's algorithm on the moduli up to `B`: a count `c` that shares no divisor from `2` on with `N` has an
inverse modulo `N`. -/
theorem unit_bound : ∀ B N c, N ≤ B → 0 < N → (∀ d, 2 ≤ d → N % d = 0 → c % d ≠ 0) →
    ∃ c', c' < N ∧ (c * c') % N = 1 % N
  | 0, _, _, hB, hN, _ => absurd (Nat.lt_of_lt_of_le hN hB) (Nat.lt_irrefl 0)
  | B + 1, N, c, hB, hN, hc => by
    match Nat.eq_zero_or_pos (c % N) with
    | Or.inl h0 =>
      match Nat.lt_or_ge 1 N with
      | Or.inl h2 => exact absurd h0 (hc N h2 (FRC.Nat.mod_self N hN))
      | Or.inr h1 =>
        have e : N = 1 := Nat.le_antisymm h1 hN
        subst e
        exact ⟨0, hN, by rw [Nat.mod_one, Nat.mod_one]⟩
    | Or.inr hpos =>
      have hrB : c % N ≤ B := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.mod_lt c hN) hB)
      have hcN : ∀ d, 2 ≤ d → (c % N) % d = 0 → N % d ≠ 0 := fun d h2 hrd hNd => by
        have hd0 : 0 < d := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) h2
        obtain ⟨q, hq⟩ := FRC.Nat.mod_spec N hN c
        apply hc d h2 hNd
        rw [hq, FRC.Nat.add_mod _ _ d hd0, FRC.Nat.mul_mod_eq_zero_left hd0 hNd, hrd]
        exact FRC.Nat.zero_mod d
      obtain ⟨N', _, hN'⟩ := unit_bound B (c % N) N hrB hpos hcN
      obtain ⟨t, ht⟩ := FRC.Nat.mod_spec (c % N) hpos (N * N')
      rw [hN'] at ht
      match Nat.lt_or_ge 1 (c % N) with
      | Or.inl h2 =>
        rw [FRC.Nat.mod_eq_of_lt h2] at ht
        refine ⟨(t * (N - 1)) % N, Nat.mod_lt _ hN, ?_⟩
        rw [FRC.Nat.mul_mod_mod c _ N hN, ← FRC.Nat.mod_mul_mod c _ N hN]
        exact unit_step hN ht
      | Or.inr h1 =>
        have e : c % N = 1 := Nat.le_antisymm h1 hpos
        refine ⟨1, e ▸ Nat.mod_lt c hN, ?_⟩
        rw [← FRC.Nat.mod_mul_mod c 1 N hN, e]

/-- **The inverse modulo `N`.** A count `c` that shares no divisor from `2` on with `N` has an inverse modulo `N`. -/
theorem coprime_unit {N c : Nat} (hN : 0 < N) (hc : ∀ d, 2 ≤ d → N % d = 0 → c % d ≠ 0) :
    ∃ c', c' < N ∧ (c * c') % N = 1 % N :=
  unit_bound N N c (Nat.le_refl N) hN hc

/-- Below every bound `n`, a decidable property of counts has a witness or has none. -/
theorem witness_or_none (F : Nat → Prop) (dec : ∀ d, Decidable (F d)) :
    ∀ n, (∀ d, d < n → ¬ F d) ∨ (∃ d, d < n ∧ F d)
  | 0 => .inl (fun d hd => absurd hd (Nat.not_lt_zero d))
  | n + 1 =>
    match witness_or_none F dec n with
    | .inr ⟨d, hd, hF⟩ => .inr ⟨d, Nat.lt_succ_of_lt hd, hF⟩
    | .inl hnone =>
      match dec n with
      | .isTrue hF => .inr ⟨n, Nat.lt_succ_self n, hF⟩
      | .isFalse hF => .inl (fun d hd =>
          match Nat.decEq d n with
          | .isTrue he => he ▸ hF
          | .isFalse hne => hnone d (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hd) hne))

theorem mod_trans {n d q : Nat} (hq : 0 < q) (hd : 0 < d) (h1 : n % d = 0) (h2 : d % q = 0) : n % q = 0 :=
  match (FRC.Nat.dvd_iff_mod hd).mpr h1 with
  | ⟨c, hc⟩ => by rw [hc]; exact FRC.Nat.mul_mod_eq_zero_left hq h2

/-- **The prime factor.** Every count from `2` on has a prime factor, at most the count. -/
theorem prime_factor : ∀ m n, n ≤ m → 2 ≤ n → ∃ q, q ≤ n ∧ FRC.Nat.isPrime q ∧ n % q = 0
  | 0, _, hm, h2 => absurd (Nat.le_trans h2 hm) (Nat.not_succ_le_zero 1)
  | m + 1, n, hm, h2 =>
    have hn0 : 0 < n := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) h2
    match witness_or_none (fun d => 2 ≤ d ∧ n % d = 0) (fun _ => inferInstance) n with
    | .inl hnone => ⟨n, Nat.le_refl n, ⟨h2, fun d hd h2d hmod => hnone d hd ⟨h2d, hmod⟩⟩, FRC.Nat.mod_self n hn0⟩
    | .inr ⟨d, hd, ⟨h2d, hmod⟩⟩ =>
      have hd0 : 0 < d := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) h2d
      match prime_factor m d (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hd hm)) h2d with
      | ⟨q, hqd, hq, hdq⟩ =>
        ⟨q, Nat.le_trans hqd (Nat.le_of_lt hd), hq, mod_trans (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hq.1) hd0 hmod hdq⟩

end GaussCRT
end Cyclo
end FRC
