import FrcCore.Theme.FrameLaw

/-!
# The frame law of the sign: the twists

Reciprocity as a product of signs in the shell, the second supplement in the form `(2/ℓ) = t8(ℓ)`, and the twist of a
Gauss sum by an odd prime on an odd divisor of `4κ` and on a power of two (row 42:C16). No axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FRC
namespace Cyclo
namespace FrameLaw

open FRC.Cyclo.Prod FRC.Cyclo.GaussLemma FRC.Cyclo.PrimeTwist

section shell
variable {p : Nat} [Pos p]

/-! ### Signs from bits, and reciprocity as a product of signs -/

/-- The sign of a bit: `1` at `0` and `−1` at `1`. -/
def sgnb (b : Shell 2) : Shell p := if b = 0 then 1 else -1

theorem sgnb_zero : (sgnb (0 : Shell 2) : Shell p) = 1 := ite_eq_left rfl
theorem sgnb_one : (sgnb (1 : Shell 2) : Shell p) = -1 := ite_eq_right (by decide)

theorem sgnb_add (a b : Shell 2) : (sgnb (a + b) : Shell p) = sgnb a * sgnb b :=
  match FRC.Cyclo.Reciprocity.two_cases a, FRC.Cyclo.Reciprocity.two_cases b with
  | Or.inl ha, Or.inl hb => by
    rw [ha, hb, show (0 + 0 : Shell 2) = 0 by decide, sgnb_zero, Shell.one_mul]
  | Or.inl ha, Or.inr hb => by
    rw [ha, hb, show (0 + 1 : Shell 2) = 1 by decide, sgnb_zero, sgnb_one, Shell.one_mul]
  | Or.inr ha, Or.inl hb => by
    rw [ha, hb, show (1 + 0 : Shell 2) = 1 by decide, sgnb_zero, sgnb_one, Shell.mul_one]
  | Or.inr ha, Or.inr hb => by
    rw [ha, hb, show (1 + 1 : Shell 2) = 0 by decide, sgnb_zero, sgnb_one, Shell.neg_mul_neg, Shell.one_mul]

theorem sgnb_nat (n : Nat) : (sgnb (Shell.ofNat n : Shell 2) : Shell p) = rpow (-1 : Shell p) n := by
  rw [rpow_eq, FRC.Cyclo.Reciprocity.neg_one_pow n]
  exact match FRC.Nat.mod_two_cases n with
    | Or.inl h0 => by
      rw [ite_eq_left h0, show (Shell.ofNat n : Shell 2) = 0 from Shell.ext h0, sgnb_zero]
    | Or.inr h1 => by
      have hn : ¬ n % 2 = 0 := by rw [h1]; decide
      rw [ite_eq_right hn, show (Shell.ofNat n : Shell 2) = 1 from Shell.ext h1, sgnb_one]

theorem leg_bit {q h : Nat} [Pos q] {y : Shell q} (hy : y ≠ 0) :
    (leg h y : Shell p) = sgnb (if y ^ h = 1 then (0 : Shell 2) else 1) := by
  unfold leg
  rw [ite_eq_right hy]
  exact if hc : y ^ h = 1 then by rw [ite_eq_left hc, ite_eq_left hc, sgnb_zero]
    else by rw [ite_eq_right hc, ite_eq_right hc, sgnb_one]

theorem ofNat_prime_ne {q ℓ : Nat} [Pos q] (hq : FRC.Nat.isPrime q) (hl : FRC.Nat.isPrime ℓ) (hne : q ≠ ℓ) :
    (Shell.ofNat ℓ : Shell q) ≠ 0 := fun h0 =>
  FRC.Cyclo.Reciprocity.prime_mod_ne hl hq.1 hne (congrArg Shell.val h0)

/-- Quadratic reciprocity as a product of signs in the shell `p`. -/
theorem recip_sign {q ℓ hq hl : Nat} [Pos q] [Pos ℓ] (hqp : FRC.Nat.isPrime q) (hqh : q = hq + hq + 1)
    (hlp : FRC.Nat.isPrime ℓ) (hlh : ℓ = hl + hl + 1) (hne : q ≠ ℓ) :
    (leg hq (Shell.ofNat ℓ : Shell q) : Shell p) * leg hl (Shell.ofNat q : Shell ℓ) = rpow (-1 : Shell p) (hq * hl) := by
  rw [leg_bit (ofNat_prime_ne hqp hlp hne), leg_bit (ofNat_prime_ne hlp hqp (fun e => hne e.symm)), ← sgnb_add,
    FRC.Cyclo.Reciprocity.reciprocity hqp hqh hlp hlh hne, sgnb_nat]

/-- The correction of reciprocity: `1` for `ℓ ≡ 1` and `sgn4 m` for `ℓ ≡ 3 (mod 4)`. -/
def qr (ℓ m : Nat) : Shell p := if ℓ % 4 = 1 then 1 else sgn4 m

theorem qr_mul (ℓ : Nat) {a b : Nat} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    (qr ℓ (a * b) : Shell p) = qr ℓ a * qr ℓ b := by
  unfold qr
  exact if hc : ℓ % 4 = 1 then by rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc, Shell.one_mul]
    else by rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc, sgn4_mul ha hb]

theorem qr_sq (ℓ : Nat) {a : Nat} (ha : a % 2 = 1) : (qr ℓ a : Shell p) * qr ℓ a = 1 := by
  unfold qr
  exact if hc : ℓ % 4 = 1 then by rw [ite_eq_left hc, Shell.one_mul] else by rw [ite_eq_right hc, sgn4_sq ha]

theorem rpow_neg_one_mul (a b : Nat) : rpow (-1 : Shell p) (a * b) = rpow (rpow (-1 : Shell p) b) a := by
  rw [Nat.mul_comm, rpow_mul]

theorem hh_qr {q ℓ hq hl : Nat} (hqh : q = hq + hq + 1) (hlh : ℓ = hl + hl + 1) :
    rpow (-1 : Shell p) (hq * hl) = qr ℓ q := by
  rw [rpow_neg_one_mul, ← sgn4_half hlh]
  unfold qr sgn4
  exact if hc : ℓ % 4 = 1 then by rw [ite_eq_left hc, ite_eq_left hc, one_rpow]
    else by rw [ite_eq_right hc, ite_eq_right hc, ← sgn4_half hqh]; rfl

/-- `(ℓ/q) = (q/ℓ) · qr(ℓ, q)` for distinct odd primes. -/
theorem flip {q ℓ hq hl : Nat} [Pos q] [Pos ℓ] (hqp : FRC.Nat.isPrime q) (hqh : q = hq + hq + 1)
    (hlp : FRC.Nat.isPrime ℓ) (hlh : ℓ = hl + hl + 1) (hne : q ≠ ℓ) :
    (leg hq (Shell.ofNat ℓ : Shell q) : Shell p) = leg hl (Shell.ofNat q : Shell ℓ) * qr ℓ q := by
  have h := recip_sign (p := p) hqp hqh hlp hlh hne
  rw [hh_qr hqh hlh] at h
  have hs := leg_sq (R := Shell p) hlp hlh (ofNat_prime_ne hlp hqp (fun e => hne e.symm))
  rw [← h, Shell.mul_comm (leg hq _ : Shell p) (leg hl _), ← Shell.mul_assoc, hs, Shell.one_mul]

/-! ### The twist by a prime `ℓ` on an odd divisor of `4κ` -/

theorem twist_prime {q hq : Nat} [Pos q] (hqp : FRC.Nat.isPrime q) (hqh : q = hq + hq + 1) {z : Shell p}
    (H : Root z q) {a x : Shell q} (ha : a ≠ 0) (hx : x ≠ 0) :
    gsum z (a * x) = leg hq a * gsum z x := by
  rw [gauss_twist hqp hqh H (Shell.Prime.mul_ne_zero hqp ha hx), leg_mul hqp hqh ha, Shell.mul_assoc,
    ← gauss_twist hqp hqh H hx]

section red
variable {m n k : Nat} [Pos m] [Pos n] [Pos k] (hm : m = n * k)
include hm

theorem red_ofNat (ℓ : Nat) : (Shell.ofNat (Shell.ofNat ℓ : Shell m).val : Shell n) = Shell.ofNat ℓ :=
  Shell.ext (by show ℓ % m % n = ℓ % n; exact FRC.Cyclo.GaussCRT.modmod1 hm ℓ)

theorem red_twist (ℓ : Nat) (c : Shell m) :
    (Shell.ofNat ((Shell.ofNat ℓ : Shell m) * c).val : Shell n) = Shell.ofNat ℓ * Shell.ofNat c.val := by
  rw [red_mul hm, red_ofNat hm]

theorem red_twist_t (ℓ : Nat) (c : Shell m) (t : Nat) :
    (Shell.ofNat (((Shell.ofNat ℓ : Shell m) * c).val * t) : Shell n) = Shell.ofNat ℓ * Shell.ofNat (c.val * t) := by
  rw [red_val, red_twist hm, red_val, Shell.mul_assoc]

end red

theorem mul_mod_self (a b : Nat) (hb : 0 < b) : (b * a) % b = 0 := by
  have h := FRC.Nat.add_mul_mod_self_left 0 a b hb
  rw [Nat.add_zero] at h
  exact h.trans (Nat.zero_mod b)

theorem leg_one {ℓ hl : Nat} [Pos ℓ] (hlp : FRC.Nat.isPrime ℓ) : (leg hl (Shell.ofNat 1 : Shell ℓ) : Shell p) = 1 := by
  rw [show (Shell.ofNat 1 : Shell ℓ) = 1 from rfl]
  unfold leg
  rw [ite_eq_right (Shell.Prime.one_ne_zero hlp), ite_eq_left (Shell.one_pow hl)]

theorem qr_one (ℓ : Nat) : (qr ℓ 1 : Shell p) = 1 := by
  unfold qr
  exact if hc : ℓ % 4 = 1 then by rw [ite_eq_left hc] else by rw [ite_eq_right hc]; rfl

theorem one_twist (z : Shell p) (x c : Shell 1) : gsum z x = gsum z c :=
  match x, c with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨k + 1, h⟩, _ => absurd h (Nat.not_lt_of_le (Nat.le_add_left 1 k))
  | _, ⟨k + 1, h⟩ => absurd h (Nat.not_lt_of_le (Nat.le_add_left 1 k))

theorem leg_nat_mul {ℓ hl : Nat} [Pos ℓ] (hlp : FRC.Nat.isPrime ℓ) (hlh : ℓ = hl + hl + 1) {a : Nat} (ha : a % ℓ ≠ 0)
    (b : Nat) : (leg hl (Shell.ofNat (a * b) : Shell ℓ) : Shell p)
      = leg hl (Shell.ofNat a : Shell ℓ) * leg hl (Shell.ofNat b : Shell ℓ) := by
  rw [red_val]
  exact leg_mul hlp hlh (fun h0 => ha (congrArg Shell.val h0)) _

theorem mix4 (A Q B R X Y : Shell p) : A * Q * X * (B * R * Y) = A * B * (Q * R) * (X * Y) :=
  Shell.Frame.RE.sound (Shell.Frame.look [A, Q, B, R, X, Y])
    (.mul (.mul (.mul (.var 0) (.var 1)) (.var 4)) (.mul (.mul (.var 2) (.var 3)) (.var 5)))
    (.mul (.mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.mul (.var 4) (.var 5))) (by decide +kernel)

theorem mix5 (Q A B Y : Shell p) : Q * (A * B * Y) = A * B * (Q * Y) :=
  Shell.Frame.RE.sound (Shell.Frame.look [Q, A, B, Y])
    (.mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3))) (.mul (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 3)))
    (by decide +kernel)

/-! ### The twist by an odd `ℓ` on a power of two -/

def t8 (ℓ : Nat) : Shell p := if ℓ % 8 = 1 then 1 else if ℓ % 8 = 7 then 1 else -1
def u4 (ℓ : Nat) (W : Shell p) : Shell p := if ℓ % 4 = 1 then 1 else -W

theorem t8_sq (ℓ : Nat) : (t8 ℓ : Shell p) * t8 ℓ = 1 := by
  unfold t8
  exact if h1 : ℓ % 8 = 1 then by rw [ite_eq_left h1, Shell.one_mul]
    else if h7 : ℓ % 8 = 7 then by rw [ite_eq_right h1, ite_eq_left h7, Shell.one_mul]
    else by rw [ite_eq_right h1, ite_eq_right h7, Shell.neg_mul_neg, Shell.one_mul]

theorem odd_val_twist {d k : Nat} [Pos d] [Pos k] (hd : d = 2 * k) {ℓ : Nat} (hl : ℓ % 2 = 1) (c : Shell d)
    (hc : c.val % 2 = 1) : ((Shell.ofNat ℓ : Shell d) * c).val % 2 = 1 := by
  show ℓ % d * c.val % d % 2 = 1
  rw [FRC.Cyclo.GaussCRT.modmod1 hd, FRC.Nat.mul_mod _ _ 2 (by decide), FRC.Cyclo.GaussCRT.modmod1 hd, hl, hc]

theorem g4_form (w : Shell p) (hw : w * w = -1) (x : Shell 4) : gsum w x = (1 + 1) * (1 + rpow w x.val) := by
  have hz : rpow w 4 = 1 := by rw [four_id, hw, Shell.neg_mul_neg, Shell.one_mul]
  rw [gsum_unit w hz x ⟨1, by decide⟩ (Shell.mul_one x)]
  show 0 + 1 + 1 * rpow w x.val + 1 + 1 * rpow w x.val = (1 + 1) * (1 + rpow w x.val)
  exact Shell.Frame.RE.sound (Shell.Frame.look [rpow w x.val])
    (.add (.add (.add (.add .zero .one) (.mul .one (.var 0))) .one) (.mul .one (.var 0)))
    (.mul (.add .one .one) (.add .one (.var 0))) (by decide +kernel)

theorem g8_form (z : Shell p) (hr : z * z * (z * z) = -1) (x : Shell 8) (hx : x.val % 2 = 1) :
    gsum z x = (1 + 1 + 1 + 1) * rpow z x.val := by
  have hz : rpow z 8 = 1 := by rw [eight_id, hr, Shell.neg_mul_neg, Shell.one_mul]
  have hu := odd_pow (z * z) hr hx
  rw [mul_rpow] at hu
  have hy : rpow z x.val * rpow z x.val * (rpow z x.val * rpow z x.val) + 1 = 0 := by
    rw [Shell.mul_mul_mul_comm, hu]; exact Shell.neg_add 1
  rw [gsum_unit z hz x ⟨1, by decide⟩ (Shell.mul_one x)]
  have e1 : gsum (rpow z x.val) (⟨1, by decide⟩ : Shell 8) =
      0 + 1 + 1 * rpow z x.val + 1 * rpow z x.val * rpow z x.val * rpow z x.val * rpow z x.val + 1 * rpow z x.val
        + 1 + 1 * rpow z x.val + 1 * rpow z x.val * rpow z x.val * rpow z x.val * rpow z x.val + 1 * rpow z x.val := rfl
  generalize rpow z x.val = y at e1 hy ⊢
  have key : 0 + 1 + 1 * y + 1 * y * y * y * y + 1 * y + 1 + 1 * y + 1 * y * y * y * y + 1 * y = (1 + 1 + 1 + 1) * y + (y * y * (y * y) + 1) * (1 + 1) :=
    Shell.Frame.RE.sound (Shell.Frame.look [y]) (.add (.add (.add (.add (.add (.add (.add (.add .zero .one) (.mul .one (.var 0))) (.mul (.mul (.mul (.mul .one (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul .one (.var 0))) .one) (.mul .one (.var 0))) (.mul (.mul (.mul (.mul .one (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.mul .one (.var 0))) (.add (.mul (.add (.add (.add .one .one) .one) .one) (.var 0)) (.mul (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))) .one) (.add .one .one))) (by decide +kernel)
  rw [e1, key, hy, Shell.zero_mul, Shell.add_zero]

theorem mod8_of_odd {a : Nat} (ha : a % 2 = 1) : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by
  have h1 : a % 8 % 2 = 1 := (FRC.Cyclo.GaussCRT.modmod1 (n1 := 2) (n2 := 4) (m := 8) rfl a).trans ha
  have h2 : a % 8 < 8 := Nat.mod_lt a (by decide)
  generalize a % 8 = r at h1 h2 ⊢
  match r, h2 with
  | 0, _ => exact absurd h1 (by decide)
  | 1, _ => exact Or.inl rfl
  | 2, _ => exact absurd h1 (by decide)
  | 3, _ => exact Or.inr (Or.inl rfl)
  | 4, _ => exact absurd h1 (by decide)
  | 5, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 6, _ => exact absurd h1 (by decide)
  | 7, _ => exact Or.inr (Or.inr (Or.inr rfl))
  | k + 8, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 8 k))

theorem mod4_of_mod8 {a r : Nat} (h : a % 8 = r) : a % 4 = r % 4 := by
  rw [← h]; exact (FRC.Cyclo.GaussCRT.modmod1 (n1 := 4) (n2 := 2) (m := 8) rfl a).symm

theorem twist_val_pow {d : Nat} [Pos d] (z : Shell p) (hz : rpow z d = 1) (ℓ : Nat) (c : Shell d) :
    rpow z ((Shell.ofNat ℓ : Shell d) * c).val = rpow (rpow z c.val) (ℓ % d) := by
  show rpow z (ℓ % d * c.val % d) = _
  rw [← rpow_mod hz, Nat.mul_comm, rpow_mul]

theorem base4_twist (w : Shell p) (hw : w * w = -1) {ℓ : Nat} (hl : ℓ % 2 = 1) (c : Shell 4) (hc : c.val % 2 = 1) :
    gsum w ((Shell.ofNat ℓ : Shell 4) * c) = rpow (t8 ℓ) 0 * u4 ℓ (rpow w c.val) * gsum w c := by
  have hz : rpow w 4 = 1 := by rw [four_id, hw, Shell.neg_mul_neg, Shell.one_mul]
  have hy4 : rpow (rpow w c.val) 4 = 1 := by rw [← rpow_mul, Nat.mul_comm, rpow_mul, hz, one_rpow]
  have hY : rpow w ((Shell.ofNat ℓ : Shell 4) * c).val = sgn4 ℓ * rpow w c.val := by
    rw [twist_val_pow w hz, ← rpow_mod hy4, ← rpow_mul, pow_twist w hw hc hl]
  have hy := odd_pow w hw hc
  rw [g4_form w hw, g4_form w hw, hY]
  unfold u4 sgn4
  exact match mod4_of_odd hl with
    | Or.inl h => by
      rw [h]
      show (1 + 1) * (1 + 1 * rpow w c.val) = 1 * 1 * ((1 + 1) * (1 + rpow w c.val))
      rw [Shell.one_mul, Shell.one_mul, Shell.one_mul]
    | Or.inr h => by
      rw [h]
      show (1 + 1) * (1 + -1 * rpow w c.val) = 1 * -rpow w c.val * ((1 + 1) * (1 + rpow w c.val))
      have key : (1 + 1) * (1 + -1 * rpow w c.val) = 1 * -rpow w c.val * ((1 + 1) * (1 + rpow w c.val))
          + (rpow w c.val * rpow w c.val + 1) * (1 + 1) :=
        Shell.Frame.RE.sound (Shell.Frame.look [rpow w c.val]) (.mul (.add .one .one) (.add .one (.mul (.neg .one) (.var 0)))) (.add (.mul (.mul .one (.neg (.var 0))) (.mul (.add .one .one) (.add .one (.var 0)))) (.mul (.add (.mul (.var 0) (.var 0)) .one) (.add .one .one))) (by decide +kernel)
      rw [key, hy, Shell.neg_add, Shell.zero_mul, Shell.add_zero]

theorem base8_twist (z : Shell p) (hr : z * z * (z * z) = -1) {ℓ : Nat} (hl : ℓ % 2 = 1) (c : Shell 8)
    (hc : c.val % 2 = 1) :
    gsum z ((Shell.ofNat ℓ : Shell 8) * c) = rpow (t8 ℓ) 1 * u4 ℓ (rpow (z * z) c.val) * gsum z c := by
  have hz : rpow z 8 = 1 := by rw [eight_id, hr, Shell.neg_mul_neg, Shell.one_mul]
  have hu := odd_pow (z * z) hr hc
  rw [mul_rpow] at hu
  have hy : rpow z c.val * rpow z c.val * (rpow z c.val * rpow z c.val) + 1 = 0 := by
    rw [Shell.mul_mul_mul_comm, hu]; exact Shell.neg_add 1
  rw [g8_form z hr _ (odd_val_twist (k := 4) rfl hl c hc), g8_form z hr c hc, twist_val_pow z hz, mul_rpow]
  unfold t8 u4
  generalize rpow z c.val = y at hy ⊢
  exact match mod8_of_odd hl with
    | Or.inl h => by
      rw [h, mod4_of_mod8 h]
      show (1 + 1 + 1 + 1) * (1 * y) = 1 * 1 * 1 * ((1 + 1 + 1 + 1) * y)
      rw [Shell.one_mul, Shell.one_mul, Shell.one_mul, Shell.one_mul]
    | Or.inr (Or.inl h) => by
      rw [h, mod4_of_mod8 h]
      show (1 + 1 + 1 + 1) * (1 * y * y * y) = 1 * -1 * -(y * y) * ((1 + 1 + 1 + 1) * y)
      exact Shell.Frame.RE.sound (Shell.Frame.look [y]) (.mul (.add (.add (.add .one .one) .one) .one) (.mul (.mul (.mul .one (.var 0)) (.var 0)) (.var 0))) (.mul (.mul (.mul .one (.neg .one)) (.neg (.mul (.var 0) (.var 0)))) (.mul (.add (.add (.add .one .one) .one) .one) (.var 0))) (by decide +kernel)
    | Or.inr (Or.inr (Or.inl h)) => by
      rw [h, mod4_of_mod8 h]
      show (1 + 1 + 1 + 1) * (1 * y * y * y * y * y) = 1 * -1 * 1 * ((1 + 1 + 1 + 1) * y)
      have key : (1 + 1 + 1 + 1) * (1 * y * y * y * y * y) = 1 * -1 * 1 * ((1 + 1 + 1 + 1) * y) + (y * y * (y * y) + 1) * ((1 + 1 + 1 + 1) * y) :=
        Shell.Frame.RE.sound (Shell.Frame.look [y]) (.mul (.add (.add (.add .one .one) .one) .one) (.mul (.mul (.mul (.mul (.mul .one (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.add (.mul (.mul (.mul .one (.neg .one)) .one) (.mul (.add (.add (.add .one .one) .one) .one) (.var 0))) (.mul (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))) .one) (.mul (.add (.add (.add .one .one) .one) .one) (.var 0)))) (by decide +kernel)
      rw [key, hy, Shell.zero_mul, Shell.add_zero]
    | Or.inr (Or.inr (Or.inr h)) => by
      rw [h, mod4_of_mod8 h]
      show (1 + 1 + 1 + 1) * (1 * y * y * y * y * y * y * y) = 1 * 1 * -(y * y) * ((1 + 1 + 1 + 1) * y)
      have key : (1 + 1 + 1 + 1) * (1 * y * y * y * y * y * y * y) = 1 * 1 * -(y * y) * ((1 + 1 + 1 + 1) * y) + (y * y * (y * y) + 1) * ((1 + 1 + 1 + 1) * (y * y * y)) :=
        Shell.Frame.RE.sound (Shell.Frame.look [y]) (.mul (.add (.add (.add .one .one) .one) .one) (.mul (.mul (.mul (.mul (.mul (.mul (.mul .one (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0))) (.add (.mul (.mul (.mul .one .one) (.neg (.mul (.var 0) (.var 0)))) (.mul (.add (.add (.add .one .one) .one) .one) (.var 0))) (.mul (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))) .one) (.mul (.add (.add (.add .one .one) .one) .one) (.mul (.mul (.var 0) (.var 0)) (.var 0))))) (by decide +kernel)
      rw [key, hy, Shell.zero_mul, Shell.add_zero]

/-! ### The second supplement in the form `(2/ℓ) = t8(ℓ)` -/

theorem count_bit (h r b : Nat) (hr : h = 2 * r + b) (hb : b ≤ 1) :
    rsum (fun j => if h < 2 * (j + 1) then (1 : Shell 2) else 0) h = Shell.ofNat (r + b) := by
  have hsplit : h = r + (r + b) := by rw [hr, Nat.two_mul, Nat.add_assoc]
  have e : rsum (fun j => if h < 2 * (j + 1) then (1 : Shell 2) else 0) h
      = rsum (fun j => if h < 2 * (j + 1) then (1 : Shell 2) else 0) (r + (r + b)) := by rw [← hsplit]
  rw [e, FRC.Cyclo.Reciprocity.rsum_add_range]
  have h0 : rsum (fun j => if h < 2 * (j + 1) then (1 : Shell 2) else 0) r = 0 :=
    rsum_eq_zero r (fun j hj => ite_eq_right (Nat.not_lt_of_le (by
      rw [hr]; exact Nat.le_trans (Nat.mul_le_mul_left 2 hj) (Nat.le_add_right (2 * r) b))))
  have h1 : rsum (fun j => if h < 2 * (r + j + 1) then (1 : Shell 2) else 0) (r + b)
      = rsum (fun _ => (1 : Shell 2)) (r + b) :=
    rsum_congr (r + b) (fun j _ => ite_eq_left (by
      rw [hr]
      refine Nat.lt_of_le_of_lt (Nat.add_le_add_left hb (2 * r)) ?_
      rw [Nat.mul_succ]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * r + 1))
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_add_right r j)) 2)))
  rw [h0, h1, rsum_const, CR.mul_one, CR.zero_add, FRC.Cyclo.FrameSign.rnat_eq]

theorem t8_leg {ℓ hl : Nat} [Pos ℓ] (hlp : FRC.Nat.isPrime ℓ) (hlh : ℓ = hl + hl + 1) :
    (t8 ℓ : Shell p) = leg hl (Shell.ofNat 2 : Shell ℓ) := by
  have h2 : (Shell.ofNat 2 : Shell ℓ) ≠ 0 :=
    Shell.Prime.ofNat_ne_zero (by decide) (FRC.Cyclo.Reciprocity.two_lt_of hlp hlh)
  rw [leg_bit h2, FRC.Cyclo.Reciprocity.second_supplement hlp hlh]
  match FRC.Nat.mod_spec 4 (by decide) hl with
  | ⟨j, hj⟩ =>
    have hl8 : ℓ % 8 = (hl % 4 + hl % 4 + 1) % 8 := by
      have e : ℓ = 8 * j + (hl % 4 + hl % 4 + 1) := by
        rw [hlh]
        conv => lhs; rw [hj]
        rw [FRC.Nat.add_add_add_comm, Nat.add_assoc, ← Nat.add_mul]
      rw [e, FRC.Nat.add_mul_mod_self_left]
      decide
    unfold t8
    rw [hl8]
    have ht : hl % 4 < 4 := Nat.mod_lt hl (by decide)
    generalize hT : hl % 4 = t at hj ht
    match t, ht with
    | 0, _ =>
      rw [count_bit hl (2 * j) 0 (by rw [hj, ← Nat.mul_assoc]) (by decide), sgnb_nat, rpow_add, rpow_mul,
        neg_one_sq, one_rpow]
      show (1 : Shell p) = 1 * 1; rw [Shell.one_mul]
    | 1, _ =>
      rw [count_bit hl (2 * j) 1 (by rw [hj, ← Nat.mul_assoc]) (by decide), sgnb_nat, rpow_add, rpow_mul,
        neg_one_sq, one_rpow, rpow_one]
      show (-1 : Shell p) = 1 * -1; rw [Shell.one_mul]
    | 2, _ =>
      rw [count_bit hl (2 * j + 1) 0 (by rw [hj, Nat.left_distrib, ← Nat.mul_assoc]) (by decide), sgnb_nat,
        rpow_add, rpow_add, rpow_mul, neg_one_sq, one_rpow, rpow_one]
      show (-1 : Shell p) = 1 * -1 * 1; rw [Shell.mul_one, Shell.one_mul]
    | 3, _ =>
      rw [count_bit hl (2 * j + 1) 1 (by rw [hj, Nat.left_distrib, ← Nat.mul_assoc]) (by decide), sgnb_nat,
        rpow_add, rpow_add, rpow_mul, neg_one_sq, one_rpow, rpow_one]
      show (1 : Shell p) = 1 * (-1) * (-1)
      rw [Shell.one_mul, Shell.neg_mul_neg, Shell.one_mul]
    | k + 4, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 4 k))

variable {κ : Nat} {g : Shell p}

/-- For odd `m` with `e m = 4κ`, a unit `c` modulo `m` and an odd prime `ℓ ∤ m`,
`S_m(ℓc; g^e) = (m/ℓ) · qr(ℓ, m) · S_m(c; g^e)`. -/
theorem odd_twist (F : Shell.Frame p κ g) {ℓ hl : Nat} [Pos ℓ] (hlp : FRC.Nat.isPrime ℓ) (hlh : ℓ = hl + hl + 1) :
    ∀ (B m : Nat) {e : Nat} [Pos m], m ≤ B → m % 2 = 1 → e * m = 4 * κ → m % ℓ ≠ 0 →
    ∀ c c' : Shell m, c * c' = 1 →
    gsum (rpow g e) ((Shell.ofNat ℓ : Shell m) * c)
      = leg hl (Shell.ofNat m : Shell ℓ) * qr ℓ m * gsum (rpow g e) c
  | 0, m, e, _, hB, _, _, _, _, _, _ => absurd (Nat.le_antisymm hB (Nat.zero_le m) ▸ (Pos.pos : 0 < m)) (Nat.lt_irrefl 0)
  | B + 1, m, e, _, hB, hodd, he, hml, c, c', hcc => by
    have hm0 : 0 < m := Pos.pos
    have hl0 : 0 < ℓ := Pos.pos
    match Nat.lt_or_ge 1 m with
    | Or.inr hle =>
      have hm1 : m = 1 := Nat.le_antisymm hle hm0
      subst hm1
      rw [leg_one hlp, qr_one, Shell.one_mul, Shell.one_mul]
      exact one_twist _ _ c
    | Or.inl hlt =>
      match FRC.Cyclo.GaussCRT.prime_factor m m (Nat.le_refl m) hlt with
      | ⟨q, _, hq, hqm⟩ =>
        have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide) hq.1
        have _ : Pos q := ⟨hq0⟩
        have hqℓ : q ≠ ℓ := fun e => hml (e ▸ hqm)
        have hqmodl : q % ℓ ≠ 0 := FRC.Cyclo.Reciprocity.prime_mod_ne hq hlp.1 (fun e => hqℓ e.symm)
        have hlq : (Shell.ofNat ℓ : Shell q) ≠ 0 := ofNat_prime_ne hq hlp hqℓ
        match FRC.Nat.mod_spec q hq0 m with
        | ⟨N, hN⟩ =>
          rw [hqm, Nat.add_zero] at hN
          have hNpos : 0 < N := Nat.pos_of_ne_zero (fun h0 => by
            rw [h0, Nat.mul_zero] at hN; exact absurd (hN ▸ hm0) (Nat.lt_irrefl 0))
          have _ : Pos N := ⟨hNpos⟩
          have hqodd : q % 2 = 1 := odd_of_mul_left (hN ▸ hodd)
          have hNodd : N % 2 = 1 := odd_of_mul_left ((Nat.mul_comm q N) ▸ hN ▸ hodd)
          have hNl : N % ℓ ≠ 0 := fun h0 => hml (dvd_mod hl0 hNpos
            (by rw [hN, Nat.mul_comm]; exact mul_mod_self q N hNpos) h0)
          match FRC.Nat.mod_spec 2 (by decide) q with
          | ⟨h, hh2⟩ =>
            rw [hqodd] at hh2
            have hh : q = h + h + 1 := by rw [hh2, Nat.two_mul]
            have hNm : N < m := by
              rw [hN]
              exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hNpos)
                ((Nat.two_mul N) ▸ Nat.mul_le_mul_right N hq.1)
            have hNB : N ≤ B := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hNm hB)
            have hz : rpow (rpow g e) m = 1 := by rw [← rpow_mul, he]; exact frame_one F
            have hcq := unit_ne_zero hN hq hcc
            match Nat.decEq (N % q) 0 with
            | isFalse hqN =>
              have hmN : m = N * q := hN.trans (Nat.mul_comm q N)
              match FRC.Cyclo.GaussCRT.coprime_unit hq0 (c := N) (fun d h2 hd => by
                    rw [prime_div_eq hq h2 hd]; exact hqN),
                  FRC.Cyclo.GaussCRT.coprime_unit hNpos (c := q) (fun d h2 hd hdq => by
                    rw [prime_div_eq hq h2 hdq] at hd; exact hqN hd) with
              | ⟨t, _, ht⟩, ⟨s, _, hs⟩ =>
                have ht' : (Shell.ofNat (N * t) : Shell q) = 1 := Shell.ext ht
                have hs' : (Shell.ofNat (q * s) : Shell N) = 1 := Shell.ext hs
                have hb : (Shell.ofNat (N * t + q * s) : Shell m) = 1 := Shell.ext (by
                  show (N * t + q * s) % m = 1 % m
                  rw [hN]
                  refine crt_one hq hNpos (fun h0 => hqN h0) _ ?_ ?_
                  · rw [Nat.add_comm, FRC.Nat.add_mul_mod_self_left (N * t) s q hq0]; exact ht
                  · rw [FRC.Nat.add_mul_mod_self_left (q * s) t N hNpos]; exact hs)
                rw [FRC.Cyclo.GaussCRT.gauss_crt hN ht' hs' hb hz ((Shell.ofNat ℓ : Shell m) * c),
                  FRC.Cyclo.GaussCRT.gauss_crt hN ht' hs' hb hz c, red_twist_t hN, red_twist_t hmN,
                  ← rpow_mul g e N, ← rpow_mul g e q]
                have hNq : (Shell.ofNat N : Shell q) * Shell.ofNat t = 1 := by rw [← red_val]; exact ht'
                have hA : (Shell.ofNat (c.val * N) : Shell q) ≠ 0 := fun h0 => by
                  have hu := unit_mul (red_unit hN hcc) hNq
                  rw [← red_val, h0, Shell.zero_mul] at hu
                  exact Shell.Prime.one_ne_zero hq hu.symm
                have heq : e * N * q = 4 * κ := by rw [Nat.mul_assoc, Nat.mul_comm N q, ← hN]; exact he
                have H : Root (rpow g (e * N)) q := frame_root_div F (by rw [Nat.mul_comm]; exact heq)
                rw [twist_prime hq hh H hlq hA, flip hq hh hlp hlh hqℓ]
                have hqN' : (Shell.ofNat q : Shell N) * Shell.ofNat s = 1 := by rw [← red_val]; exact hs'
                have hu2 := unit_mul (red_unit hmN hcc) hqN'
                rw [← red_val] at hu2
                have heN : e * q * N = 4 * κ := by rw [Nat.mul_assoc, ← hN]; exact he
                rw [odd_twist F hlp hlh B N hNB hNodd heN hNl _ _ hu2, mix4]
                have key : ∀ X : Shell p, leg hl (Shell.ofNat q : Shell ℓ) * leg hl (Shell.ofNat N : Shell ℓ)
                    * (qr ℓ q * qr ℓ N) * X = leg hl (Shell.ofNat m : Shell ℓ) * qr ℓ m * X := fun X => by
                  rw [hN, leg_nat_mul hlp hlh hqmodl, qr_mul ℓ hqodd hNodd]
                exact key _
            | isTrue hqN =>
              match FRC.Nat.mod_spec q hq0 N with
              | ⟨N', hN'⟩ =>
                rw [hqN, Nat.add_zero] at hN'
                have hN'pos : 0 < N' := Nat.pos_of_ne_zero (fun h0 => by
                  rw [h0, Nat.mul_zero] at hN'; exact absurd (hN' ▸ hNpos) (Nat.lt_irrefl 0))
                have _ : Pos N' := ⟨hN'pos⟩
                have _ : Pos (q * N') := ⟨Nat.mul_pos hq0 hN'pos⟩
                have hm2 : m = q * N' * q := by rw [hN, hN', Nat.mul_comm q (q * N')]
                have Hq : Root (rpow (rpow g e) (q * N')) q := by
                  rw [← rpow_mul]
                  refine frame_root_div F ?_
                  rw [Nat.mul_comm q, Nat.mul_assoc, ← hm2]; exact he
                have hmN' : m = N' * (q * q) := by rw [hm2, Nat.mul_comm (q * N') q, ← Nat.mul_assoc, Nat.mul_comm]
                have hmq : m = q * (N' * q) := by rw [hm2, Nat.mul_assoc]
                have _ : Pos (q * q) := ⟨Nat.mul_pos hq0 hq0⟩
                have _ : Pos (N' * q) := ⟨Nat.mul_pos hN'pos hq0⟩
                have hxq : (Shell.ofNat ((Shell.ofNat ℓ : Shell m) * c).val : Shell q) ≠ 0 := by
                  rw [red_twist hmq]; exact Shell.Prime.mul_ne_zero hq hlq hcq
                rw [FRC.Cyclo.PrimePower.gauss_ppow hq hh rfl hm2 hz Hq hxq,
                  FRC.Cyclo.PrimePower.gauss_ppow hq hh rfl hm2 hz Hq hcq, red_twist hmN', ← rpow_mul g e (q * q)]
                have hu := red_unit hmN' hcc
                have hN'odd : N' % 2 = 1 := odd_of_mul_left ((Nat.mul_comm q N') ▸ hN' ▸ hNodd)
                have hN'm : N' < m := Nat.lt_of_le_of_lt (by
                  rw [hN']; exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul N').symm)
                    (Nat.mul_le_mul_right N' (Nat.le_trans (by decide) hq.1))) hNm
                have hN'B : N' ≤ B := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hN'm hB)
                have he' : e * (q * q) * N' = 4 * κ := by
                  rw [Nat.mul_assoc, Nat.mul_comm (q * q), ← hmN']; exact he
                have hN'l : N' % ℓ ≠ 0 := fun h0 => hml (dvd_mod hl0 hN'pos
                  (by rw [hmN']; exact mul_mod_self (q * q) N' hN'pos) h0)
                rw [odd_twist F hlp hlh B N' hN'B hN'odd he' hN'l _ _ hu, mix5]
                have key : ∀ X : Shell p, leg hl (Shell.ofNat N' : Shell ℓ) * qr ℓ N' * X
                    = leg hl (Shell.ofNat m : Shell ℓ) * qr ℓ m * X := fun X => by
                  rw [hmN', leg_nat_mul hlp hlh hN'l, leg_nat_mul hlp hlh hqmodl,
                    leg_sq hlp hlh (fun h0 => hqmodl (congrArg Shell.val h0)), Shell.mul_one,
                    qr_mul ℓ hN'odd (sq_odd hqodd), qr_mul ℓ hqodd hqodd, qr_sq ℓ hqodd, Shell.mul_one]
                exact key _

theorem mix6 (T A U X : Shell p) : T * (A * U * X) = A * U * (T * X) :=
  Shell.Frame.RE.sound (Shell.Frame.look [T, A, U, X]) (.mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3))) (.mul (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 3))) (by decide +kernel)

/-- For `d = 2^{a+2}`, `e d = 4κ`, odd `c` and odd `ℓ`,
`S_d(ℓc; g^e) = t8(ℓ)^a · u4(ℓ, (g^κ)^c) · S_d(c; g^e)`. -/
theorem two_twist (F : Shell.Frame p κ g) {ℓ : Nat} (hl : ℓ % 2 = 1) : ∀ (a : Nat) {d e : Nat} [Pos d],
    d = 4 * 2 ^ a → e * d = 4 * κ → ∀ c : Shell d, c.val % 2 = 1 →
    gsum (rpow g e) ((Shell.ofNat ℓ : Shell d) * c)
      = rpow (t8 ℓ) a * u4 ℓ (rpow (rpow g κ) c.val) * gsum (rpow g e) c
  | 0, d, e, _, hd, he, c, hc => by
    subst hd
    have he' : e = κ := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) ((Nat.mul_comm 4 e).trans he)
    subst he'
    exact base4_twist (rpow g e) (quarter_sq F) hl c hc
  | 1, d, e, _, hd, he, c, hc => by
    subst hd
    have hk : κ = e + e := (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      ((show 4 * (e + e) = e * (4 * 2 ^ 1) by rw [← Nat.two_mul, ← Nat.mul_assoc, Nat.mul_comm]).trans he)).symm
    subst hk
    have hr := quarter_sq F
    rw [rpow_add] at hr ⊢
    exact base8_twist (rpow g e) hr hl c hc
  | a + 2, d, e, _, hd, he, c, hc => by
    have hPL : Pos (2 * 2 ^ a) := ⟨Nat.mul_pos (by decide) (Nat.pos_pow_of_pos a (by decide))⟩
    have hPM : Pos (4 * 2 ^ a) := ⟨Nat.mul_pos (by decide) (Nat.pos_pow_of_pos a (by decide))⟩
    have hP2M : Pos (2 * (4 * 2 ^ a)) := ⟨Nat.mul_pos (by decide) hPM.pos⟩
    have hM : 4 * 2 ^ a = 2 * (2 * 2 ^ a) := show 2 * 2 * 2 ^ a = 2 * (2 * 2 ^ a) from Nat.mul_assoc 2 2 _
    have hm : d = 4 * (4 * 2 ^ a) := by
      rw [hd]; show 4 * (2 ^ a * 2 * 2) = 4 * (4 * 2 ^ a)
      rw [Nat.mul_assoc, Nat.mul_comm (2 ^ a)]
    have hm2 : d = 2 * (2 * (4 * 2 ^ a)) := by
      rw [hm]; show 2 * 2 * (4 * 2 ^ a) = 2 * (2 * (4 * 2 ^ a)); exact Nat.mul_assoc 2 2 _
    have hm' : d = (4 * 2 ^ a) * 4 := by rw [hm, Nat.mul_comm]
    have hz : rpow (rpow g e) d = 1 := by rw [← rpow_mul, he]; exact frame_one F
    have H4 : Root (rpow (rpow g e) (4 * 2 ^ a)) 4 := by
      rw [← rpow_mul]
      refine frame_root_div F ?_
      rw [Nat.mul_left_comm, ← hm]; exact he
    have hcx := odd_val_twist hm2 hl c hc
    rw [FRC.Cyclo.PrimePower.gauss_two (K := 2 ^ a) rfl hM hm hz H4 hcx,
      FRC.Cyclo.PrimePower.gauss_two (K := 2 ^ a) rfl hM hm hz H4 hc, red_twist hm', ← rpow_mul g e 4]
    have hc' : (Shell.ofNat c.val : Shell (4 * 2 ^ a)).val % 2 = 1 :=
      (FRC.Cyclo.GaussCRT.modmod1 hM c.val).trans hc
    have he' : e * 4 * (4 * 2 ^ a) = 4 * κ := by rw [Nat.mul_assoc, ← hm]; exact he
    rw [two_twist F hl a rfl he' (Shell.ofNat c.val) hc']
    have hw : rpow (rpow g κ) (4 * 2 ^ a) = 1 := by rw [rpow_mul, quarter_four F, one_rpow]
    have hmod : rpow (rpow g κ) (Shell.ofNat c.val : Shell (4 * 2 ^ a)).val = rpow (rpow g κ) c.val :=
      (rpow_mod hw c.val).symm
    have hpow : rpow (t8 ℓ : Shell p) (a + 2) = rpow (t8 ℓ) a := by
      rw [rpow_succ, rpow_succ, Shell.mul_assoc, t8_sq, Shell.mul_one]
    rw [hmod, mix6, hpow]

end shell

end FrameLaw
end Cyclo
end FRC
