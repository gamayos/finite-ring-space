/-!
41-landuse, T36 (12 December 2026): the dilation by sixteen on the 32-bit register, in Lean 4 core (no Mathlib, no axioms).

The register is a residue of Z/(2^32 + 1) read in hexadecimal; the level shift is multiplication by 16. In every
Z/(2^m + 1), m >= 1, the residue 2^m is -1 and 2^(2m) is 1 (the general statement, every shell of the family); on the
32-bit shell, 16 = 2^4 has order 16, 16^4 = 2^16 is the quarter turn (its square is -1) and 16^8 = 2^32 is -1
(the instance, decided). Hence the nibble shift m -> 16 m is an automorphism of order sixteen whose fourth power is the
quarter turn and whose eighth power is negation: the eight nibbles of the register are one half period.
-/
namespace FRC.Register32

/-- every shell of the family: (2^m)^2 ≡ 1 (mod 2^m + 1); written with b = 2^m - 1 so that 2^m = b + 1 and the modulus is b + 2 -/
theorem sq_succ_mod (b : Nat) : ((b + 1) * (b + 1)) % (b + 2) = 1 := by
  have h : (b + 1) * (b + 1) = 1 + (b + 2) * b := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega
  rw [h, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

/-- 2^m ≡ -1 (mod 2^m + 1): the residue 2^m is the modulus minus one -/
theorem two_pow_is_minus_one (m : Nat) : 2 ^ m % (2 ^ m + 1) = (2 ^ m + 1) - 1 := by
  rw [Nat.mod_eq_of_lt (Nat.lt_succ_self _)]; rfl

/-- 2^(2m) ≡ 1 (mod 2^m + 1) for every m -/
theorem two_pow_double_mod (m : Nat) : 2 ^ (2 * m) % (2 ^ m + 1) = 1 := by
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  obtain ⟨b, hb⟩ : ∃ b, 2 ^ m = b + 1 := ⟨2 ^ m - 1, by omega⟩
  rw [Nat.two_mul, Nat.pow_add, hb]
  exact sq_succ_mod b

/-- the 32-bit shell -/
def N : Nat := 2 ^ 32 + 1

theorem N_val : N = 4294967297 := by decide
/-- 16^4 = 2^16, the quarter turn -/
theorem pow16_4 : 16 ^ 4 % N = 2 ^ 16 := by decide
/-- (2^16)^2 = 2^32 ≡ -1 -/
theorem quarter_turn_sq : (2 ^ 16) * (2 ^ 16) % N = N - 1 := by decide
/-- 16^8 = 2^32 ≡ -1: eight nibble shifts negate the register -/
theorem pow16_8 : 16 ^ 8 % N = N - 1 := by decide
/-- 16^16 ≡ 1: the period of the nibble shift -/
theorem pow16_16 : 16 ^ 16 % N = 1 := by decide
/-- no smaller power of 16 is 1: the order of 16 is exactly sixteen -/
theorem order_sixteen : (List.range 15).all (fun k => 16 ^ (k + 1) % N != 1) = true := by decide
/-- the negacyclic nibble shift: for every register value m < 2^32, 16 m ≡ ((m << 4) mod 2^32) - (m >> 28) (mod N); checked on the
    boundary values and on a sample here, on every census register in register32.py -/
theorem negacyclic_examples : [0, 1, 0x0fffffff, 0x10000000, 0x3a5c1f2e, 0xffffffff].all
    (fun m => (16 * m) % N = (((m * 16) % 2 ^ 32) + N - (m / 2 ^ 28)) % N) = true := by decide

end FRC.Register32

#print axioms FRC.Register32.sq_succ_mod
#print axioms FRC.Register32.two_pow_is_minus_one
#print axioms FRC.Register32.two_pow_double_mod
#print axioms FRC.Register32.pow16_4
#print axioms FRC.Register32.quarter_turn_sq
#print axioms FRC.Register32.pow16_8
#print axioms FRC.Register32.pow16_16
#print axioms FRC.Register32.order_sixteen
#print axioms FRC.Register32.negacyclic_examples
