import FrcCore.Theme.Pair

/-!
# FrcCore.Theme.Sky — the sky of a Subject: the conjugate frame and the ratios of the rows (the subject theme's fourth
file; 38-s13, 21 December 2026)

The past cone of *The Light Cone of the Minimal Pair* (tree `38-s13-20260801`), read in a frame `(τ; 0, 1, g)` and in
its conjugate `(τ; 0, 1, g⁻¹)`. Moved from `Theme/Pair.lean` on 21 December 2026 within the core files' budget of 800
lines; the names stay in `FRC.Pair`.

* **38:P2** the class quotient `x ↦ x^κ` of a label is the same on every shell (`fold_class_rung_free`), and the ratio
  of the images of the rows `k` and `1` is `k^κ i^{k−1}` at every chronon (`past_cone_ratio`, `ratio_orientation`,
  `past_cone_ratio_orientation`);
* **38:B8** the conjugate frame on the sky: the echo node and its label, the conjugate label, the quarter-turn factor
  between the two frames, the window under the pairing, and the sign of the conjugate ratio (`echo_cell`, `echo_label`,
  `conjugate_label_retarded`, `conjugate_echo`, `quarter_factor`, `window_partner`, `conjugate_orientation`,
  `conjugate_orientation_sign`).

No axioms.
-/

namespace FRC.Pair

open FRC.Shell

section Sky
variable {p : Nat} [Pos p]

/-- 38:P2, 38:B8 (p38055, p38059) — **the class of a label is free of the rung**: the class quotient `x ↦ x^κ` of the fold gives the same
value on every shell, `(g^{4a} x)^κ = x^κ`, since `g^{4κ} = g^{p−1} = 1`. -/
theorem fold_class_rung_free {κ : Nat} {g : Shell p} (F : Frame p κ g) (a : Nat) (x : Shell p) :
    (g ^ (4 * a) * x) ^ κ = x ^ κ := by
  rw [Shell.mul_pow, ← Shell.pow_mul, Nat.mul_comm 4 a, FRC.Nat.mul_assoc, Nat.mul_comm a, Shell.pow_mul, ← F.n_eq,
    F.pow_n, Shell.one_pow, Shell.one_mul]

/-! ### The conjugate frame on the sky and the clock-free rows (report 20261221-1, T58 and T60)

The conjugate frame has the drive `h = g⁻¹` (`h * g = 1`). Its label at the node of cell `c` and lookback `k` is
`c · g^k · h^τ`, retarded by `k` steps of its own drive. The echo node of the same cell lies on the opposite route at
lookback `p − k`, and in the frame `g` its label is `c · g^{τ + k − 1}`. The two labels differ by `g^{1 − 2τ}`, written
here without a negative exponent as `Y · g^{2τ} = g · X`; on the images the factor is an odd power of `g^κ`, a
quarter-turn. -/

/-- 38:B8 (p38059) — **the cell of the echo node**: route `−1` at lookback `p − k` has the cell `−(p − k) = k`. -/
theorem echo_cell {k : Nat} (h0 : 0 < k) (ht : k < p) : -(ofNat (p - k) : Shell p) = ofNat k := by
  apply Shell.ext
  show (p - (p - k) % p) % p = k % p
  have hpt : p < k + p := by
    have h := Nat.add_lt_add_right h0 p
    rw [Nat.zero_add] at h; exact h
  have hlt : p - k < p := FRC.Nat.sub_lt_of_lt_add hpt (Nat.le_of_lt ht)
  rw [FRC.Nat.mod_eq_of_lt hlt, sub_sub_self' (Nat.le_of_lt ht)]

/-- `(k − 1) + (p − k) = p − 1` for `1 ≤ k ≤ p`. -/
theorem pred_add_sub {p k : Nat} (h1 : 1 ≤ k) (ht : k ≤ p) : k - 1 + (p - k) = p - 1 := by
  match k, h1, ht with
  | s + 1, _, ht' =>
    show s + 1 - 1 + (p - (s + 1)) = p - 1
    rw [FRC.Nat.add_sub_cancel s 1]
    have hr : p - (s + 1) + (s + 1) = p := FRC.Nat.sub_add_cancel ht'
    have e : p - 1 = p - (s + 1) + s := by
      conv => lhs; rw [← hr]
      exact FRC.Nat.add_sub_cancel (p - (s + 1) + s) 1
    rw [e, Nat.add_comm]

/-- 38:B8 (p38059) — **the echo label** in the frame `g`: the label `c · g^{τ + (k − 1)}` is retarded by the lookback
`p − k` to the state `c · g^τ`, since `(k − 1) + (p − k) = p − 1` and `g^{p−1} = 1`. -/
theorem echo_label {κ : Nat} {g : Shell p} (F : Frame p κ g) (c : Shell p) (τ k : Nat) (h1 : 1 ≤ k) (ht : k ≤ p) :
    c * g ^ (τ + (k - 1)) * g ^ (p - k) = c * g ^ τ := by
  rw [mul_assoc, ← pow_add, Nat.add_assoc, pred_add_sub h1 ht, pow_add, F.pow_n, mul_one]

/-- `g^k · h^k = 1` when `h * g = 1`. -/
theorem pow_mul_pow_inv {g h : Shell p} (hh : h * g = 1) (k : Nat) : g ^ k * h ^ k = 1 := by
  rw [← Shell.mul_pow, mul_comm, hh, one_pow]

/-- 38:B8 (p38059) — **the conjugate label is retarded in the conjugate frame**: with `h * g = 1`, the label
`c · g^k · h^τ` is carried by `k` steps of the drive `h` to the state `c · h^τ`. -/
theorem conjugate_label_retarded {g h : Shell p} (hh : h * g = 1) (c : Shell p) (τ k : Nat) :
    c * g ^ k * h ^ τ * h ^ k = c * h ^ τ := by
  rw [mul_assoc, mul_assoc, mul_comm (h ^ τ) (h ^ k), ← mul_assoc (g ^ k), pow_mul_pow_inv hh, one_mul]

/-- 38:B8 (p38059) — **the conjugate frame on the sky**: the conjugate label `Y = c · g^k · h^τ` and the echo label
`X = c · g^{τ + (k − 1)}` satisfy `Y · g^{2τ} = g · X`, so `Y = g^{1 − 2τ} X`, with a factor free of `c` and `k`. -/
theorem conjugate_echo {g h : Shell p} (hh : h * g = 1) (c : Shell p) (τ k : Nat) (h1 : 1 ≤ k) :
    c * g ^ k * h ^ τ * g ^ (2 * τ) = g * (c * g ^ (τ + (k - 1))) := by
  have e1 : h ^ τ * g ^ (2 * τ) = g ^ τ := by
    rw [Nat.two_mul, pow_add, ← mul_assoc, mul_comm (h ^ τ), pow_mul_pow_inv hh, one_mul]
  have e2 : τ + (k - 1) + 1 = k + τ := by
    match k, h1 with
    | s + 1, _ =>
      show τ + (s + 1 - 1) + 1 = s + 1 + τ
      rw [FRC.Nat.add_sub_cancel s 1, Nat.add_assoc, Nat.add_comm τ (s + 1)]
  rw [mul_assoc (c * g ^ k), e1, mul_assoc, ← pow_add, mul_left_comm, mul_comm g, ← pow_succ, e2]

/-- 38:B8 (p38059) — **the factor on the images is a quarter-turn**: every odd power of `g^κ` squares to `−1`. -/
theorem quarter_factor {κ : Nat} {g : Shell p} (F : Frame p κ g) (m : Nat) : ((g ^ κ) ^ (2 * m + 1)) ^ 2 = -1 := by
  have e : κ * ((2 * m + 1) * 2) = 2 * κ * (2 * m + 1) := by
    rw [Nat.mul_comm (2 * m + 1) 2, ← FRC.Nat.mul_assoc, Nat.mul_comm κ 2]
  rw [← pow_mul, ← pow_mul, e, pow_mul, (spinor_half F).1, pow_succ, pow_mul, pow_two, neg_mul_neg, one_mul, one_pow,
    one_mul]

/-- 38:B8 (p38059) — **the exchange leaves the window**: if `m + k = p` with `4 ≤ p` and `k² < p` (a row of the window),
then the partner row `m = p − k` has `m² > p`, outside the window. -/
theorem window_partner {p k m : Nat} (hm : m + k = p) (h4 : 4 ≤ p) (hk : k * k < p) : p < m * m := by
  have hkm : k < m := by
    match k, hk, hm with
    | 0, _, hm' =>
      rw [Nat.add_zero] at hm'; rw [hm']; exact Nat.lt_of_lt_of_le (by decide) h4
    | 1, _, hm' =>
      rw [← hm'] at h4
      exact Nat.lt_of_lt_of_le (by decide : 1 < 3) (Nat.le_of_succ_le_succ h4)
    | j + 2, hk', hm' =>
      have h1 : (j + 2) + (j + 2) ≤ (j + 2) * (j + 2) := by
        rw [← Nat.mul_two]; exact Nat.mul_le_mul_left (j + 2) (Nat.le_add_left 2 j)
      have h2 : (j + 2) + (j + 2) < m + (j + 2) := by rw [hm']; exact Nat.lt_of_le_of_lt h1 hk'
      exact Nat.lt_of_add_lt_add_right h2
  have hpm : p < m + m := by rw [← hm]; exact Nat.add_lt_add_left hkm m
  have hm2 : 2 ≤ m := by
    match m, hpm with
    | 0, h => exact absurd (Nat.lt_of_le_of_lt h4 h) (by decide)
    | 1, h => exact absurd (Nat.lt_of_le_of_lt h4 h) (by decide)
    | n + 2, _ => exact Nat.le_add_left 2 n
  calc p < m + m := hpm
    _ = m * 2 := (Nat.mul_two m).symm
    _ ≤ m * m := Nat.mul_le_mul_left m hm2

/-- 38:P2 (p38055) — **the clock-free ratio of two rows**: if `X` is retarded by `k` steps to `k · g^τ` and `Y` by one
step to `g^τ`, then `X · g^{k−1} = k · Y`, so the images satisfy `X^κ (g^{k−1})^κ = k^κ Y^κ`: the ratio of the images
of the rows `k` and `1` is `(k g^{1−k})^κ`, with no `τ`. -/
theorem past_cone_ratio {g h : Shell p} (hh : h * g = 1) {X Y : Shell p} (k τ κ : Nat) (hk : 1 ≤ k)
    (hX : X * g ^ k = ofNat k * g ^ τ) (hY : Y * g = g ^ τ) :
    X ^ κ * (g ^ (k - 1)) ^ κ = (ofNat k : Shell p) ^ κ * Y ^ κ := by
  have e : X * g ^ (k - 1) = ofNat k * Y := by
    match k, hk with
    | s + 1, _ =>
      show X * g ^ (s + 1 - 1) = ofNat (s + 1) * Y
      rw [FRC.Nat.add_sub_cancel s 1]
      calc X * g ^ s = X * g ^ s * (g * h) := by rw [mul_comm g h, hh, mul_one]
        _ = X * g ^ (s + 1) * h := by rw [pow_succ, ← mul_assoc, mul_assoc X]
        _ = ofNat (s + 1) * (Y * g) * h := by rw [hX, hY]
        _ = ofNat (s + 1) * Y := by rw [mul_assoc, mul_assoc, mul_comm g h, hh, mul_one]
  rw [← Shell.mul_pow, e, Shell.mul_pow]

/-! ### The ratios of the rows read the orientation (report 20261221-2, T68 and T69)

With `i = g^{−κ}`, written `g^κ · i = 1`, the ratio of the images of the rows `k` and `1` is `k^κ i^{k−1}`: it depends on
the frame only through its orientation. The conjugate frame has the orientation `g^κ = −i`, so its ratios carry the
sign `(−1)^{k−1}`. -/

/-- 38:P2 (p38055) — **the rung factor of a ratio is a power of the orientation**: if `g^κ · i = 1` then
`(g^{k−1})^κ · i^{k−1} = 1`, that is `(g^{1−k})^κ = i^{k−1}`. -/
theorem ratio_orientation {κ k : Nat} {g i : Shell p} (hi : g ^ κ * i = 1) : (g ^ (k - 1)) ^ κ * i ^ (k - 1) = 1 := by
  rw [Shell.pow_mul_comm, ← Shell.mul_pow, hi, one_pow]

/-- 38:P2, 38:B8 (p38055, p38059) — **the ratio of two rows reads the orientation**: with `X` retarded by `k` steps to `k · g^τ`, `Y` by
one step to `g^τ`, and `g^κ · i = 1`, the images satisfy `X^κ = k^κ · i^{k−1} · Y^κ`. -/
theorem past_cone_ratio_orientation {g h i : Shell p} (hh : h * g = 1) {X Y : Shell p} (k τ κ : Nat) (hk : 1 ≤ k)
    (hi : g ^ κ * i = 1) (hX : X * g ^ k = ofNat k * g ^ τ) (hY : Y * g = g ^ τ) :
    X ^ κ = (ofNat k : Shell p) ^ κ * i ^ (k - 1) * Y ^ κ := by
  have e := past_cone_ratio hh k τ κ hk hX hY
  calc X ^ κ = X ^ κ * ((g ^ (k - 1)) ^ κ * i ^ (k - 1)) := by rw [ratio_orientation hi, mul_one]
    _ = X ^ κ * (g ^ (k - 1)) ^ κ * i ^ (k - 1) := by rw [mul_assoc]
    _ = (ofNat k : Shell p) ^ κ * Y ^ κ * i ^ (k - 1) := by rw [e]
    _ = (ofNat k : Shell p) ^ κ * i ^ (k - 1) * Y ^ κ := by rw [mul_assoc, mul_comm (Y ^ κ), ← mul_assoc]

/-- 38:B8 (p38059) — **the orientation of the conjugate frame**: if `g^κ · i = 1` and `i² = −1`, then `g^κ = −i`, the
orientation of the drive `g⁻¹` (whose `κ`-th power times `g^κ` is `1`). -/
theorem conjugate_orientation {κ : Nat} {g i : Shell p} (hi : g ^ κ * i = 1) (hii : i * i = -1) : g ^ κ = -i := by
  have h1 : i * -i = 1 := by rw [← mul_neg, hii, neg_neg]
  calc g ^ κ = g ^ κ * (i * -i) := by rw [h1, mul_one]
    _ = g ^ κ * i * -i := by rw [mul_assoc]
    _ = -i := by rw [hi, one_mul]

/-- 38:B8 (p38059) — **the sign of the conjugate ratios**: `(−i)^n = (−1)^n · i^n`, so the ratio `k^κ (−i)^{k−1}` of
the conjugate frame is `(−1)^{k−1}` times the ratio `k^κ i^{k−1}` of the frame. -/
theorem conjugate_orientation_sign (i : Shell p) (n : Nat) : (-i) ^ n = (-1) ^ n * i ^ n := by
  rw [← neg_one_mul i, Shell.mul_pow]

end Sky

end FRC.Pair
