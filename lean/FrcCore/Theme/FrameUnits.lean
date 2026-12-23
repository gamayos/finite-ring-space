import FrcCore.Theme.FrameTwist

/-!
# The frame law of the sign: law (b)

The Chinese remainder certificate for a power of two and an odd cofactor, the twist law for a prime unit, law (b) for a
prime unit and for every unit, and the factorisation of every unit into odd primes not dividing `κ` (row 42:C16).
No axioms.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FRC
namespace Cyclo
namespace FrameLaw

open FRC.Cyclo.Prod FRC.Cyclo.GaussLemma FRC.Cyclo.PrimeTwist

section shell
variable {p : Nat} [Pos p]
variable {κ : Nat} {g : Shell p}

/-! ### Assembly of law (b) for a prime unit -/

theorem half_dvd {y z : Nat} (hz : 0 < z) (h : (2 * y) % (2 * z) = 0) : y % z = 0 :=
  match FRC.Nat.mod_spec (2 * z) (Nat.mul_pos (by decide) hz) (2 * y) with
  | ⟨u, hu⟩ => by
    rw [h, Nat.add_zero, Nat.mul_assoc] at hu
    rw [Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hu]
    exact mul_mod_self u z hz

theorem pow2_dvd {mo : Nat} (hmo : mo % 2 = 1) : ∀ k j, (mo * j) % 2 ^ k = 0 → j % 2 ^ k = 0
  | 0, j, _ => Nat.mod_one j
  | k + 1, j, h => by
    have h2 : (mo * j) % 2 = 0 := dvd_mod (by decide) (Nat.pos_pow_of_pos (k + 1) (by decide)) h
      (show 2 ^ k * 2 % 2 = 0 by rw [Nat.mul_comm]; exact mul_mod_self _ 2 (by decide))
    match FRC.Nat.prime_mul_mod (by decide : FRC.Nat.isPrime 2) h2 with
    | Or.inl h0 => rw [h0] at hmo; exact absurd hmo (by decide)
    | Or.inr hj =>
      match FRC.Nat.mod_spec 2 (by decide) j with
      | ⟨j', hj'⟩ =>
        rw [hj, Nat.add_zero] at hj'
        have h' : (2 * (mo * j')) % (2 * 2 ^ k) = 0 := by
          rw [Nat.mul_left_comm, ← hj', Nat.mul_comm 2 (2 ^ k)]; exact h
        have ih := pow2_dvd hmo k j' (half_dvd (Nat.pos_pow_of_pos k (by decide)) h')
        match FRC.Nat.mod_spec (2 ^ k) (Nat.pos_pow_of_pos k (by decide)) j' with
        | ⟨v, hv⟩ =>
          rw [ih, Nat.add_zero] at hv
          rw [hj', hv, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k)]
          exact mul_mod_self v (2 ^ k * 2) (Nat.mul_pos (Nat.pos_pow_of_pos k (by decide)) (by decide))

/-- The Chinese remainder certificate for a power of two and an odd cofactor. -/
theorem crt_two {k mo : Nat} (hk : 2 ≤ 2 ^ k) (hmo : mo % 2 = 1) (X : Nat)
    (h1 : X % 2 ^ k = 1 % 2 ^ k) (h2 : X % mo = 1 % mo) : X % (2 ^ k * mo) = 1 % (2 ^ k * mo) := by
  have hmo0 : 0 < mo := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hmo; exact absurd hmo (by decide))
  have hd0 : 0 < 2 ^ k := Nat.lt_of_lt_of_le (by decide) hk
  match FRC.Nat.mod_spec mo hmo0 X with
  | ⟨j, hj⟩ =>
    rw [h2] at hj
    match Nat.lt_or_ge 1 mo with
    | Or.inr hle =>
      have hm1 : mo = 1 := Nat.le_antisymm hle hmo0
      subst hm1
      rw [Nat.mul_one]; exact h1
    | Or.inl hlt =>
      rw [FRC.Nat.mod_eq_of_lt hlt] at hj
      have hq1 : 1 % 2 ^ k = 1 := FRC.Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) hk)
      have hr : (mo * j) % 2 ^ k = 0 := by
        have e0 : (mo * j % 2 ^ k + 1 % 2 ^ k) % 2 ^ k = 1 % 2 ^ k := by
          rw [← FRC.Nat.add_mod (mo * j) 1 _ hd0, ← hj]; exact h1
        have e : (mo * j % 2 ^ k + 1) % 2 ^ k = 1 := by rw [hq1] at e0; exact e0
        have hlt' : mo * j % 2 ^ k < 2 ^ k := Nat.mod_lt _ hd0
        match Nat.lt_or_ge (mo * j % 2 ^ k + 1) (2 ^ k) with
        | Or.inl hl =>
          rw [FRC.Nat.mod_eq_of_lt hl] at e
          exact Nat.add_right_cancel (e.trans (Nat.zero_add 1).symm)
        | Or.inr hg =>
          have eq : mo * j % 2 ^ k + 1 = 2 ^ k := Nat.le_antisymm hlt' hg
          rw [eq, FRC.Nat.mod_self _ hd0] at e
          exact absurd e (by decide)
      have hj2 := pow2_dvd hmo k j hr
      match FRC.Nat.mod_spec (2 ^ k) hd0 j with
      | ⟨i, hi⟩ =>
        rw [hj2, Nat.add_zero] at hi
        have hX : X = 2 ^ k * mo * i + 1 := by rw [hj, hi, ← Nat.mul_assoc, Nat.mul_comm mo (2 ^ k)]
        rw [hX, FRC.Nat.add_mul_mod_self_left 1 i _ (Nat.mul_pos hd0 hmo0)]

/-- A power of two and an odd number have no common divisor `e ≥ 2`. -/
theorem two_odd_coprime {k mo e : Nat} (hmo : mo % 2 = 1) (h2 : 2 ≤ e) (hd : (2 ^ k) % e = 0)
    (hm : mo % e = 0) : False :=
  match FRC.Cyclo.GaussCRT.prime_factor e e (Nat.le_refl e) h2 with
  | ⟨r, _, hr, her⟩ => by
    have he0 : 0 < e := Nat.lt_of_lt_of_le (by decide) h2
    have hr0 : 0 < r := Nat.lt_of_lt_of_le (by decide) hr.1
    have hr2 := pow2_prime hr k (dvd_mod hr0 he0 hd her)
    have hmr := dvd_mod hr0 he0 hm her
    rw [hr2, hmo] at hmr
    exact absurd hmr (by decide)

theorem leg_pow2 {ℓ hl : Nat} [Pos ℓ] (hlp : FRC.Nat.isPrime ℓ) (hlh : ℓ = hl + hl + 1) (hlo : ℓ % 2 = 1) :
    ∀ a, (leg hl (Shell.ofNat (2 ^ a) : Shell ℓ) : Shell p) = rpow (leg hl (Shell.ofNat 2 : Shell ℓ)) a
  | 0 => leg_one hlp
  | a + 1 => by
    have ha : 2 ^ a % ℓ ≠ 0 := fun h0 => by
      rw [pow2_prime hlp a h0] at hlo; exact absurd hlo (by decide)
    rw [show 2 ^ (a + 1) = 2 ^ a * 2 from rfl, leg_nat_mul hlp hlh ha, leg_pow2 hlp hlh hlo a, rpow_succ]

theorem u4_qr (w : Shell p) (hw : w * w = -1) (ℓ : Nat) {mo : Nat} (hmo : mo % 2 = 1) :
    u4 ℓ (rpow w mo) * qr ℓ mo = u4 ℓ w := by
  unfold u4 qr
  exact if hc : ℓ % 4 = 1 then by rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc, Shell.one_mul]
    else by
      rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc]
      have e : rpow w mo = sgn4 mo * w := by
        have := pow_twist w hw (c := 1) (q := mo) (by decide) hmo
        rw [Nat.one_mul, rpow_one] at this; exact this
      rw [e, ← Shell.neg_mul, Shell.mul_assoc, Shell.mul_comm w, ← Shell.mul_assoc, sgn4_sq hmo, Shell.one_mul]

/-- For a prime `ℓ ∤ 4κ`, `S(g^ℓ) = (κ/ℓ) · u4(ℓ, g^κ) · S(g)`, with `u4(ℓ, g^κ) = 1` for `ℓ ≡ 1`
and `−g^κ` for `ℓ ≡ 3 (mod 4)`. -/
theorem law_b_twist (F : Shell.Frame p κ g) {ℓ hl : Nat} [Pos ℓ] (hlp : FRC.Nat.isPrime ℓ) (hlh : ℓ = hl + hl + 1)
    (hκl : κ % ℓ ≠ 0) {m : Nat} [Pos m] (hm : m = 4 * κ) :
    gsum (rpow g ℓ) (1 : Shell m) = leg hl (Shell.ofNat κ : Shell ℓ) * u4 ℓ (rpow g κ) * gsum g (1 : Shell m) := by
  have hlo : ℓ % 2 = 1 := by rw [hlh, ← Nat.two_mul]; exact FRC.Nat.add_mul_mod_self_left 1 hl 2 (by decide)
  have hl0 : 0 < ℓ := Pos.pos
  match two_split κ κ (Nat.le_refl κ) F.cap_pos with
  | ⟨a, mo, hκ, hmo⟩ =>
    have hmo0 : 0 < mo := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hmo; exact absurd hmo (by decide))
    have _ : Pos mo := ⟨hmo0⟩
    have hd0 : 0 < 4 * 2 ^ a := Nat.mul_pos (by decide) (Nat.pos_pow_of_pos a (by decide))
    have _ : Pos (4 * 2 ^ a) := ⟨hd0⟩
    have _ : Pos (2 * 2 ^ a) := ⟨Nat.mul_pos (by decide) (Nat.pos_pow_of_pos a (by decide))⟩
    have hd2 : 4 * 2 ^ a = 2 ^ (a + 2) := by show 4 * 2 ^ a = 2 ^ a * 2 * 2; rw [Nat.mul_assoc, Nat.mul_comm]
    have hdd : 4 * 2 ^ a = 2 * (2 * 2 ^ a) := show 2 * 2 * 2 ^ a = 2 * (2 * 2 ^ a) from Nat.mul_assoc 2 2 _
    have hn : m = (4 * 2 ^ a) * mo := by rw [hm, hκ, Nat.mul_assoc]
    have hn' : m = mo * (4 * 2 ^ a) := hn.trans (Nat.mul_comm _ _)
    have hz : rpow g m = 1 := by rw [hm]; exact frame_one F
    have h1 : (1 : Shell m).val = 1 := FRC.Nat.mod_eq_of_lt (by
      rw [hm]; exact Nat.lt_of_lt_of_le (by decide) (Nat.mul_le_mul_left 4 F.cap_pos))
    have hS : gsum (rpow g ℓ) (1 : Shell m) = gsum g ((Shell.ofNat ℓ : Shell m) * 1) := by
      rw [rpow_mod hz ℓ]; exact FRC.Cyclo.FrameSign.gsum_pow hz (Shell.ofNat ℓ) 1
    rw [hS]
    have hk2 : 2 ≤ 2 ^ (a + 2) := by rw [← hd2]; exact Nat.le_trans (by decide) (Nat.mul_le_mul_left 4 (Nat.pos_pow_of_pos a (by decide)))
    match FRC.Cyclo.GaussCRT.coprime_unit hd0 (c := mo) (fun e h2 hd hm' =>
          two_odd_coprime (k := a + 2) hmo h2 (by rw [← hd2]; exact hd) hm'),
        FRC.Cyclo.GaussCRT.coprime_unit hmo0 (c := 4 * 2 ^ a) (fun e h2 hm' hd =>
          two_odd_coprime (k := a + 2) hmo h2 (by rw [← hd2]; exact hd) hm') with
    | ⟨t, _, ht⟩, ⟨s, _, hs⟩ =>
      have ht' : (Shell.ofNat (mo * t) : Shell (4 * 2 ^ a)) = 1 := Shell.ext ht
      have hs' : (Shell.ofNat ((4 * 2 ^ a) * s) : Shell mo) = 1 := Shell.ext hs
      have ht2 : (mo * t) % 2 ^ (a + 2) = 1 % 2 ^ (a + 2) := hd2 ▸ ht
      have hs2 : (2 ^ (a + 2) * s) % mo = 1 % mo := hd2 ▸ hs
      have hb : (Shell.ofNat (mo * t + (4 * 2 ^ a) * s) : Shell m) = 1 := Shell.ext (by
        show (mo * t + 4 * 2 ^ a * s) % m = 1 % m
        rw [hn, hd2]
        refine crt_two hk2 hmo _ ?_ ?_
        · rw [Nat.add_comm, FRC.Nat.add_mul_mod_self_left _ s _ (Nat.lt_of_lt_of_le (by decide) hk2)]; exact ht2
        · rw [FRC.Nat.add_mul_mod_self_left _ t mo hmo0]; exact hs2)
      rw [FRC.Cyclo.GaussCRT.gauss_crt hn ht' hs' hb hz ((Shell.ofNat ℓ : Shell m) * 1),
        FRC.Cyclo.GaussCRT.gauss_crt hn ht' hs' hb hz 1, red_twist_t hn, red_twist_t hn']
      have hcd : (Shell.ofNat ((1 : Shell m).val * mo) : Shell (4 * 2 ^ a)).val % 2 = 1 := by
        show (1 : Shell m).val * mo % (4 * 2 ^ a) % 2 = 1
        rw [h1, Nat.one_mul, FRC.Cyclo.GaussCRT.modmod1 hdd]; exact hmo
      have he2 : mo * (4 * 2 ^ a) = 4 * κ := hn'.symm.trans hm
      rw [two_twist F hlo a rfl he2 _ hcd]
      have hc2 : (Shell.ofNat ((1 : Shell m).val * (4 * 2 ^ a)) : Shell mo) * Shell.ofNat s = 1 := by
        rw [← red_val, h1, Nat.one_mul]; exact hs'
      have he3 : (4 * 2 ^ a) * mo = 4 * κ := hn.symm.trans hm
      have hmol : mo % ℓ ≠ 0 := fun h0 => hκl (dvd_mod hl0 hmo0
        (by rw [hκ, Nat.mul_comm]; exact mul_mod_self (2 ^ a) mo hmo0) h0)
      rw [odd_twist F hlp hlh mo mo (Nat.le_refl mo) hmo he3 hmol _ _ hc2]
      have hw : rpow (rpow g κ) (4 * 2 ^ a) = 1 := by rw [rpow_mul, quarter_four F, one_rpow]
      have hcv : rpow (rpow g κ) (Shell.ofNat ((1 : Shell m).val * mo) : Shell (4 * 2 ^ a)).val
          = rpow (rpow g κ) mo := by
        show rpow _ ((1 : Shell m).val * mo % (4 * 2 ^ a)) = _
        rw [← rpow_mod hw, h1, Nat.one_mul]
      rw [hcv, mix4, u4_qr (rpow g κ) (quarter_sq F) ℓ hmo]
      have h2a : 2 ^ a % ℓ ≠ 0 := fun h0 => by
        rw [pow2_prime hlp a h0] at hlo; exact absurd hlo (by decide)
      have hleg : (leg hl (Shell.ofNat κ : Shell ℓ) : Shell p) = rpow (t8 ℓ) a * leg hl (Shell.ofNat mo : Shell ℓ) := by
        rw [hκ, leg_nat_mul hlp hlh h2a mo, leg_pow2 hlp hlh hlo a, t8_leg hlp hlh]
      rw [hleg]

theorem one_add_ne (F : Shell.Frame p κ g) {w : Shell p} (hw : w * w = -1) {u : Shell p} (hu : u * u = 1)
    (h : 1 + u * w = 0) : False := by
  have e : u * w = -1 := Shell.neg_unique (a := (1 : Shell p)) h (Shell.add_neg 1)
  have e2 : u * w * (u * w) = 1 := by rw [e, Shell.neg_mul_neg, Shell.one_mul]
  rw [Shell.mul_mul_mul_comm, hu, hw, Shell.one_mul] at e2
  have h2 : (1 : Shell p) + 1 = 0 := by
    conv => lhs; arg 1; rw [← e2]
    exact Shell.neg_add 1
  exact F.two_ne_zero (by rw [Shell.Frame.two_eq_one_add_one]; exact h2)

/-- If `S(g) = ε(1 + i(g))` and `S(g^ℓ) = ε'(1 + i(g^ℓ))`, then
`ε' = ε · χ₄(ℓ) · (κ/ℓ)`, with `χ₄(ℓ) = sgn4 ℓ` and `(κ/ℓ)` the Legendre symbol by Euler's criterion. -/
theorem law_b_prime (F : Shell.Frame p κ g) {ℓ hl : Nat} [Pos ℓ] (hlp : FRC.Nat.isPrime ℓ) (hlh : ℓ = hl + hl + 1)
    (hκl : κ % ℓ ≠ 0) {m : Nat} [Pos m] (hm : m = 4 * κ) {ε ε' : Shell p}
    (h1 : gsum g (1 : Shell m) = ε * (1 + Shell.Frame.quarterTurn g κ))
    (h2 : gsum (g ^ ℓ) (1 : Shell m) = ε' * (1 + Shell.Frame.quarterTurn (g ^ ℓ) κ)) :
    ε' = ε * sgn4 ℓ * leg hl (Shell.ofNat κ : Shell ℓ) := by
  have hlo : ℓ % 2 = 1 := by rw [hlh, ← Nat.two_mul]; exact FRC.Nat.add_mul_mod_self_left 1 hl 2 (by decide)
  have key := law_b_twist F hlp hlh hκl hm
  rw [← rpow_eq] at h2
  rw [h2, h1] at key
  unfold Shell.Frame.quarterTurn at key
  have hpow : (rpow g ℓ) ^ κ = sgn4 ℓ * rpow g κ := by
    have t := pow_twist (rpow g κ) (quarter_sq F) (c := 1) (q := ℓ) (by decide) hlo
    rw [Nat.one_mul, rpow_one, ← rpow_mul, Nat.mul_comm, rpow_mul] at t
    rw [← rpow_eq]; exact t
  rw [hpow, ← rpow_eq] at key
  have hw := quarter_sq F
  generalize rpow g κ = w at key hw
  generalize (leg hl (Shell.ofNat κ : Shell ℓ) : Shell p) = L at key ⊢
  unfold sgn4 u4 at key
  unfold sgn4
  exact match mod4_of_odd hlo with
    | Or.inl h => by
      rw [h] at key ⊢
      have key : ε' * (1 + -(1 * w)) = L * 1 * (ε * (1 + -w)) := key
      show ε' = ε * 1 * L
      have hne : (1 : Shell p) + -1 * w ≠ 0 := fun h0 =>
        one_add_ne F hw (by rw [Shell.neg_mul_neg, Shell.one_mul]) h0
      have e : (1 + -1 * w) * ε' = (1 + -1 * w) * (ε * 1 * L) := by
        have l1 : (1 + -1 * w) * ε' = ε' * (1 + -(1 * w)) := Shell.Frame.RE.sound (Shell.Frame.look [w, ε']) (.mul (.add .one (.mul (.neg .one) (.var 0))) (.var 1)) (.mul (.var 1) (.add .one (.neg (.mul .one (.var 0))))) (by decide +kernel)
        have l2 : L * 1 * (ε * (1 + -w)) = (1 + -1 * w) * (ε * 1 * L) := Shell.Frame.RE.sound (Shell.Frame.look [w, L, ε]) (.mul (.mul (.var 1) .one) (.mul (.var 2) (.add .one (.neg (.var 0))))) (.mul (.add .one (.mul (.neg .one) (.var 0))) (.mul (.mul (.var 2) .one) (.var 1))) (by decide +kernel)
        rw [l1, key, l2]
      exact F.mul_left_cancel hne e
    | Or.inr h => by
      rw [h] at key ⊢
      have key : ε' * (1 + -(-1 * w)) = L * -w * (ε * (1 + -w)) := key
      show ε' = ε * -1 * L
      have hne : (1 : Shell p) + 1 * w ≠ 0 := fun h0 => one_add_ne F hw (Shell.one_mul 1) h0
      have e : (1 + 1 * w) * ε' = (1 + 1 * w) * (ε * -1 * L) := by
        have l1 : (1 + 1 * w) * ε' = ε' * (1 + -(-1 * w)) := Shell.Frame.RE.sound (Shell.Frame.look [w, ε']) (.mul (.add .one (.mul .one (.var 0))) (.var 1)) (.mul (.var 1) (.add .one (.neg (.mul (.neg .one) (.var 0))))) (by decide +kernel)
        have l2 : L * -w * (ε * (1 + -w)) = (1 + 1 * w) * (ε * -1 * L) + (w * w + 1) * (ε * L) :=
          Shell.Frame.RE.sound (Shell.Frame.look [w, L, ε]) (.mul (.mul (.var 1) (.neg (.var 0))) (.mul (.var 2) (.add .one (.neg (.var 0))))) (.add (.mul (.add .one (.mul .one (.var 0))) (.mul (.mul (.var 2) (.neg .one)) (.var 1))) (.mul (.add (.mul (.var 0) (.var 0)) .one) (.mul (.var 2) (.var 1)))) (by decide +kernel)
        rw [l1, key, l2, hw, Shell.neg_add, Shell.zero_mul, Shell.add_zero]
      exact F.mul_left_cancel hne e

/-! ### Law (b) for every unit -/

/-- A power `G^ℓ` of a frame by an odd prime `ℓ ∤ κ` is a frame. -/
theorem frame_pow_prime (F : Shell.Frame p κ g) {ℓ : Nat} (hlp : FRC.Nat.isPrime ℓ) (hlo : ℓ % 2 = 1)
    (hκl : κ % ℓ ≠ 0) : Shell.Frame p κ (g ^ ℓ) where
  cap := F.cap
  cap_pos := F.cap_pos
  prim := by
    have h4 : 0 < 4 * κ := Nat.mul_pos (by decide) F.cap_pos
    match FRC.Cyclo.GaussCRT.coprime_unit h4 (c := ℓ) (fun d h2 hd hl => by
        rw [prime_div_eq hlp h2 hl] at hd
        match FRC.Nat.prime_mul_mod hlp hd with
        | Or.inl h0 =>
          have := pow2_prime hlp 2 h0
          rw [this] at hlo; exact absurd hlo (by decide)
        | Or.inr h0 => exact hκl h0) with
    | ⟨u', _, hu⟩ =>
      refine ⟨by rw [← Shell.pow_mul, Nat.mul_comm, Shell.pow_mul, F.prim.1, Shell.one_pow], fun k hk hk0 h1 => ?_⟩
      apply F.prim.2 k hk hk0
      match FRC.Nat.mod_spec (4 * κ) h4 (ℓ * u') with
      | ⟨r, hr⟩ =>
        have hq1 : 1 % (4 * κ) = 1 := FRC.Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) (Nat.mul_le_mul_left 4 F.cap_pos))
        rw [hu, hq1] at hr
        have hn : g ^ (4 * κ) = 1 := by rw [← F.n_eq]; exact F.prim.1
        have e : g ^ (k * (ℓ * u')) = g ^ k := by
          rw [hr, Nat.left_distrib, Shell.pow_add, Nat.mul_left_comm, Shell.pow_mul, hn, Shell.one_pow,
            Shell.one_mul, Nat.mul_one]
        rw [← e, ← Nat.mul_assoc, Nat.mul_comm k ℓ, Shell.pow_mul, Shell.pow_mul, h1, Shell.one_pow]

/-- 42:C16 — law (a): on every frame `g` of `p = 4κ + 1`, `S(g) = ε(1 + i)` with `ε² = 1`, where `i = g^{−κ}` is
the quarter-turn. -/
theorem sign_exists (F : Shell.Frame p κ g) {m : Nat} [Pos m] (hm : m = 4 * κ) :
    ∃ ε : Shell p, ε * ε = 1 ∧ gsum g (1 : Shell m) = ε * (1 + Shell.Frame.quarterTurn g κ) := by
  have ha := law_a F hm
  have hi := F.quarter_turn_sq
  generalize gsum g (1 : Shell m) = S at ha ⊢
  generalize Shell.Frame.quarterTurn g κ = i at ha hi ⊢
  have key : (S + -(1 + i)) * (S + (1 + i)) = S * S + -((1 + 1) * i) + -(i * i + 1) :=
    Shell.Frame.RE.sound (Shell.Frame.look [S, i]) (.mul (.add (.var 0) (.neg (.add .one (.var 1)))) (.add (.var 0) (.add .one (.var 1)))) (.add (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.add .one .one) (.var 1)))) (.neg (.add (.mul (.var 1) (.var 1)) .one))) (by decide +kernel)
  rw [ha, hi, Shell.neg_add, Shell.add_neg, Shell.neg_zero, Shell.add_zero] at key
  exact match F.mul_eq_zero key with
    | Or.inl h => ⟨1, Shell.one_mul 1, by rw [Shell.one_mul]; exact CR.eq_of_sub_eq_zero h⟩
    | Or.inr h => ⟨-1, by rw [Shell.neg_mul_neg, Shell.one_mul], by
        have e : S = -(1 + i) := Shell.neg_unique (a := 1 + i) ((Shell.add_comm _ _).trans h) (Shell.add_neg _)
        rw [e, Shell.neg_one_mul]⟩

def prodl : List Nat → Nat
  | [] => 1
  | h :: l => (h + h + 1) * prodl l

def okList (κ : Nat) : List Nat → Prop
  | [] => True
  | h :: l => (FRC.Nat.isPrime (h + h + 1) ∧ κ % (h + h + 1) ≠ 0) ∧ okList κ l

/-- The Jacobi symbol `(κ/u)` through a factorisation `u = Π (2h + 1)`. -/
def jacl (κ : Nat) : List Nat → Shell p
  | [] => 1
  | h :: l => (leg h (Shell.ofNat κ : Shell (h + h + 1)) : Shell p) * jacl κ l

theorem prodl_odd : ∀ l : List Nat, prodl l % 2 = 1
  | [] => rfl
  | h :: l => by
    show (h + h + 1) * prodl l % 2 = 1
    rw [FRC.Nat.mul_mod _ _ 2 (by decide), prodl_odd l, ← Nat.two_mul,
      FRC.Nat.add_mul_mod_self_left 1 h 2 (by decide)]

theorem ne_of_rel {w : Shell p} (F : Shell.Frame p κ g) (hw : w * w = -1) : (1 : Shell p) + -w ≠ 0 := fun h0 =>
  one_add_ne F hw (u := -1) (by rw [Shell.neg_mul_neg, Shell.one_mul]) (by rw [Shell.neg_one_mul]; exact h0)

theorem mix7 (e a L b J : Shell p) : e * a * L * b * J = e * (a * b) * (L * J) :=
  Shell.Frame.RE.sound (Shell.Frame.look [e, a, L, b, J]) (.mul (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.mul (.mul (.var 0) (.mul (.var 1) (.var 3))) (.mul (.var 2) (.var 4))) (by decide +kernel)

/-- 42:C16 — law (b) for every unit: for a factorisation `u = Π (2h + 1)` into odd primes not dividing `κ`,
`ε(g^u) = ε(g) · χ₄(u) · (κ/u)`, with `χ₄(u) = sgn4 u` and `(κ/u)` the Jacobi symbol `jacl`. -/
theorem law_b (κ : Nat) {m : Nat} [Pos m] (hm : m = 4 * κ) : ∀ (l : List Nat), okList κ l →
    ∀ {g : Shell p}, Shell.Frame p κ g → ∀ {ε ε' : Shell p},
    gsum g (1 : Shell m) = ε * (1 + Shell.Frame.quarterTurn g κ) →
    gsum (g ^ prodl l) (1 : Shell m) = ε' * (1 + Shell.Frame.quarterTurn (g ^ prodl l) κ) →
    ε' = ε * sgn4 (prodl l) * jacl κ l
  | [], _, g, F, ε, ε', h1, h2 => by
    rw [show prodl [] = 1 from rfl, Shell.pow_one, h1] at h2
    have hne : (1 : Shell p) + Shell.Frame.quarterTurn g κ ≠ 0 := by
      unfold Shell.Frame.quarterTurn; rw [← rpow_eq]; exact ne_of_rel F (quarter_sq F)
    rw [Shell.mul_comm ε, Shell.mul_comm ε'] at h2
    rw [show (sgn4 (prodl []) : Shell p) = 1 from rfl, show (jacl κ [] : Shell p) = 1 from rfl, Shell.mul_one,
      Shell.mul_one]
    exact (F.mul_left_cancel hne h2).symm
  | h :: l, hok, g, F, ε, ε', h1, h2 => by
    have hlp := hok.1.1
    have hκl := hok.1.2
    have hlo : (h + h + 1) % 2 = 1 := by rw [← Nat.two_mul]; exact FRC.Nat.add_mul_mod_self_left 1 h 2 (by decide)
    have F1 := frame_pow_prime F hlp hlo hκl
    match sign_exists F1 hm with
    | ⟨ε₁, _, hε₁⟩ =>
      have hb := law_b_prime F hlp rfl hκl hm h1 hε₁
      rw [show prodl (h :: l) = (h + h + 1) * prodl l from rfl, Shell.pow_mul] at h2
      have ih := law_b κ hm l hok.2 F1 hε₁ h2
      rw [ih, hb, show prodl (h :: l) = (h + h + 1) * prodl l from rfl, sgn4_mul hlo (prodl_odd l),
        show (jacl κ (h :: l) : Shell p) = leg h (Shell.ofNat κ : Shell (h + h + 1)) * jacl κ l from rfl]
      exact mix7 _ _ _ _ _

/-- 42:C16 — every odd `u` prime to `κ` has a factorisation `u = Π (2h + 1)` into odd primes not dividing `κ`. -/
theorem exists_factorisation (κ : Nat) : ∀ (B u : Nat), u ≤ B → u % 2 = 1 →
    (∀ ℓ, FRC.Nat.isPrime ℓ → u % ℓ = 0 → κ % ℓ ≠ 0) → ∃ l, okList κ l ∧ prodl l = u
  | 0, u, hB, hodd, _ => by
    rw [Nat.le_antisymm hB (Nat.zero_le u)] at hodd; exact absurd hodd (by decide)
  | B + 1, u, hB, hodd, hcop => by
    have hu0 : 0 < u := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hodd; exact absurd hodd (by decide))
    match Nat.lt_or_ge 1 u with
    | Or.inr hle => exact ⟨[], trivial, (Nat.le_antisymm hle hu0).symm⟩
    | Or.inl hlt =>
      match FRC.Cyclo.GaussCRT.prime_factor u u (Nat.le_refl u) hlt with
      | ⟨q, _, hq, hqu⟩ =>
        have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide) hq.1
        match FRC.Nat.mod_spec q hq0 u with
        | ⟨N, hN⟩ =>
          rw [hqu, Nat.add_zero] at hN
          have hNpos : 0 < N := Nat.pos_of_ne_zero (fun h0 => by
            rw [h0, Nat.mul_zero] at hN; exact absurd (hN ▸ hu0) (Nat.lt_irrefl 0))
          have hqodd : q % 2 = 1 := odd_of_mul_left (hN ▸ hodd)
          have hNodd : N % 2 = 1 := odd_of_mul_left ((Nat.mul_comm q N) ▸ hN ▸ hodd)
          have hNu : N < u := by
            rw [hN]
            exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hNpos)
              ((Nat.two_mul N) ▸ Nat.mul_le_mul_right N hq.1)
          have hNB : N ≤ B := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hNu hB)
          have hcopN : ∀ ℓ, FRC.Nat.isPrime ℓ → N % ℓ = 0 → κ % ℓ ≠ 0 := fun ℓ hl hNl =>
            hcop ℓ hl (dvd_mod (Nat.lt_of_lt_of_le (by decide) hl.1) hNpos
              (by rw [hN, Nat.mul_comm]; exact mul_mod_self q N hNpos) hNl)
          match exists_factorisation κ B N hNB hNodd hcopN, FRC.Nat.mod_spec 2 (by decide) q with
          | ⟨l, hl, hlN⟩, ⟨h, hh2⟩ =>
            rw [hqodd] at hh2
            have hh : q = h + h + 1 := by rw [hh2, Nat.two_mul]
            refine ⟨h :: l, ⟨⟨hh ▸ hq, hh ▸ hcop q hq hqu⟩, hl⟩, ?_⟩
            show (h + h + 1) * prodl l = u
            rw [hlN, ← hh, hN]

end shell

end FrameLaw
end Cyclo
end FRC
