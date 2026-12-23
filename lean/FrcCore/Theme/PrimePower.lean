import FrcCore.Theme.Gauss
import FrcCore.Theme.Euler

/-!
# The Gauss sum modulo `q² N`

For an odd prime `q`, `m = q · (q N)` and `ζ` with `ζ^m = 1` whose power `ζ^{qN}` has the orthogonality relations
modulo `q`, and `c` prime to `q`: `S_ζ(c; q² N) = q · S_{ζ^{q²}}(c; N)` (`gauss_ppow`). A part of the proof of the frame law of the sign (row 42:C16). No axioms.
-/

set_option linter.unusedSectionVars false

namespace FRC
namespace Cyclo
namespace PrimePower

variable {R : Type} [CRing R]

theorem rsum_add_range (f : Nat → R) (a : Nat) : ∀ b, rsum f (a + b) = rsum f a + rsum (fun j => f (a + j)) b
  | 0 => by rw [Nat.add_zero, rsum_zero, CR.add_zero]
  | b + 1 => by rw [← Nat.add_assoc, rsum_succ, rsum_add_range f a b, rsum_succ, CR.add_assoc]

theorem rsum_block (f : Nat → R) (n : Nat) : ∀ q, rsum f (n * q) = rsum (fun i => rsum (fun j => f (j + n * i)) n) q
  | 0 => by rw [Nat.mul_zero, rsum_zero, rsum_zero]
  | q + 1 => by
    rw [Nat.mul_succ, rsum_add_range, rsum_block f n q, rsum_succ]
    congr 1
    exact rsum_congr n (fun j _ => by rw [Nat.add_comm])

/-- A sum over `Shell (n q)` in blocks: `x = y + n z`. -/
theorem ssum_block {m n q : Nat} [Pos m] [Pos n] [Pos q] (hm : m = n * q) (f : Shell m → R) :
    ssum f = ssum (fun z : Shell q => ssum (fun y : Shell n => f (Shell.ofNat (y.val + n * z.val)))) := by
  have e := rsum_block (fun k => f (Shell.ofNat k)) n q
  rw [← hm] at e
  unfold ssum
  rw [e]
  refine rsum_congr q (fun i hi => rsum_congr n (fun j hj => ?_))
  show f (Shell.ofNat (j + n * i)) = f (Shell.ofNat ((j % n) + n * (i % q)))
  rw [FRC.Nat.mod_eq_of_lt hj, FRC.Nat.mod_eq_of_lt hi]

/-- `n₂ (X mod n₁) ≡ n₂ X (mod n₁ n₂)`. -/
theorem lift {m n1 n2 : Nat} [Pos m] [Pos n1] (hm : m = n1 * n2) (X : Nat) :
    (Shell.ofNat (n2 * (X % n1)) : Shell m) = Shell.ofNat (n2 * X) :=
  match FRC.Nat.mod_spec n1 Pos.pos X with
  | ⟨q, hq⟩ => by
    apply Shell.ext
    show (n2 * (X % n1)) % m = (n2 * X) % m
    have e : n2 * X = m * q + n2 * (X % n1) := by
      conv => lhs; rw [hq]
      rw [Nat.left_distrib, ← FRC.Nat.mul_assoc, Nat.mul_comm n2 n1, ← hm]
    rw [e, FRC.Nat.add_mul_mod_self_left _ _ _ Pos.pos]

/-- Reduction modulo a divisor `q` of `m`. -/
theorem modmod {m q k : Nat} [Pos m] [Pos q] (hm : m = q * k) (X : Nat) : X % m % q = X % q :=
  match FRC.Nat.mod_spec m Pos.pos X with
  | ⟨r, hr⟩ => by
    have e : X = q * (k * r) + X % m := by rw [← FRC.Nat.mul_assoc, ← hm]; exact hr
    calc X % m % q = (q * (k * r) + X % m) % q := (FRC.Nat.add_mul_mod_self_left (X % m) (k * r) q Pos.pos).symm
      _ = X % q := by rw [← e]

theorem sq_id {m : Nat} [Pos m] (c y nn z : Shell m) :
    c * ((y + nn * z) * (y + nn * z)) = c * (y * y) + nn * ((1 + 1) * c * y * z) + (nn * nn) * (c * (z * z)) :=
  Shell.Frame.RE.sound (Shell.Frame.look [c, y, nn, z])
    (.mul (.var 0) (.mul (.add (.var 1) (.mul (.var 2) (.var 3))) (.add (.var 1) (.mul (.var 2) (.var 3)))))
    (.add (.add (.mul (.var 0) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.mul (.mul (.mul (.add .one .one) (.var 0)) (.var 1)) (.var 3))))
      (.mul (.mul (.var 2) (.var 2)) (.mul (.var 0) (.mul (.var 3) (.var 3))))) (by decide +kernel)

theorem ssum_swap2 {n1 n2 : Nat} [Pos n1] [Pos n2] (F : Shell n1 → Shell n2 → R) :
    ssum (fun a => ssum (fun b => F a b)) = ssum (fun b => ssum (fun a => F a b)) :=
  rsum_swap (fun i j => F (Shell.ofNat i) (Shell.ofNat j)) n1 n2

section ppow
variable {m n N q : Nat} [Pos m] [Pos n] [Pos N] [Pos q]
variable (hq : FRC.Nat.isPrime q) {h : Nat} (hh : q = h + h + 1) (hn : n = q * N) (hm : m = n * q)
include hq hh hn hm

theorem m_eq1 : m = q * (N * q) := by rw [hm, hn, FRC.Nat.mul_assoc]
theorem m_eq2 : m = N * (q * q) := by rw [hm, hn, Nat.mul_comm q N, FRC.Nat.mul_assoc]

theorem two_ne : (1 + 1 : Shell q) ≠ 0 := fun e => by
  have h2 : 2 < q := match h, hh with
    | 0, hh => by have h2 := hq.1; rw [hh] at h2; exact absurd h2 (by decide)
    | k + 1, hh => by
      rw [hh]
      exact Nat.lt_of_lt_of_le (by decide : 2 < 3)
        (Nat.add_le_add_right (Nat.add_le_add (Nat.succ_le_succ (Nat.zero_le k)) (Nat.succ_le_succ (Nat.zero_le k))) 1)
  exact Shell.Prime.neg_one_ne_one h2 (Shell.neg_unique (a := (1 : Shell q)) e (Shell.add_neg 1)).symm

/-- The prime-power reduction: `S_ζ(c; q² N) = q · S_{ζ^{q²}}(c; N)` for `c` prime to `q`. -/
theorem gauss_ppow {z : R} (hz : rpow z m = 1) (Hq : Root (rpow z n) q) {c : Shell m}
    (hc : (Shell.ofNat c.val : Shell q) ≠ 0) :
    gsum z c = rnat q * gsum (rpow z (q * q)) (Shell.ofNat c.val : Shell N) := by
  have hm1 := m_eq1 hq hh hn hm
  have hm2 := m_eq2 hq hh hn hm
  have hmq : m = q * n := by rw [hm, Nat.mul_comm]
  -- the reduction of `Shell m` onto `Shell q`
  have red_mul : ∀ a b : Shell m, (Shell.ofNat (a * b).val : Shell q) = Shell.ofNat a.val * Shell.ofNat b.val := by
    intro a b
    apply Shell.ext
    show (a.val * b.val) % m % q = (a.val % q * (b.val % q)) % q
    rw [modmod hm1, FRC.Nat.mul_mod _ _ _ Pos.pos]
  have red_add : ∀ a b : Shell m, (Shell.ofNat (a + b).val : Shell q) = Shell.ofNat a.val + Shell.ofNat b.val := by
    intro a b
    apply Shell.ext
    show (a.val + b.val) % m % q = (a.val % q + b.val % q) % q
    rw [modmod hm1, FRC.Nat.add_mod _ _ _ Pos.pos]
  have red_ofNat : ∀ k : Nat, (Shell.ofNat (Shell.ofNat k : Shell m).val : Shell q) = Shell.ofNat k := by
    intro k; apply Shell.ext; show k % m % q = k % q; exact modmod hm1 k
  have red_one : (Shell.ofNat (1 : Shell m).val : Shell q) = 1 := red_ofNat 1
  -- `n² ≡ 0 (mod m)`
  have hnn : (Shell.ofNat n : Shell m) * Shell.ofNat n = 0 := by
    rw [Shell.Prime.ofNat_mul]
    have e : n * n = m * N := by rw [hm, FRC.Nat.mul_assoc, ← hn]
    rw [e, ← Shell.Prime.ofNat_mul, Shell.Prime.ofNat_self, Shell.zero_mul]
  -- the character of `ζ^n` on `Shell q`
  have hpsi : ∀ T : Shell m, psi z (Shell.ofNat n * T) = psi (rpow z n) (Shell.ofNat T.val : Shell q) := by
    intro T
    show rpow z ((n % m * T.val) % m) = rpow (rpow z n) (T.val % q)
    rw [← rpow_mul, rpow_mod hz (n * (T.val % q)), ← FRC.Nat.mul_mod_left' n T.val m Pos.pos]
    exact congrArg (rpow z) (congrArg Shell.val (lift hmq T.val)).symm
  -- the step of `x = y + n z`
  have step : ∀ (zq : Shell q) (y : Shell n),
      psi z (c * (Shell.ofNat (y.val + n * zq.val) * Shell.ofNat (y.val + n * zq.val)) : Shell m)
      = psi z (c * ((Shell.ofNat y.val : Shell m) * Shell.ofNat y.val)) *
        psi (rpow z n) ((1 + 1) * Shell.ofNat c.val * Shell.ofNat y.val * zq : Shell q) := by
    intro zq y
    have ex : (Shell.ofNat (y.val + n * zq.val) : Shell m) = Shell.ofNat y.val + Shell.ofNat n * Shell.ofNat zq.val := by
      rw [Shell.Prime.ofNat_mul, Shell.Prime.ofNat_add_ofNat]
    rw [ex, sq_id, hnn, Shell.zero_mul, Shell.add_zero, psi_add hz, hpsi, red_mul, red_mul, red_mul, red_add, red_one,
      red_ofNat, red_ofNat, Shell.ofNat_val zq]
  unfold gsum
  rw [ssum_block hm]
  rw [ssum_congr (p := q) (fun (zq : Shell q) => ssum_congr (p := n) (fun (y : Shell n) => step zq y))]
  rw [ssum_swap2 (n1 := q) (n2 := n)]
  have e3 : ∀ y : Shell n, ssum (fun zq : Shell q => psi z (c * ((Shell.ofNat y.val : Shell m) * Shell.ofNat y.val)) *
        psi (rpow z n) ((1 + 1) * Shell.ofNat c.val * Shell.ofNat y.val * zq : Shell q))
      = ind (Shell.ofNat y.val : Shell q) 0 * (psi z (c * ((Shell.ofNat y.val : Shell m) * Shell.ofNat y.val)) * rnat q) := by
    intro y
    rw [ssum_mul_left, orth_sum Hq]
    unfold ind
    exact match decEq (Shell.ofNat y.val : Shell q) 0 with
      | isTrue hy => by rw [ite_eq_left (by rw [hy, Shell.mul_zero]), ite_eq_left hy, CR.one_mul]
      | isFalse hy => by
          rw [ite_eq_right hy, CR.zero_mul, ite_eq_right (fun e => ?_), CR.mul_zero]
          exact match Shell.Prime.mul_eq_zero hq e with
            | Or.inl e1 => match Shell.Prime.mul_eq_zero hq e1 with
              | Or.inl e2 => two_ne hq hh hn hm e2
              | Or.inr e2 => hc e2
            | Or.inr e1 => hy e1
  rw [ssum_congr e3, ssum_block hn, ← ssum_mul_left]
  refine ssum_congr (fun w => ?_)
  have hr : ∀ r : Shell q, (Shell.ofNat (Shell.ofNat (r.val + q * w.val) : Shell n).val : Shell q) = r := by
    intro r
    apply Shell.ext
    show (r.val + q * w.val) % n % q = r.val
    rw [modmod hn, Nat.add_comm, FRC.Nat.add_mul_mod_self_left _ _ _ Pos.pos, FRC.Nat.mod_eq_of_lt r.lt]
  rw [ssum_congr (fun r => by rw [hr r]), ssum_single (0 : Shell q)]
  -- the term at `r = 0`
  have hw : q * w.val < n := by
    rw [hn, Nat.mul_comm q, Nat.mul_comm q]; exact FRC.Nat.mul_lt_mul_of_lt_of_pos w.lt (Pos.pos)
  have hy0 : (Shell.ofNat (Shell.ofNat ((0 : Shell q).val + q * w.val) : Shell n).val : Shell m) = Shell.ofNat (q * w.val) := by
    apply Shell.ext
    show (0 + q * w.val) % n % m = (q * w.val) % m
    rw [Nat.zero_add, FRC.Nat.mod_eq_of_lt hw]
  rw [hy0, CR.mul_comm]
  congr 1
  show rpow z ((c * (Shell.ofNat (q * w.val) * Shell.ofNat (q * w.val))).val)
    = rpow (rpow z (q * q)) ((Shell.ofNat c.val * (w * w) : Shell N).val)
  rw [← rpow_mul, rpow_mod hz (q * q * _)]
  have v : (Shell.ofNat c.val * (w * w) : Shell N).val % N = (c.val * (w.val * w.val)) % N := by
    show ((c.val % N) * ((w.val * w.val) % N)) % N % N = _
    rw [FRC.Nat.mod_mod _ _ Pos.pos, ← FRC.Nat.mul_mod _ _ _ Pos.pos]
  have e5 : (q * q * (Shell.ofNat c.val * (w * w) : Shell N).val) % m = (q * q * (c.val * (w.val * w.val))) % m :=
    congrArg Shell.val ((lift hm2 _).symm.trans ((congrArg (fun X => (Shell.ofNat (q * q * X) : Shell m)) v).trans
    (lift hm2 _)))
  rw [e5]
  have e6 : c * (Shell.ofNat (q * w.val) * Shell.ofNat (q * w.val)) = (Shell.ofNat (q * q * (c.val * (w.val * w.val))) : Shell m) := by
    rw [← Shell.ofNat_val c, Shell.Prime.ofNat_mul, Shell.Prime.ofNat_mul, Shell.ofNat_val c]
    congr 1
    rw [FRC.Nat.mul_assoc q w.val, FRC.Nat.mul_left_comm w.val q w.val, ← FRC.Nat.mul_assoc q q,
      FRC.Nat.mul_left_comm (c.val) (q * q)]
  rw [e6]
  rfl

end ppow

theorem sq_id2 {p : Nat} [Pos p] (c w l z : Shell p) :
    (c * ((w + (l * z)) * (w + (l * z)))) = (((c * (w * w)) + (((1 + 1) * l) * ((c * w) * z))) + ((l * l) * (c * (z * z)))) :=
  Shell.Frame.RE.sound (Shell.Frame.look [c, w, l, z])
    (.mul (.var 0) (.mul (.add (.var 1) (.mul (.var 2) (.var 3))) (.add (.var 1) (.mul (.var 2) (.var 3)))))
    (.add (.add (.mul (.var 0) (.mul (.var 1) (.var 1))) (.mul (.mul (.add .one .one) (.var 2)) (.mul (.mul (.var 0) (.var 1)) (.var 3)))) (.mul (.mul (.var 2) (.var 2)) (.mul (.var 0) (.mul (.var 3) (.var 3))))) (by decide +kernel)

theorem two_mul_mod_four (X : Nat) : (2 * X) % 4 = 0 ↔ X % 2 = 0 :=
  match FRC.Nat.mod_spec 2 (Nat.zero_lt_succ 1) X with
  | ⟨k, hk⟩ => by
    have e : 2 * X = 4 * k + 2 * (X % 2) := by
      conv => lhs; rw [hk]
      rw [Nat.left_distrib, ← FRC.Nat.mul_assoc]
    rw [e, FRC.Nat.add_mul_mod_self_left _ _ _ (by decide : 0 < 4)]
    match FRC.Nat.mod_two_cases X with
    | Or.inl h0 => rw [h0]
    | Or.inr h1 => rw [h1]; exact ⟨fun e => absurd e (by decide), fun e => absurd e (by decide)⟩

section two
variable {m M L K : Nat} [Pos m] [Pos M] [Pos L]
variable (hL : L = 2 * K) (hM : M = 2 * L) (hm : m = 4 * M)
include hL hM hm

/-- The reduction by four on a modulus `16 K`: `S_ζ(c; 4M) = 2 · S_{ζ^4}(c; M)` for `c` odd and `M = 4K`. -/
theorem gauss_two {z : R} (hz : rpow z m = 1) (H4 : Root (rpow z M) 4) {c : Shell m} (hc : c.val % 2 = 1) :
    gsum z c = rnat 2 * gsum (rpow z 4) (Shell.ofNat c.val : Shell M) := by
  have hm' : m = M * 4 := by rw [hm, Nat.mul_comm]
  have hM' : M = L * 2 := by rw [hM, Nat.mul_comm]
  -- reduction onto `Shell 4`
  have red_mul : ∀ a b : Shell m, (Shell.ofNat (a * b).val : Shell 4) = Shell.ofNat a.val * Shell.ofNat b.val := by
    intro a b; apply Shell.ext
    show (a.val * b.val) % m % 4 = (a.val % 4 * (b.val % 4)) % 4
    rw [modmod hm, FRC.Nat.mul_mod _ _ _ (by decide)]
  have red_add : ∀ a b : Shell m, (Shell.ofNat (a + b).val : Shell 4) = Shell.ofNat a.val + Shell.ofNat b.val := by
    intro a b; apply Shell.ext
    show (a.val + b.val) % m % 4 = (a.val % 4 + b.val % 4) % 4
    rw [modmod hm, FRC.Nat.add_mod _ _ _ (by decide)]
  have red_ofNat : ∀ k : Nat, (Shell.ofNat (Shell.ofNat k : Shell m).val : Shell 4) = Shell.ofNat k := by
    intro k; apply Shell.ext; show k % m % 4 = k % 4; exact modmod hm k
  have red_one : (Shell.ofNat (1 : Shell m).val : Shell 4) = 1 := red_ofNat 1
  -- `M² ≡ 0 (mod m)`
  have hMM : (Shell.ofNat M : Shell m) * Shell.ofNat M = 0 := by
    rw [Shell.Prime.ofNat_mul]
    have hM4 : M = 4 * K := by show M = 2 * 2 * K; rw [hM, hL, FRC.Nat.mul_assoc]
    have e : M * M = m * K := by
      calc M * M = M * (4 * K) := by rw [← hM4]
        _ = 4 * (M * K) := FRC.Nat.mul_left_comm M 4 K
        _ = m * K := by rw [hm, FRC.Nat.mul_assoc]
    rw [e, ← Shell.Prime.ofNat_mul, Shell.Prime.ofNat_self, Shell.zero_mul]
  have hpsi : ∀ T : Shell m, psi z (Shell.ofNat M * T) = psi (rpow z M) (Shell.ofNat T.val : Shell 4) := by
    intro T
    show rpow z ((M % m * T.val) % m) = rpow (rpow z M) (T.val % 4)
    rw [← rpow_mul, rpow_mod hz (M * (T.val % 4)), ← FRC.Nat.mul_mod_left' M T.val m Pos.pos]
    exact congrArg (rpow z) (congrArg Shell.val (lift hm T.val)).symm
  have step : ∀ (zq : Shell 4) (y : Shell M),
      psi z (c * (Shell.ofNat (y.val + M * zq.val) * Shell.ofNat (y.val + M * zq.val)) : Shell m)
      = psi z (c * ((Shell.ofNat y.val : Shell m) * Shell.ofNat y.val)) *
        psi (rpow z M) ((1 + 1) * Shell.ofNat c.val * Shell.ofNat y.val * zq : Shell 4) := by
    intro zq y
    have ex : (Shell.ofNat (y.val + M * zq.val) : Shell m) = Shell.ofNat y.val + Shell.ofNat M * Shell.ofNat zq.val := by
      rw [Shell.Prime.ofNat_mul, Shell.Prime.ofNat_add_ofNat]
    rw [ex, sq_id, hMM, Shell.zero_mul, Shell.add_zero, psi_add hz, hpsi, red_mul, red_mul, red_mul, red_add, red_one,
      red_ofNat, red_ofNat, Shell.ofNat_val zq]
  unfold gsum
  rw [ssum_block hm']
  rw [ssum_congr (p := 4) (fun (zq : Shell 4) => ssum_congr (p := M) (fun (y : Shell M) => step zq y))]
  rw [ssum_swap2 (n1 := 4) (n2 := M)]
  -- the inner sum is `4` exactly when `y` is even
  have one4 : (1 : Shell 4) = Shell.ofNat 1 := Shell.ext rfl
  have e3 : ∀ y : Shell M, ssum (fun zq : Shell 4 => psi z (c * ((Shell.ofNat y.val : Shell m) * Shell.ofNat y.val)) *
        psi (rpow z M) ((1 + 1) * Shell.ofNat c.val * Shell.ofNat y.val * zq : Shell 4))
      = ind (Shell.ofNat y.val : Shell 2) 0 * (psi z (c * ((Shell.ofNat y.val : Shell m) * Shell.ofNat y.val)) * rnat 4) := by
    intro y
    rw [ssum_mul_left, orth_sum H4]
    have hw : ((1 + 1) * Shell.ofNat c.val * Shell.ofNat y.val : Shell 4) = Shell.ofNat (2 * (c.val * y.val)) := by
      rw [one4, Shell.Prime.ofNat_add_ofNat, Shell.Prime.ofNat_mul, Shell.Prime.ofNat_mul, FRC.Nat.mul_assoc]
    have hcy : (c.val * y.val) % 2 = y.val % 2 := by
      rw [FRC.Nat.mul_mod _ _ _ (by decide), hc, Nat.one_mul, FRC.Nat.mod_mod _ _ (by decide)]
    unfold ind
    rw [hw]
    exact match decEq (Shell.ofNat y.val : Shell 2) 0 with
      | isTrue hy => by
          have h0 : y.val % 2 = 0 := congrArg Shell.val hy
          have hz4 : (Shell.ofNat (2 * (c.val * y.val)) : Shell 4) = 0 :=
            Shell.ext ((two_mul_mod_four _).2 (hcy.trans h0))
          rw [ite_eq_left hz4, ite_eq_left hy, CR.one_mul]
      | isFalse hy => by
          rw [ite_eq_right hy, CR.zero_mul, ite_eq_right (fun e => hy (Shell.ext (by
            show y.val % 2 = 0
            exact hcy.symm.trans ((two_mul_mod_four _).1 (congrArg Shell.val e))))), CR.mul_zero]
  rw [ssum_congr e3, ssum_block (show M = 2 * L from hM)]
  -- the half sum
  have hr : ∀ (w : Shell L) (r : Shell 2), (Shell.ofNat (Shell.ofNat (r.val + 2 * w.val) : Shell M).val : Shell 2) = r := by
    intro w r
    apply Shell.ext
    show (r.val + 2 * w.val) % M % 2 = r.val
    rw [modmod hM, Nat.add_comm, FRC.Nat.add_mul_mod_self_left _ _ _ (by decide), FRC.Nat.mod_eq_of_lt r.lt]
  rw [ssum_congr (fun w => ssum_congr (fun r => by rw [hr w r])), ssum_congr (fun w => ssum_single (0 : Shell 2) _)]
  -- the full sum over `Shell M` is twice the half sum
  have hLL : (Shell.ofNat L : Shell M) * Shell.ofNat L = 0 := by
    rw [Shell.Prime.ofNat_mul]
    have e : L * L = M * K := by
      calc L * L = L * (2 * K) := by rw [← hL]
        _ = 2 * L * K := by rw [FRC.Nat.mul_left_comm L 2 K, FRC.Nat.mul_assoc]
        _ = M * K := by rw [hM]
    rw [e, ← Shell.Prime.ofNat_mul, Shell.Prime.ofNat_self, Shell.zero_mul]
  have h2L : ((1 + 1) * Shell.ofNat L : Shell M) = 0 := by
    rw [show (1 : Shell M) = Shell.ofNat 1 from Shell.ext rfl, Shell.Prime.ofNat_add_ofNat, Shell.Prime.ofNat_mul]
    show (Shell.ofNat (2 * L) : Shell M) = 0
    rw [← hM, Shell.Prime.ofNat_self]
  have full : ssum (fun x : Shell M => psi (rpow z 4) (Shell.ofNat c.val * (x * x)))
      = rnat 2 * ssum (fun w : Shell L => psi (rpow z 4) (Shell.ofNat c.val * ((Shell.ofNat w.val : Shell M) * Shell.ofNat w.val))) := by
    rw [ssum_block hM', ← ssum_const]
    refine ssum_congr (fun zz => ssum_congr (fun w => ?_))
    have ex : (Shell.ofNat (w.val + L * zz.val) : Shell M) = Shell.ofNat w.val + Shell.ofNat L * Shell.ofNat zz.val := by
      rw [Shell.Prime.ofNat_mul, Shell.Prime.ofNat_add_ofNat]
    rw [ex, sq_id2, h2L, hLL, Shell.zero_mul, Shell.zero_mul, Shell.add_zero, Shell.add_zero]
  have h4 : (rnat 4 : R) = rnat 2 * rnat 2 := by
    rw [show (4 : Nat) = 2 + 2 from rfl, rnat_add, show (rnat 2 : R) = 1 + 1 by
      show rnat 0 + 1 + 1 = 1 + 1; rw [rnat_zero, CR.zero_add], CR.left_distrib, CR.mul_one]
  rw [full, ← CR.mul_assoc, ← h4, ← ssum_mul_left]
  refine ssum_congr (fun w => ?_)
  have hw : 2 * w.val < M := by
    rw [hM, Nat.mul_comm 2 w.val, Nat.mul_comm 2 L]; exact FRC.Nat.mul_lt_mul_of_lt_of_pos w.lt (by decide)
  have hy0 : (Shell.ofNat (Shell.ofNat ((0 : Shell 2).val + 2 * w.val) : Shell M).val : Shell m) = Shell.ofNat (2 * w.val) := by
    apply Shell.ext
    show (0 + 2 * w.val) % M % m = (2 * w.val) % m
    rw [Nat.zero_add, FRC.Nat.mod_eq_of_lt hw]
  rw [hy0, CR.mul_comm]
  congr 1
  show rpow z ((c * (Shell.ofNat (2 * w.val) * Shell.ofNat (2 * w.val))).val)
    = rpow (rpow z 4) ((Shell.ofNat c.val * ((Shell.ofNat w.val : Shell M) * Shell.ofNat w.val) : Shell M).val)
  rw [← rpow_mul, rpow_mod hz (4 * _)]
  have v : (Shell.ofNat c.val * ((Shell.ofNat w.val : Shell M) * Shell.ofNat w.val) : Shell M).val % M
      = (c.val * (w.val * w.val)) % M := by
    show ((c.val % M) * ((w.val % M * (w.val % M)) % M)) % M % M = _
    rw [FRC.Nat.mod_mod _ _ Pos.pos, FRC.Nat.mul_mod c.val (w.val * w.val) M Pos.pos, FRC.Nat.mul_mod w.val w.val M Pos.pos]
  have e5 : (4 * (Shell.ofNat c.val * ((Shell.ofNat w.val : Shell M) * Shell.ofNat w.val) : Shell M).val) % m
      = (4 * (c.val * (w.val * w.val))) % m :=
    congrArg Shell.val ((lift hm' _).symm.trans ((congrArg (fun X => (Shell.ofNat (4 * X) : Shell m)) v).trans
      (lift hm' _)))
  rw [e5]
  have e6 : c * (Shell.ofNat (2 * w.val) * Shell.ofNat (2 * w.val)) = (Shell.ofNat (4 * (c.val * (w.val * w.val))) : Shell m) := by
    rw [← Shell.ofNat_val c, Shell.Prime.ofNat_mul, Shell.Prime.ofNat_mul, Shell.ofNat_val c]
    congr 1
    show c.val * (2 * w.val * (2 * w.val)) = 2 * 2 * (c.val * (w.val * w.val))
    rw [FRC.Nat.mul_assoc 2 w.val, FRC.Nat.mul_left_comm w.val 2 w.val, ← FRC.Nat.mul_assoc 2 2,
      FRC.Nat.mul_left_comm (c.val) (2 * 2)]
  rw [e6]
  rfl

end two

end PrimePower
end Cyclo
end FRC
