import FrcCore.Theme.GaussLemma
import FrcCore.Theme.Picture

/-!
# Quadratic reciprocity

On the prime shell `p = 2h + 1`, with the half system `S = {x ≠ 0 : x.val ≤ h}`:

* `count_form`: `a^h = 1` or `−1` as the number `ν` of `x ∈ S` with `ax ∉ S ∪ {0}` is even or odd, the parity
  counted in `𝔽₂`;
* `eisenstein`: for an odd `Q` prime to `p`, `ν(Q) ≡ Σ_{x ∈ S} ⌊Qx/p⌋ (mod 2)`;
* `rectangle`: for distinct odd primes `p = 2h + 1`, `q = 2k + 1`,
  `Σ_{x ≤ h} ⌊qx/p⌋ + Σ_{y ≤ k} ⌊py/q⌋ = hk`;
* `reciprocity`: `[q^h ≠ 1 in 𝔽_p] + [p^k ≠ 1 in 𝔽_q] ≡ hk (mod 2)`;
* `first_supplement`, `second_supplement`: `(−1/p)` is the parity of `h`, and `(2/p)` the parity of the number
  of `x ≤ h` with `2x > h`.

The floor `⌊m/k⌋` is the first coordinate of `FRC.Picture.dm`. A part of the proof of the frame law of the sign (row 42:C16). No axioms.
-/

set_option linter.unusedSectionVars false

namespace FRC
namespace Cyclo
namespace Reciprocity

open FRC.Cyclo.Prod FRC.Cyclo.GaussLemma

variable {R : Type} [CRing R]

/-- The floor `⌊m/k⌋`. -/
def fl (k m : Nat) : Nat := (FRC.Picture.dm k m).1

theorem fl_spec {k : Nat} (hk : 0 < k) (m : Nat) : m = k * fl k m + m % k := by
  rw [FRC.Picture.dm_snd hk m]; exact (FRC.Picture.dm_spec hk m).1

theorem rsum_add_range (f : Nat → R) (a : Nat) : ∀ b, rsum f (a + b) = rsum f a + rsum (fun j => f (a + j)) b
  | 0 => by rw [Nat.add_zero, rsum_zero, CR.add_zero]
  | b + 1 => by rw [← Nat.add_assoc, rsum_succ, rsum_add_range f a b, rsum_succ, CR.add_assoc]

/-- A prefix of ones: `Σ_{y<K} [y < t] = t` for `t ≤ K`. -/
theorem rsum_prefix {t K : Nat} (htK : t ≤ K) : rsum (fun y => if y < t then (1 : R) else 0) K = rnat t := by
  rw [← FRC.Nat.add_sub_of_le htK, rsum_add_range,
    rsum_congr t (fun y hy => ite_eq_left hy), rsum_const, CR.mul_one,
    rsum_eq_zero (K - t) (fun j _ => ite_eq_right (fun hj => Nat.lt_irrefl t
      (Nat.lt_of_le_of_lt (Nat.le_add_right t j) hj))), CR.add_zero]

theorem rnat_eq {p : Nat} [Pos p] : ∀ n, (rnat n : Shell p) = Shell.ofNat n
  | 0 => Shell.ext (FRC.Nat.zero_mod p).symm
  | n + 1 => by
    rw [rnat_succ, rnat_eq n]
    apply Shell.ext
    show ((n % p) + 1 % p) % p = (n + 1) % p
    exact (FRC.Nat.add_mod n 1 p Pos.pos).symm

/-! ## Products of signs and the parity of their count -/

theorem two_cases (b : Shell 2) : b = 0 ∨ b = 1 :=
  match decEq b 0 with
  | isTrue e => Or.inl e
  | isFalse e => Or.inr (by revert b; decide)

theorem rprod_pm {p : Nat} [Pos p] (c : Nat → Prop) [DecidablePred c] : ∀ N,
    rprod (fun n => if c n then (-1 : Shell p) else 1) N
      = if rsum (fun n => if c n then (1 : Shell 2) else 0) N = 0 then 1 else -1
  | 0 => by rw [rprod_zero, rsum_zero, ite_eq_left rfl]
  | N + 1 => by
    rw [rprod_succ, rsum_succ, rprod_pm c N]
    exact match two_cases (rsum (fun n => if c n then (1 : Shell 2) else 0) N) with
      | Or.inl e => if hc : c N then by
            rw [e, ite_eq_left hc, ite_eq_left hc, ite_eq_left rfl, ite_eq_right (by decide), Shell.one_mul]
          else by
            rw [e, ite_eq_right hc, ite_eq_right hc, ite_eq_left rfl, ite_eq_left (by decide), Shell.one_mul]
      | Or.inr e => if hc : c N then by
            rw [e, ite_eq_left hc, ite_eq_left hc, ite_eq_right (by decide), ite_eq_left (by decide),
              Shell.neg_mul_neg, Shell.one_mul]
          else by
            rw [e, ite_eq_right hc, ite_eq_right hc, ite_eq_right (by decide), ite_eq_right (by decide),
              Shell.mul_one]

/-! ## The count form of Gauss's lemma, and Eisenstein's lemma -/

section half
variable {p : Nat} [Pos p] (hp : FRC.Nat.isPrime p) {h : Nat} (hh : p = h + h + 1)
include hp hh

theorem p_odd : p % 2 = 1 := by
  rw [hh, ← Nat.two_mul]; exact FRC.Nat.add_mul_mod_self_left 1 h 2 (by decide)

theorem inv_of {a : Shell p} (ha : a ≠ 0) : a * a ^ (p - 1 - 1) = 1 ∧ a ^ (p - 1 - 1) * a = 1 := by
  have h1 : 1 ≤ p - 1 := FRC.Nat.le_sub_of_add_le hp.1
  have ea : p - 1 - 1 + 1 = p - 1 := FRC.Nat.sub_add_cancel h1
  have haa : a * a ^ (p - 1 - 1) = 1 := by
    rw [Shell.mul_comm, ← Shell.pow_succ, ea]; exact Shell.Prime.fermat hp ha
  exact ⟨haa, by rw [Shell.mul_comm]; exact haa⟩

/-- Gauss's lemma in count form: `a^h = (−1)^ν`, with the parity of `ν` counted in `𝔽₂`. -/
theorem count_form {a : Shell p} (ha : a ≠ 0) :
    a ^ h = if ssum (fun x : Shell p => if (inS h x ∧ ¬ (a * x).val ≤ h) then (1 : Shell 2) else 0) = 0
      then 1 else -1 := by
  rw [gauss_lemma hp hh ha]
  have e : ∀ x : Shell p, (if inS h x then sgn h (a * x) else 1)
      = (if (inS h x ∧ ¬ (a * x).val ≤ h) then (-1 : Shell p) else 1) := by
    intro x
    exact if hs : inS h x then
      if hv : (a * x).val ≤ h then by
        rw [ite_eq_left hs, ite_eq_right (fun hc => hc.2 hv)]; unfold sgn; exact ite_eq_left hv
      else by
        rw [ite_eq_left hs, ite_eq_left ⟨hs, hv⟩]; unfold sgn; exact ite_eq_right hv
    else by rw [ite_eq_right hs, ite_eq_right (fun hc => hs hc.1)]
  rw [sprod_congr (p := p) e]
  exact rprod_pm (p := p) (fun n => inS h (Shell.ofNat n : Shell p) ∧ ¬ (a * Shell.ofNat n).val ≤ h) p

theorem hmap_in {a : Shell p} (ha : a ≠ 0) {x : Shell p} (hs : inS h x) :
    hmap h a x = ab h (a * x) ∧ inS h (ab h (a * x)) := by
  constructor
  · unfold hmap; rw [sgn_small hp hh hs.2, ab_small hp hh hs.2, Shell.one_mul]
  · exact ⟨ab_ne_zero hp hh (Shell.Prime.mul_ne_zero hp ha hs.1), ab_half hp hh _⟩

theorem hmap_out {a : Shell p} (ha : a ≠ 0) {x : Shell p} (hs : ¬ inS h x) : ¬ inS h (hmap h a x) :=
  match decEq x 0 with
  | isTrue e => by
      have e0 : hmap h a x = 0 := by unfold hmap; rw [e, ab_zero, Shell.mul_zero, ab_zero, Shell.mul_zero]
      rw [e0]; exact fun hc => hc.1 rfl
  | isFalse hx => by
      have hv : ¬ x.val ≤ h := fun hv => hs ⟨hx, hv⟩
      have hw : ab h (a * ab h x) ≠ 0 :=
        ab_ne_zero hp hh (Shell.Prime.mul_ne_zero hp ha (ab_ne_zero hp hh hx))
      have e0 : hmap h a x = -(ab h (a * ab h x)) := by
        unfold hmap sgn; rw [ite_eq_right hv, ← Shell.neg_mul, Shell.one_mul]
      rw [e0]; exact fun hc => neg_big hp hh hw (ab_half hp hh _) hc.2

theorem par_sub {r : Nat} (hr : r ≤ p) : (Shell.ofNat (p - r) : Shell 2) = Shell.ofNat r + 1 := by
  have e1 : (Shell.ofNat (p - r) : Shell 2) + Shell.ofNat r = 1 := by
    rw [Shell.Prime.ofNat_add_ofNat, FRC.Nat.sub_add_cancel hr]
    apply Shell.ext; show p % 2 = 1 % 2; rw [p_odd hp hh]
  have two : ∀ b : Shell 2, b + b = 0 := by decide
  calc (Shell.ofNat (p - r) : Shell 2) = Shell.ofNat (p - r) + Shell.ofNat r + Shell.ofNat r := by
        rw [Shell.add_assoc, two, Shell.add_zero]
    _ = Shell.ofNat r + 1 := by rw [e1, Shell.add_comm]

/-- Eisenstein's lemma: for odd `Q` prime to `p`, `ν(Q) ≡ Σ_{x ∈ S} ⌊Qx/p⌋ (mod 2)`. -/
theorem eisenstein {Q : Nat} (hQ : Q % 2 = 1) (ha : (Shell.ofNat Q : Shell p) ≠ 0) :
    ssum (fun x : Shell p => if (inS h x ∧ ¬ (Shell.ofNat Q * x).val ≤ h) then (1 : Shell 2) else 0)
      = ssum (fun x : Shell p => if inS h x then (Shell.ofNat (fl p (Q * x.val)) : Shell 2) else 0) := by
  have hinv := inv_of hp hh ha
  let F : Shell p → Shell 2 := fun x => if inS h x then Shell.ofNat x.val else 0
  have hbij := ssum_bij (hmap h (Shell.ofNat Q)) (hmap h ((Shell.ofNat Q : Shell p) ^ (p - 1 - 1)))
    (hmap_inv hp hh hinv.1) (hmap_inv hp hh hinv.2) F
  have hFG : ∀ x : Shell p, F (hmap h (Shell.ofNat Q) x)
      = if inS h x then (Shell.ofNat (ab h (Shell.ofNat Q * x)).val : Shell 2) else 0 := by
    intro x
    show (if inS h (hmap h (Shell.ofNat Q) x) then (Shell.ofNat (hmap h (Shell.ofNat Q) x).val : Shell 2) else 0) = _
    exact if hs : inS h x then by
        have hm := hmap_in hp hh ha hs
        rw [hm.1, ite_eq_left hm.2, ite_eq_left hs]
      else by rw [ite_eq_right (hmap_out hp hh ha hs), ite_eq_right hs]
  have one2 : (Shell.ofNat p : Shell 2) = 1 := Shell.ext (by show p % 2 = 1 % 2; rw [p_odd hp hh])
  have oneQ : (Shell.ofNat Q : Shell 2) = 1 := Shell.ext (by show Q % 2 = 1 % 2; rw [hQ])
  have sol : ∀ u f r : Shell 2, u = f + r → r = u + f := by decide
  have hpt : ∀ x : Shell p, (if inS h x then (Shell.ofNat (ab h (Shell.ofNat Q * x)).val : Shell 2) else 0)
      = (if inS h x then (Shell.ofNat x.val : Shell 2) else 0)
        + (if inS h x then (Shell.ofNat (fl p (Q * x.val)) : Shell 2) else 0)
        + (if (inS h x ∧ ¬ (Shell.ofNat Q * x).val ≤ h) then (1 : Shell 2) else 0) := by
    intro x
    exact if hs : inS h x then by
        rw [ite_eq_left hs, ite_eq_left hs, ite_eq_left hs]
        have hr : (Shell.ofNat Q * x : Shell p).val = (Q * x.val) % p := by
          show ((Q % p) * x.val) % p = (Q * x.val) % p
          rw [← FRC.Nat.mul_mod_left' Q x.val p Pos.pos]
        -- `x ≡ ⌊Qx/p⌋ + r (mod 2)`
        have hx2 : (Shell.ofNat x.val : Shell 2)
            = Shell.ofNat (fl p (Q * x.val)) + Shell.ofNat ((Shell.ofNat Q * x : Shell p).val) := by
          rw [hr, Shell.Prime.ofNat_add_ofNat]
          have e1 : (Shell.ofNat x.val : Shell 2) = Shell.ofNat (Q * x.val) := by
            rw [← Shell.Prime.ofNat_mul, oneQ, Shell.one_mul]
          have e2 : (Shell.ofNat (Q * x.val) : Shell 2) = Shell.ofNat (p * fl p (Q * x.val) + (Q * x.val) % p) :=
            congrArg Shell.ofNat (fl_spec Pos.pos (Q * x.val))
          rw [e1, e2, ← Shell.Prime.ofNat_add_ofNat, ← Shell.Prime.ofNat_mul, one2, Shell.one_mul,
            Shell.Prime.ofNat_add_ofNat]
        have hr2 := sol _ _ _ hx2
        exact if hv : (Shell.ofNat Q * x : Shell p).val ≤ h then by
            rw [ab_small hp hh hv, ite_eq_right (fun hc => hc.2 hv), Shell.add_zero, hr2]
          else by
            have hax : (Shell.ofNat Q * x : Shell p) ≠ 0 := Shell.Prime.mul_ne_zero hp ha hs.1
            have eab : ab h (Shell.ofNat Q * x) = -(Shell.ofNat Q * x) := by unfold ab; exact ite_eq_right hv
            rw [eab, val_neg_of hp hh hax, par_sub hp hh (Nat.le_of_lt (Shell.ofNat Q * x).lt),
              ite_eq_left ⟨hs, hv⟩, hr2]
      else by
        rw [ite_eq_right hs, ite_eq_right hs, ite_eq_right hs, ite_eq_right (fun hc => hs hc.1), Shell.add_zero,
          Shell.add_zero]
  -- combine: `Σ_S x = Σ_S x + Σ_S ⌊Qx/p⌋ + ν`
  have c1 := (ssum_congr hFG).symm.trans hbij
  rw [ssum_congr hpt, ssum_add, ssum_add, Shell.add_assoc] at c1
  have c2 : ∀ (A B C : Shell 2), A + (B + C) = A → C = B := by decide
  exact c2 _ _ _ c1

end half

/-! ## The rectangle -/

/-- `⌊N/P⌋` counts the `y < K` with `P (y + 1) < N`, when `P ∤ N` and `⌊N/P⌋ ≤ K`. -/
theorem floor_count {P N K : Nat} (hP : 0 < P) (hr : N % P ≠ 0) (htK : fl P N ≤ K) :
    rsum (fun y => if P * (y + 1) < N then (1 : R) else 0) K = rnat (fl P N) := by
  have hN := fl_spec hP N
  have hr0 : 0 < N % P := Nat.pos_of_ne_zero hr
  have hrP : N % P < P := FRC.Nat.mod_lt' N hP
  rw [← rsum_prefix htK]
  refine rsum_congr K (fun y _ => ?_)
  exact if hy : y < fl P N then by
      rw [ite_eq_left hy]
      refine ite_eq_left ?_
      calc P * (y + 1) ≤ P * fl P N := Nat.mul_le_mul_left P hy
        _ < P * fl P N + N % P := Nat.lt_add_of_pos_right hr0
        _ = N := hN.symm
    else by
      rw [ite_eq_right hy]
      refine ite_eq_right (fun hc => ?_)
      have h1 : fl P N + 1 ≤ y + 1 := Nat.succ_le_succ (Nat.le_of_not_lt hy)
      have h2 : N < P * (fl P N + 1) := by
        calc N = P * fl P N + N % P := hN
          _ < P * fl P N + P := Nat.add_lt_add_left hrP _
          _ = P * (fl P N + 1) := (Nat.mul_succ P (fl P N)).symm
      exact Nat.lt_irrefl N (Nat.lt_of_lt_of_le h2 (Nat.le_trans (Nat.mul_le_mul_left P h1) (Nat.le_of_lt hc)))

/-- The bound `⌊qx/p⌋ ≤ k` for `x ≤ h`, with `p = 2h + 1` and `q = 2k + 1`. -/
theorem floor_bound {p q h k x : Nat} (hh : p = h + h + 1) (hk : q = k + k + 1) (hx : x ≤ h) :
    fl p (q * x) ≤ k := by
  have hp0 : 0 < p := by rw [hh]; exact Nat.zero_lt_succ _
  have hq0 : 0 < q := by rw [hk]; exact Nat.zero_lt_succ _
  refine Nat.le_of_not_lt (fun hlt => ?_)
  have hN := fl_spec hp0 (q * x)
  have hle : p * fl p (q * x) ≤ q * x :=
    calc p * fl p (q * x) ≤ p * fl p (q * x) + (q * x) % p := Nat.le_add_right _ _
      _ = q * x := hN.symm
  have h1 : p * (k + 1) ≤ q * h :=
    Nat.le_trans (Nat.mul_le_mul_left p hlt) (Nat.le_trans hle (Nat.mul_le_mul_left q hx))
  have h2 : p * (q + 1) ≤ q * (h + h) := by
    have e : q + 1 = (k + 1) + (k + 1) := by rw [hk, FRC.Nat.add_add_add_comm]
    rw [e, Nat.left_distrib p (k + 1) (k + 1), Nat.left_distrib q h h]
    exact Nat.add_le_add h1 h1
  have h3 : q * (h + h) < q * p := by
    rw [hh, Nat.mul_succ]; exact Nat.lt_add_of_pos_right hq0
  have h4 : q * p ≤ p * (q + 1) := by
    rw [Nat.mul_comm q p, Nat.mul_succ]; exact Nat.le_add_right _ _
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt h2 (Nat.lt_of_lt_of_le h3 h4))

theorem mod_ne_of_prime {p a x : Nat} (hp : FRC.Nat.isPrime p) (ha : a % p ≠ 0) (hx1 : 1 ≤ x) (hxp : x < p) :
    (a * x) % p ≠ 0 := fun e =>
  match FRC.Nat.prime_mul_mod hp e with
  | Or.inl e1 => ha e1
  | Or.inr e2 => by
      rw [FRC.Nat.mod_eq_of_lt hxp] at e2
      rw [e2] at hx1
      exact absurd hx1 (by decide)

/-- The rectangle: `Σ_{x ≤ h} ⌊qx/p⌋ + Σ_{y ≤ k} ⌊py/q⌋ = hk`. -/
theorem rectangle {p q h k : Nat} (hp : FRC.Nat.isPrime p) (hq : FRC.Nat.isPrime q) (hh : p = h + h + 1)
    (hk : q = k + k + 1) (hqp : q % p ≠ 0) (hpq : p % q ≠ 0) :
    rsum (fun x => (rnat (fl p (q * (x + 1))) : R)) h + rsum (fun y => (rnat (fl q (p * (y + 1))) : R)) k
      = rnat h * (rnat k * 1) := by
  have hp0 : 0 < p := by rw [hh]; exact Nat.zero_lt_succ _
  have hq0 : 0 < q := by rw [hk]; exact Nat.zero_lt_succ _
  have hhp : h < p := by rw [hh]; exact Nat.lt_succ_of_le (Nat.le_add_right h h)
  have hkq : k < q := by rw [hk]; exact Nat.lt_succ_of_le (Nat.le_add_right k k)
  have nx : ∀ x, x < h → (q * (x + 1)) % p ≠ 0 := fun x hx =>
    mod_ne_of_prime hp hqp (Nat.succ_pos x) (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hx) hhp)
  have ny : ∀ y, y < k → (p * (y + 1)) % q ≠ 0 := fun y hy =>
    mod_ne_of_prime hq hpq (Nat.succ_pos y) (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hy) hkq)
  have e1 : rsum (fun x => (rnat (fl p (q * (x + 1))) : R)) h
      = rsum (fun x => rsum (fun y => if p * (y + 1) < q * (x + 1) then (1 : R) else 0) k) h :=
    rsum_congr h (fun x hx => (floor_count hp0 (nx x hx) (floor_bound hh hk (Nat.succ_le_of_lt hx))).symm)
  have e2 : rsum (fun y => (rnat (fl q (p * (y + 1))) : R)) k
      = rsum (fun x => rsum (fun y => if q * (x + 1) < p * (y + 1) then (1 : R) else 0) k) h := by
    rw [rsum_swap]
    exact rsum_congr k (fun y hy => (floor_count hq0 (ny y hy) (floor_bound hk hh (Nat.succ_le_of_lt hy))).symm)
  rw [e1, e2, ← rsum_add, ← rsum_const, ← rsum_const]
  refine rsum_congr h (fun x hx => ?_)
  rw [← rsum_add]
  refine rsum_congr k (fun y hy => ?_)
  exact match Nat.lt_trichotomy (p * (y + 1)) (q * (x + 1)) with
    | Or.inl lt => by
        rw [ite_eq_left lt, ite_eq_right (fun h2 => Nat.lt_irrefl _ (Nat.lt_trans lt h2)), CR.add_zero]
    | Or.inr (Or.inl eq) => absurd (by rw [← eq]; exact FRC.Nat.add_mul_mod_self_left 0 (y + 1) p hp0) (nx x hx)
    | Or.inr (Or.inr gt) => by
        rw [ite_eq_right (fun h2 => Nat.lt_irrefl _ (Nat.lt_trans h2 gt)), ite_eq_left gt, CR.zero_add]

/-- A sum over the half system as a sum over `1, …, h`. -/
theorem ssum_half {p h : Nat} [Pos p] (hh : p = h + h + 1) (g : Nat → R) :
    ssum (fun x : Shell p => if inS h x then g x.val else 0) = rsum (fun j => g (j + 1)) h := by
  let B : Nat → R := fun n => if 0 < n ∧ n ≤ h then g n else 0
  have eB : ssum (fun x : Shell p => if inS h x then g x.val else 0) = rsum B p := by
    unfold ssum
    refine rsum_congr p (fun n hn => ?_)
    have hv : (Shell.ofNat n : Shell p).val = n := FRC.Nat.mod_eq_of_lt hn
    show (if inS h (Shell.ofNat n : Shell p) then g (Shell.ofNat n : Shell p).val else 0)
      = (if 0 < n ∧ n ≤ h then g n else 0)
    exact if hs : 0 < n ∧ n ≤ h then by
        rw [ite_eq_left hs, ite_eq_left (show inS h (Shell.ofNat n : Shell p) from
          ⟨Shell.Prime.ofNat_ne_zero hs.1 hn, by rw [hv]; exact hs.2⟩), hv]
      else by
        rw [ite_eq_right hs, ite_eq_right (fun hin : inS h (Shell.ofNat n : Shell p) => hs
          ⟨Nat.pos_of_ne_zero (fun e => hin.1 (by rw [e]; rfl)), by rw [← hv]; exact hin.2⟩)]
  rw [eB]
  have key : ∀ N, N = 1 + h + h → rsum B N = rsum (fun j => g (j + 1)) h := by
    intro N hN
    have k1 : rsum (fun j => B (1 + h + j)) h = 0 := rsum_eq_zero h (fun j _ => by
      show (if 0 < 1 + h + j ∧ 1 + h + j ≤ h then g (1 + h + j) else 0) = 0
      exact ite_eq_right (fun hc => Nat.lt_irrefl h (Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self h) (by rw [Nat.add_comm 1 h]; exact Nat.le_add_right _ _)) hc.2)))
    have k2 : rsum (fun j => B (1 + j)) h = rsum (fun j => g (j + 1)) h := rsum_congr h (fun j hj => by
      show (if 0 < 1 + j ∧ 1 + j ≤ h then g (1 + j) else 0) = g (j + 1)
      rw [ite_eq_left ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 j), by rw [Nat.add_comm]; exact hj⟩,
        Nat.add_comm])
    rw [hN, rsum_add_range, rsum_add_range, k1, k2, CR.add_zero]
    show rsum B 0 + B 0 + _ = _
    show 0 + (if 0 < 0 ∧ 0 ≤ h then g 0 else 0) + _ = _
    rw [ite_eq_right (fun hc => Nat.lt_irrefl 0 hc.1), CR.zero_add, CR.zero_add]
  exact key p (by rw [hh, Nat.add_comm (h + h) 1, Nat.add_assoc])

/-! ## Quadratic reciprocity -/

theorem prime_mod_ne {p q : Nat} (hq : FRC.Nat.isPrime q) (hp2 : 2 ≤ p) (hne : p ≠ q) : q % p ≠ 0 := fun e =>
  match Nat.lt_trichotomy q p with
  | Or.inl lt => by
      rw [FRC.Nat.mod_eq_of_lt lt] at e
      have h2 := hq.1
      rw [e] at h2
      exact absurd h2 (by decide)
  | Or.inr (Or.inl eq) => hne eq.symm
  | Or.inr (Or.inr gt) => hq.2 p gt hp2 e

theorem two_lt_of {p h : Nat} (hp : FRC.Nat.isPrime p) (hh : p = h + h + 1) : 2 < p :=
  match h, hh with
  | 0, hh => by have h2 := hp.1; rw [hh] at h2; exact absurd h2 (by decide)
  | k + 1, hh => by
    rw [hh]
    exact Nat.lt_of_lt_of_le (by decide : 2 < 3)
      (Nat.add_le_add_right (Nat.add_le_add (Nat.succ_le_succ (Nat.zero_le k)) (Nat.succ_le_succ (Nat.zero_le k))) 1)

/-- The Legendre symbol as a bit: `0` when `a^h = 1`, `1` otherwise, is the parity of `ν(a)`. -/
theorem bit_eq {p : Nat} [Pos p] (hp : FRC.Nat.isPrime p) {h : Nat} (hh : p = h + h + 1) {a : Shell p} (ha : a ≠ 0) :
    (if a ^ h = 1 then (0 : Shell 2) else 1)
      = ssum (fun x : Shell p => if (inS h x ∧ ¬ (a * x).val ≤ h) then (1 : Shell 2) else 0) := by
  rw [count_form hp hh ha]
  exact match two_cases (ssum (fun x : Shell p => if (inS h x ∧ ¬ (a * x).val ≤ h) then (1 : Shell 2) else 0)) with
    | Or.inl e => by rw [e, ite_eq_left rfl, ite_eq_left rfl]
    | Or.inr e => by
        rw [e, ite_eq_right (by decide : ¬ (1 : Shell 2) = 0),
          ite_eq_right (Shell.Prime.neg_one_ne_one (two_lt_of hp hh))]

/-- Quadratic reciprocity: for distinct odd primes `p = 2h + 1` and `q = 2k + 1`,
`[q^h ≠ 1 in 𝔽_p] + [p^k ≠ 1 in 𝔽_q] ≡ hk (mod 2)`, that is `(q/p)(p/q) = (−1)^{hk}`. -/
theorem reciprocity {p q h k : Nat} [Pos p] [Pos q] (hp : FRC.Nat.isPrime p) (hh : p = h + h + 1)
    (hq : FRC.Nat.isPrime q) (hk : q = k + k + 1) (hne : p ≠ q) :
    (if (Shell.ofNat q : Shell p) ^ h = 1 then (0 : Shell 2) else 1)
      + (if (Shell.ofNat p : Shell q) ^ k = 1 then (0 : Shell 2) else 1) = Shell.ofNat (h * k) := by
  have hqp : q % p ≠ 0 := prime_mod_ne hq hp.1 hne
  have hpq : p % q ≠ 0 := prime_mod_ne hp hq.1 (fun e => hne e.symm)
  have ha : (Shell.ofNat q : Shell p) ≠ 0 := fun e => hqp (congrArg Shell.val e)
  have hb : (Shell.ofNat p : Shell q) ≠ 0 := fun e => hpq (congrArg Shell.val e)
  have hq2 : q % 2 = 1 := p_odd hq hk
  have hp2 : p % 2 = 1 := p_odd hp hh
  have s1 : ssum (fun x : Shell p => if inS h x then (Shell.ofNat (fl p (q * x.val)) : Shell 2) else 0)
      = rsum (fun j => (Shell.ofNat (fl p (q * (j + 1))) : Shell 2)) h :=
    ssum_half hh (fun n => (Shell.ofNat (fl p (q * n)) : Shell 2))
  have s2 : ssum (fun x : Shell q => if inS k x then (Shell.ofNat (fl q (p * x.val)) : Shell 2) else 0)
      = rsum (fun j => (Shell.ofNat (fl q (p * (j + 1))) : Shell 2)) k :=
    ssum_half hk (fun n => (Shell.ofNat (fl q (p * n)) : Shell 2))
  have c1 : rsum (fun x => (rnat (fl p (q * (x + 1))) : Shell 2)) h
      = rsum (fun x => (Shell.ofNat (fl p (q * (x + 1))) : Shell 2)) h := rsum_congr h (fun x _ => rnat_eq _)
  have c2 : rsum (fun y => (rnat (fl q (p * (y + 1))) : Shell 2)) k
      = rsum (fun y => (Shell.ofNat (fl q (p * (y + 1))) : Shell 2)) k := rsum_congr k (fun y _ => rnat_eq _)
  have r := rectangle (R := Shell 2) hp hq hh hk hqp hpq
  rw [c1, c2, rnat_eq, rnat_eq, Shell.mul_one, Shell.Prime.ofNat_mul] at r
  rw [bit_eq hp hh ha, bit_eq hq hk hb, eisenstein hp hh hq2 ha, eisenstein hq hk hp2 hb, s1, s2, r]

/-- The second supplement: `[2^h ≠ 1 in 𝔽_p]` is the parity of the number of `x ≤ h` with `2x > h`. -/
theorem second_supplement {p h : Nat} [Pos p] (hp : FRC.Nat.isPrime p) (hh : p = h + h + 1) :
    (if (Shell.ofNat 2 : Shell p) ^ h = 1 then (0 : Shell 2) else 1)
      = rsum (fun j => if h < 2 * (j + 1) then (1 : Shell 2) else 0) h := by
  have h2 : (Shell.ofNat 2 : Shell p) ≠ 0 := Shell.Prime.ofNat_ne_zero (by decide) (two_lt_of hp hh)
  rw [bit_eq hp hh h2]
  have e : ∀ x : Shell p, (if (inS h x ∧ ¬ (Shell.ofNat 2 * x).val ≤ h) then (1 : Shell 2) else 0)
      = if inS h x then (if h < 2 * x.val then (1 : Shell 2) else 0) else 0 := by
    intro x
    exact if hs : inS h x then by
        have hv : (Shell.ofNat 2 * x : Shell p).val = 2 * x.val := by
          show ((2 % p) * x.val) % p = 2 * x.val
          rw [FRC.Nat.mod_eq_of_lt (two_lt_of hp hh)]
          refine FRC.Nat.mod_eq_of_lt ?_
          exact Nat.lt_of_le_of_lt (by rw [Nat.two_mul]; exact Nat.add_le_add hs.2 hs.2)
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self (h + h)) (Nat.le_of_eq hh.symm))
        rw [ite_eq_left hs, hv]
        exact if hc : h < 2 * x.val then by
            rw [ite_eq_left ⟨hs, Nat.not_le_of_lt hc⟩, ite_eq_left hc]
          else by
            rw [ite_eq_right (fun hc' => hc (Nat.lt_of_not_le hc'.2)), ite_eq_right hc]
      else by rw [ite_eq_right (fun hc => hs hc.1), ite_eq_right hs]
  rw [ssum_congr e]
  exact ssum_half hh (fun n => if h < 2 * n then (1 : Shell 2) else 0)

theorem neg_one_pow {p : Nat} [Pos p] : ∀ n, (-1 : Shell p) ^ n = if n % 2 = 0 then 1 else -1
  | 0 => rfl
  | n + 1 => by
    rw [Shell.pow_succ, neg_one_pow n]
    have e : (n + 1) % 2 = (n % 2 + 1) % 2 := by rw [FRC.Nat.add_mod n 1 2 (by decide)]
    exact match FRC.Nat.mod_two_cases n with
      | Or.inl h0 => by
          rw [ite_eq_left h0, e, h0, ite_eq_right (by decide), Shell.one_mul]
      | Or.inr h1 => by
          rw [ite_eq_right (by rw [h1]; decide), e, h1, ite_eq_left (by decide), Shell.neg_mul_neg, Shell.one_mul]

/-- The first supplement: `[(−1)^h ≠ 1 in 𝔽_p] ≡ h (mod 2)`. -/
theorem first_supplement {p h : Nat} [Pos p] (hp : FRC.Nat.isPrime p) (hh : p = h + h + 1) :
    (if (-1 : Shell p) ^ h = 1 then (0 : Shell 2) else 1) = Shell.ofNat h := by
  rw [neg_one_pow h]
  exact match FRC.Nat.mod_two_cases h with
    | Or.inl h0 => by
        rw [ite_eq_left h0, ite_eq_left rfl]
        exact Shell.ext (by show 0 = h % 2; rw [h0])
    | Or.inr h1 => by
        rw [ite_eq_right (show ¬ h % 2 = 0 by rw [h1]; decide),
          ite_eq_right (Shell.Prime.neg_one_ne_one (two_lt_of hp hh))]
        exact Shell.ext (by show 1 % 2 = h % 2; rw [h1])

end Reciprocity
end Cyclo
end FRC
