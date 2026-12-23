import FrcCore.Frame
import FrcCore.Ring
import FrcCore.Series

/-!
# FrcCore.Theme.Picture — the quadratic family on a finite plane (the fractal theme)

The ninth file of the fractal theme (42-fractal, 22 December 2026): the rows of block F, on the laboratory's picture.
The step of the quadratic family on the plane of a shell `r = 2H + 1` sends `(x, y)` with parameter `(a, b)` to
`(R(x² − y²) + a, R(2xy) + b)`, with `R(m)` the nearest integer to `m/κ` by the laboratory's rule
`R(m) = ⌊m/κ⌋ + [2(m mod κ) > κ]`, and computes it in a register of `n = 2N + 1` states. The file proves the
realisation condition (42:F1), the absence of ties (42:F2), the completeness of the escape-or-return decision
(42:F3), the symmetries of the picture (42:F4), the criterion for a one-to-one window (42:F5) and the positions of
the precession of a hosted pair (42:F6). The quotient of a division is computed by `dm`, a structural recursion,
and the greatest common divisor enters as a Bezout certificate, never through the prelude's `Nat.div` or `Nat.gcd`
lemmas (both carry `propext`). No axioms.
-/

namespace FRC
namespace Picture

/-! ## 42:F1 — the realisation condition -/

/-- 42:F1 — on a shell `r = 2H + 1` and a register of `n = 2N + 1` states: the magnitudes of `x² − y²` and of `2xy`
stay within the balanced window `N` for every `x, y ≤ H` exactly when `2H² ≤ N`, which is `(r − 1)² ≤ n − 1`.
For `r² ≤ n` the states `r a + b`, `a, b < r`, realise the pairs one-to-one below `r²`. -/
theorem realisation_condition (H N : Nat) :
    ((∀ x y, x ≤ H → y ≤ H → x * x - y * y ≤ N ∧ y * y - x * x ≤ N ∧ 2 * (x * y) ≤ N) ↔ 2 * (H * H) ≤ N) ∧
    ((2 * H) * (2 * H) ≤ 2 * N ↔ 2 * (H * H) ≤ N) ∧
    (∀ r a b : Nat, a < r → b < r → r * a + b < r * r) ∧
    (∀ r a b a' b' : Nat, b < r → b' < r → r * a + b = r * a' + b' → a = a' ∧ b = b') := by
  have e4 : (2 * H) * (2 * H) = 2 * (2 * (H * H)) := by
    rw [FRC.Nat.mul_assoc, FRC.Nat.mul_left_comm H 2 H]
  refine ⟨⟨fun h => (h H H (Nat.le_refl H) (Nat.le_refl H)).2.2, fun h x y hx hy => ?_⟩, ?_, ?_, ?_⟩
  · have hxx : x * x ≤ H * H := Nat.mul_le_mul hx hx
    have hyy : y * y ≤ H * H := Nat.mul_le_mul hy hy
    have hHH : H * H ≤ N := Nat.le_trans (by rw [Nat.two_mul]; exact Nat.le_add_left _ _) h
    exact ⟨Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans hxx hHH), Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans hyy hHH),
      Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hx hy)) h⟩
  · rw [e4]
    exact ⟨fun h => Nat.le_of_mul_le_mul_left h (by decide), fun h => Nat.mul_le_mul_left 2 h⟩
  · intro r a b ha hb
    have h1 : r * a + r ≤ r * r := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left r ha
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _) h1
  · intro r a b a' b' hb hb' h
    have hq := FRC.Nat.quot_unique hb hb' h
    rw [hq] at h
    exact ⟨hq, FRC.Nat.add_left_cancel h⟩

/-! ## The quotient and the laboratory's rounding -/

/-- Floor division by structural recursion: `dm k m = (⌊m/k⌋, m mod k)`. -/
def dm (k : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | m + 1 => if (dm k m).2 + 1 = k then ((dm k m).1 + 1, 0) else ((dm k m).1, (dm k m).2 + 1)

theorem dm_spec {k : Nat} (hk : 0 < k) : ∀ m, m = k * (dm k m).1 + (dm k m).2 ∧ (dm k m).2 < k
  | 0 => ⟨rfl, hk⟩
  | m + 1 => by
    have ih := dm_spec hk m
    show m + 1 = k * (if (dm k m).2 + 1 = k then ((dm k m).1 + 1, 0) else ((dm k m).1, (dm k m).2 + 1)).1
        + (if (dm k m).2 + 1 = k then ((dm k m).1 + 1, 0) else ((dm k m).1, (dm k m).2 + 1)).2
      ∧ (if (dm k m).2 + 1 = k then ((dm k m).1 + 1, 0) else ((dm k m).1, (dm k m).2 + 1)).2 < k
    exact match Nat.decEq ((dm k m).2 + 1) k with
      | isTrue e => by
          rw [ite_eq_left e]
          refine ⟨?_, hk⟩
          show m + 1 = k * ((dm k m).1 + 1) + 0
          rw [Nat.add_zero, Nat.mul_succ]; conv => lhs; rw [ih.1]
          rw [Nat.add_assoc, e]; rfl
      | isFalse e => by
          rw [ite_eq_right e]
          refine ⟨?_, Nat.lt_of_le_of_ne ih.2 e⟩
          show m + 1 = k * (dm k m).1 + ((dm k m).2 + 1)
          conv => lhs; rw [ih.1]
          exact Nat.add_assoc _ _ _

theorem dm_snd {k : Nat} (hk : 0 < k) (m : Nat) : m % k = (dm k m).2 :=
  FRC.Nat.mod_unique (dm_spec hk m).2 (dm_spec hk m).1

/-- The laboratory's nearest integer to `m/k` for `m ≥ 0`: `⌊m/k⌋ + [2(m mod k) > k]`. -/
def rpos (k m : Nat) : Nat := (dm k m).1 + (if k < 2 * (dm k m).2 then 1 else 0)

/-- The magnitude of the laboratory's `R(−m)`: `⌊−m/k⌋ = −⌊m/k⌋ − [k ∤ m]` with remainder `k − (m mod k)`. -/
def rneg (k m : Nat) : Nat :=
  (dm k m).1 + (if (dm k m).2 = 0 then 0 else if k < 2 * (k - (dm k m).2) then 0 else 1)

/-- The distance of two counts. -/
def dist (a b : Nat) : Nat := (a - b) + (b - a)

theorem dist_add_left (A B : Nat) : dist (A + B) A = B := by
  unfold dist; rw [FRC.Nat.add_sub_cancel_left, FRC.Nat.sub_add_self_eq_zero, Nat.add_zero]

theorem dist_add_right (A B : Nat) : dist A (A + B) = B := by
  unfold dist; rw [FRC.Nat.add_sub_cancel_left, FRC.Nat.sub_add_self_eq_zero, Nat.zero_add]

/-- `2(k − r) + 2r = k + k`. -/
theorem two_sub_add {k r : Nat} (h : r ≤ k) : 2 * (k - r) + 2 * r = k + k := by
  rw [← Nat.mul_add, FRC.Nat.sub_add_cancel h, Nat.two_mul]

/-! ## 42:F2 — no ties -/

/-- For `k` odd the remainder never sits at `k/2`. -/
theorem no_ties_odd {k : Nat} (hk : k % 2 = 1) (m : Nat) : 2 * (m % k) ≠ k := by
  intro e
  have h := FRC.Nat.add_mul_mod_self_left 0 (m % k) 2 (by decide)
  rw [Nat.add_zero, e] at h
  rw [h] at hk; exact absurd hk (by decide)

/-- For `k ≡ 2 (mod 4)` the remainder of an even count never sits at `k/2`. -/
theorem no_ties_even {k : Nat} (hk : k % 4 = 2) (m : Nat) : 2 * ((2 * m) % k) ≠ k := by
  intro e
  have hk0 : 0 < k := Nat.pos_of_ne_zero (fun e0 => by rw [e0] at hk; exact absurd hk (by decide))
  obtain ⟨q, hq⟩ := FRC.Nat.mod_spec k hk0 (2 * m)
  obtain ⟨c, hc⟩ := FRC.Nat.mod_spec 4 (by decide) k
  rw [hk] at hc
  -- k q is even
  have hkq : k * q = 2 * ((2 * c + 1) * q) := by
    rw [hc, ← FRC.Nat.mul_assoc]
    congr 1
    rw [Nat.mul_add, ← FRC.Nat.mul_assoc]
  have h2 : (2 * m) % 2 = ((2 * m) % k) % 2 := by
    conv => lhs; rw [hq, hkq]
    rw [FRC.Nat.add_mul_mod_self_left _ _ 2 (by decide)]
  have h3 : (2 * m) % 2 = 0 := by
    have := FRC.Nat.add_mul_mod_self_left 0 m 2 (by decide); rw [Nat.add_zero] at this; exact this
  rw [h3] at h2
  obtain ⟨t, ht⟩ := FRC.Nat.mod_spec 2 (by decide) ((2 * m) % k)
  rw [← h2, Nat.add_zero] at ht
  rw [ht, ← FRC.Nat.mul_assoc] at e
  -- 4 t = 4 c + 2
  have h4 : (2 * 2 * t) % 4 = 0 := by
    have := FRC.Nat.add_mul_mod_self_left 0 t 4 (by decide); rw [Nat.add_zero] at this; exact this
  rw [e, hk] at h4
  exact absurd h4 (by decide)

/-- Off a tie the laboratory's rule is the unique nearest integer: every other multiple of `k` is farther. -/
theorem nearest_unique {k : Nat} (hk : 0 < k) (m : Nat) (ht : 2 * (m % k) ≠ k) (j : Nat) (hj : j ≠ rpos k m) :
    dist m (rpos k m * k) < dist m (j * k) := by
  obtain ⟨hm, hr⟩ := dm_spec hk m
  rw [dm_snd hk] at ht
  generalize hq : (dm k m).1 = q at hm hj
  generalize hrr : (dm k m).2 = r at hm hr ht hj
  unfold rpos at hj ⊢
  rw [hq, hrr] at hj ⊢
  rw [hm]
  -- the two regimes of a multiple j k
  have lo : ∀ t, dist (k * q + r) ((q - t) * k) = k * t + r → True := fun _ _ => trivial
  have dlo : ∀ j t, j + t = q → dist (k * q + r) (j * k) = k * t + r := by
    intro j t e
    rw [← e, Nat.mul_add, Nat.add_assoc, Nat.mul_comm j k]; exact dist_add_left _ _
  have dhi : ∀ t, dist (k * q + r) ((q + 1 + t) * k) = k * t + (k - r) := by
    intro t
    have e : (q + 1 + t) * k = k * q + r + (k * t + (k - r)) := by
      rw [Nat.mul_comm, Nat.mul_add, Nat.mul_succ, Nat.add_assoc (k * q) r, Nat.add_comm (k * t) (k - r),
        ← Nat.add_assoc r, Nat.add_comm r (k - r), FRC.Nat.sub_add_cancel (Nat.le_of_lt hr), Nat.add_assoc]
    rw [e]; exact dist_add_right _ _
  have hlt : ∀ t, 0 < t → r < k * t + r := fun t ht0 =>
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (Nat.mul_pos hk ht0)) (Nat.le_refl _)
  have hlt2 : ∀ t, 0 < t → k - r < k * t + (k - r) := fun t ht0 =>
    Nat.lt_add_of_pos_left (Nat.mul_pos hk ht0)
  exact match Nat.lt_or_ge k (2 * r) with
    | Or.inl hup => by
        -- rpos = q + 1, distance k − r
        rw [ite_eq_left hup] at hj ⊢
        rw [show (q + 1) * k = (q + 1 + 0) * k from rfl, dhi 0, Nat.mul_zero, Nat.zero_add]
        have hkr : k - r < r := FRC.Nat.sub_lt_of_lt_add (by rw [← Nat.two_mul]; exact hup) (Nat.le_of_lt hr)
        exact match Nat.lt_or_ge q j with
          | Or.inl hqj => by
              have h1 : q + 1 ≤ j := hqj
              have e1 : j = q + 1 + (j - (q + 1)) := (FRC.Nat.add_sub_of_le h1).symm
              have ht0 : 0 < j - (q + 1) := Nat.pos_of_ne_zero (fun e0 => hj (by rw [e1, e0]))
              rw [e1, dhi]; exact hlt2 _ ht0
          | Or.inr hjq => by
              rw [dlo j (q - j) (FRC.Nat.add_sub_of_le hjq)]
              exact Nat.lt_of_lt_of_le hkr (Nat.le_add_left _ _)
    | Or.inr hdn => by
        -- rpos = q, distance r
        rw [ite_eq_right (Nat.not_lt.mpr hdn), Nat.add_zero] at hj ⊢
        rw [dlo q 0 (Nat.add_zero q), Nat.mul_zero, Nat.zero_add]
        have h2r : 2 * r < k := Nat.lt_of_le_of_ne hdn ht
        have hrk : r < k - r := by
          apply FRC.Nat.le_sub_of_add_le
          show r + 1 + r ≤ k
          rw [Nat.add_right_comm r 1 r, ← Nat.two_mul]; exact h2r
        exact match Nat.lt_or_ge q j with
          | Or.inl hqj => by
              have e1 : j = q + 1 + (j - (q + 1)) := (FRC.Nat.add_sub_of_le hqj).symm
              rw [e1, dhi]; exact Nat.lt_of_lt_of_le hrk (Nat.le_add_left _ _)
          | Or.inr hjq => by
              have ht0 : 0 < q - j := Nat.pos_of_ne_zero (fun e0 => hj (by
                have := FRC.Nat.add_sub_of_le hjq; rw [e0, Nat.add_zero] at this; exact this))
              rw [dlo j (q - j) (FRC.Nat.add_sub_of_le hjq)]; exact hlt _ ht0

/-- Off a tie the laboratory's rule is odd: `R(−m) = −R(m)`. -/
theorem round_odd {k : Nat} (hk : 0 < k) (m : Nat) (ht : 2 * (m % k) ≠ k) : rneg k m = rpos k m := by
  have hr := (dm_spec hk m).2
  rw [dm_snd hk] at ht
  unfold rneg rpos
  generalize (dm k m).1 = q
  generalize hrr : (dm k m).2 = r at hr ht
  congr 1
  exact match Nat.decEq r 0 with
    | isTrue e => by rw [ite_eq_left e, e, Nat.mul_zero, ite_eq_right (Nat.not_lt_zero k)]
    | isFalse e => by
        rw [ite_eq_right e]
        have hs := two_sub_add (Nat.le_of_lt hr)
        exact match Nat.lt_or_ge k (2 * r) with
          | Or.inl hup => by
              rw [ite_eq_left hup, ite_eq_right]
              intro h1
              have h2 : k + 2 * r < 2 * (k - r) + 2 * r := Nat.add_lt_add_right h1 _
              rw [hs] at h2
              exact Nat.lt_irrefl _ (Nat.lt_trans (Nat.add_lt_add_left hup k) h2)
          | Or.inr hdn => by
              rw [ite_eq_right (Nat.not_lt.mpr hdn), ite_eq_left]
              have h2r : 2 * r < k := Nat.lt_of_le_of_ne hdn ht
              have h2 : k + 2 * r < 2 * (k - r) + 2 * r := by rw [hs]; exact Nat.add_lt_add_left h2r k
              exact Nat.lt_of_add_lt_add_right h2

/-! ## 42:F3 — completeness of the decision -/

/-- The orbit of `z` under a self-map `f` of the codes. -/
def orb (f : Nat → Nat) (z : Nat) : Nat → Nat
  | 0 => z
  | t + 1 => f (orb f z t)

theorem inside_or_escape (W : Nat) (f : Nat → Nat) (z : Nat) :
    ∀ T, (∀ t, t ≤ T → orb f z t < W) ∨ (∃ t, t ≤ T ∧ W ≤ orb f z t)
  | 0 => match Nat.lt_or_ge (orb f z 0) W with
    | Or.inl h => Or.inl (fun t ht => by rw [Nat.eq_zero_of_le_zero ht]; exact h)
    | Or.inr h => Or.inr ⟨0, Nat.le_refl 0, h⟩
  | T + 1 => match inside_or_escape W f z T with
    | Or.inr ⟨t, ht, h⟩ => Or.inr ⟨t, Nat.le_succ_of_le ht, h⟩
    | Or.inl hall => match Nat.lt_or_ge (orb f z (T + 1)) W with
      | Or.inl h => Or.inl (fun t ht => match Nat.lt_or_eq_of_le ht with
        | Or.inl h1 => hall t (Nat.le_of_lt_succ h1)
        | Or.inr h1 => by rw [h1]; exact h)
      | Or.inr h => Or.inr ⟨T + 1, Nat.le_refl _, h⟩

theorem search (g : Nat → Nat) (v : Nat) : ∀ N, (∃ i, i < N ∧ g i = v) ∨ (∀ i, i < N → g i ≠ v)
  | 0 => Or.inr (fun i hi => absurd hi (Nat.not_lt_zero i))
  | N + 1 => match search g v N with
    | Or.inl ⟨i, hi, e⟩ => Or.inl ⟨i, Nat.lt_succ_of_lt hi, e⟩
    | Or.inr hne => match Nat.decEq (g N) v with
      | isTrue e => Or.inl ⟨N, Nat.lt_succ_self N, e⟩
      | isFalse e => Or.inr (fun i hi => match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
        | Or.inl h1 => hne i h1
        | Or.inr h1 => by rw [h1]; exact e)

theorem collision (g : Nat → Nat) : ∀ N,
    (∀ i j, i < N → j < N → g i = g j → i = j) ∨ (∃ i j, i < j ∧ j < N ∧ g i = g j)
  | 0 => Or.inl (fun i _ hi => absurd hi (Nat.not_lt_zero i))
  | N + 1 => match collision g N with
    | Or.inr ⟨i, j, hij, hj, e⟩ => Or.inr ⟨i, j, hij, Nat.lt_succ_of_lt hj, e⟩
    | Or.inl hinj => match search g (g N) N with
      | Or.inl ⟨i, hi, e⟩ => Or.inr ⟨i, N, hi, Nat.lt_succ_self N, e⟩
      | Or.inr hne => Or.inl (fun i j hi hj e => match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi),
          Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
        | Or.inl hi', Or.inl hj' => hinj i j hi' hj' e
        | Or.inl hi', Or.inr hj' => absurd (by rw [← hj']; exact e) (hne i hi')
        | Or.inr hi', Or.inl hj' => absurd (by rw [← hi']; exact e.symm) (hne j hj')
        | Or.inr hi', Or.inr hj' => by rw [hi', hj'])

theorem orb_shift (f : Nat → Nat) (z : Nat) {i j : Nat} (e : orb f z i = orb f z j) :
    ∀ s, orb f z (i + s) = orb f z (j + s)
  | 0 => e
  | s + 1 => by show f (orb f z (i + s)) = f (orb f z (j + s)); rw [orb_shift f z e s]

theorem periodic_inside (W : Nat) (f : Nat → Nat) (z : Nat) {i j : Nat} (hij : i < j)
    (e : orb f z i = orb f z j) (hin : ∀ t, t ≤ j → orb f z t < W) : ∀ T, ∀ t, t ≤ T → orb f z t < W
  | 0 => fun t ht => hin t (Nat.le_trans ht (Nat.zero_le j))
  | T + 1 => fun t ht => match Nat.lt_or_eq_of_le ht with
    | Or.inl h1 => periodic_inside W f z hij e hin T t (Nat.le_of_lt_succ h1)
    | Or.inr h1 => match Nat.lt_or_ge j (T + 1) with
      | Or.inr hjT => hin t (by rw [h1]; exact hjT)
      | Or.inl hjT => by
          have e1 : j + (T + 1 - j) = T + 1 := FRC.Nat.add_sub_of_le (Nat.le_of_lt hjT)
          have h2 : i + (T + 1 - j) < j + (T + 1 - j) := Nat.add_lt_add_right hij _
          rw [e1] at h2
          rw [h1, ← e1, ← orb_shift f z e]
          exact periodic_inside W f z hij e hin T _ (Nat.le_of_lt_succ h2)

/-- 42:F3 — **completeness.** On a plane of `W = r²` cells, the orbit of every parameter under any step either
escapes within `W` steps, or returns to one of its points within `W` steps, and then never escapes. -/
theorem completeness (W : Nat) (f : Nat → Nat) (z : Nat) :
    (∃ t, t ≤ W ∧ W ≤ orb f z t) ∨
    ((∃ i j, i < j ∧ j ≤ W ∧ orb f z i = orb f z j) ∧ ∀ t, orb f z t < W) :=
  match inside_or_escape W f z W with
  | Or.inr h => Or.inl h
  | Or.inl hall => match collision (orb f z) (W + 1) with
    | Or.inl hinj => absurd (FRC.Logic.no_mirror (Nat.lt_succ_self W) (orb f z)
        (fun i hi => hall i (Nat.le_of_lt_succ hi)) hinj) (fun h => h)
    | Or.inr ⟨i, j, hij, hj, e⟩ => Or.inr ⟨⟨i, j, hij, Nat.le_of_lt_succ hj, e⟩, fun t =>
        periodic_inside W f z hij e (fun t ht => hall t (Nat.le_trans ht (Nat.le_of_lt_succ hj))) t t (Nat.le_refl t)⟩

/-! ## 42:F4 — the symmetries of the picture -/

section register
variable {n : Nat} [Pos n]

/-- The magnitude of the balanced reading of a state of a register of `n = 2N + 1` states. -/
def mag (N : Nat) (u : Shell n) : Nat := if u.val ≤ N then u.val else n - u.val

/-- The laboratory's rounding `R` on the balanced reading, read back in the register. -/
def rnd (N k : Nat) (u : Shell n) : Shell n :=
  if u.val ≤ N then Shell.ofNat (rpos k u.val) else -Shell.ofNat (rneg k (n - u.val))

/-- One step of the quadratic family: `(x, y) ↦ (R(x² − y²) + a, R(2xy) + b)`. -/
def step (N k : Nat) (c z : Shell n × Shell n) : Shell n × Shell n :=
  (rnd N k (z.1 * z.1 + -(z.2 * z.2)) + c.1, rnd N k ((1 + 1) * z.1 * z.2) + c.2)

/-- The orbit of the parameter `c`, started at `c`. -/
def porb (N k : Nat) (c : Shell n × Shell n) : Nat → Shell n × Shell n
  | 0 => c
  | t + 1 => step N k c (porb N k c t)

/-- The escape test: a coordinate of magnitude above `H`. -/
def out (N H : Nat) (z : Shell n × Shell n) : Prop := H < mag N z.1 ∨ H < mag N z.2

theorem sub_sub_self' {v : Nat} (h : v ≤ n) : n - (n - v) = v := by
  have e := FRC.Nat.add_sub_cancel_left (n - v) v
  rw [FRC.Nat.sub_add_cancel h] at e; exact e

theorem val_neg_pos (u : Shell n) (h : 0 < u.val) : (-u).val = n - u.val := by
  rw [Shell.val_neg]; exact FRC.Nat.mod_eq_of_lt (Nat.sub_lt Pos.pos h)

theorem eq_zero_of_val (u : Shell n) (h : u.val = 0) : u = 0 := Shell.ext (by rw [h]; rfl)

/-- Above the window: a state with `N < u.val` has `n − u.val ≤ N`. -/
theorem neg_le {N : Nat} (hn : n = 2 * N + 1) (u : Shell n) (h : N < u.val) : n - u.val ≤ N := by
  apply FRC.Nat.sub_le_of_le_add
  generalize u.val = v at h ⊢
  rw [hn, Nat.two_mul, Nat.add_assoc]; exact Nat.add_le_add_left h N

/-- In the window: a state with `u.val ≤ N` has `N < n − u.val`. -/
theorem neg_gt {N : Nat} (hn : n = 2 * N + 1) (u : Shell n) (h : u.val ≤ N) : ¬ (n - u.val ≤ N) := by
  apply Nat.not_le.mpr
  apply FRC.Nat.le_sub_of_add_le
  generalize u.val = v at h ⊢
  rw [hn, Nat.two_mul, Nat.add_right_comm]; exact Nat.add_le_add_left h (N + 1)

theorem mag_neg {N : Nat} (hn : n = 2 * N + 1) (u : Shell n) : mag N (-u) = mag N u := by
  exact match Nat.decEq u.val 0 with
    | isTrue h0 => by rw [eq_zero_of_val u h0, Shell.neg_zero]
    | isFalse h0 => by
        have hv := val_neg_pos u (Nat.pos_of_ne_zero h0)
        unfold mag; rw [hv]
        exact match Nat.lt_or_ge N u.val with
          | Or.inr hle => by rw [ite_eq_right (neg_gt hn u hle), ite_eq_left hle, sub_sub_self' (Nat.le_of_lt u.lt)]
          | Or.inl hgt => by rw [ite_eq_left (neg_le hn u hgt), ite_eq_right (Nat.not_le.mpr hgt)]

/-- The balanced reading of `−u` is `−(reading of u)`: the sign flips, for `u ≠ 0`. -/
theorem label_flip {N : Nat} (hn : n = 2 * N + 1) (u : Shell n) (h0 : u ≠ 0) : ((-u).val ≤ N ↔ ¬ u.val ≤ N) := by
  have hp : 0 < u.val := Nat.pos_of_ne_zero (fun e => h0 (eq_zero_of_val u e))
  rw [val_neg_pos u hp]
  exact ⟨fun h1 h2 => neg_gt hn u h2 h1, fun h1 => neg_le hn u (Nat.lt_of_not_le h1)⟩

theorem rnd_zero (N k : Nat) : rnd N k (0 : Shell n) = 0 := by
  unfold rnd
  rw [ite_eq_left (show (0 : Shell n).val ≤ N from Nat.zero_le N)]
  show Shell.ofNat (0 + (if k < 2 * 0 then 1 else 0)) = 0
  rw [ite_eq_right (Nat.not_lt_zero k)]; rfl

/-- The rounding commutes with the reflection `u ↦ −u` off a tie of the magnitude. -/
theorem rnd_odd {N k : Nat} (hn : n = 2 * N + 1) (hk : 0 < k) (u : Shell n) (ht : 2 * (mag N u % k) ≠ k) :
    rnd N k (-u) = -rnd N k u := by
  exact match Nat.decEq u.val 0 with
    | isTrue h0 => by rw [eq_zero_of_val u h0, Shell.neg_zero, rnd_zero, Shell.neg_zero]
    | isFalse h0 => by
        have hv := val_neg_pos u (Nat.pos_of_ne_zero h0)
        unfold mag at ht
        unfold rnd; rw [hv]
        exact match Nat.lt_or_ge N u.val with
          | Or.inr hle => by
              rw [ite_eq_left hle] at ht
              rw [ite_eq_right (neg_gt hn u hle), ite_eq_left hle, sub_sub_self' (Nat.le_of_lt u.lt), round_odd hk _ ht]
          | Or.inl hgt => by
              rw [ite_eq_right (Nat.not_le.mpr hgt)] at ht
              rw [ite_eq_left (neg_le hn u hgt), ite_eq_right (Nat.not_le.mpr hgt), Shell.neg_neg, round_odd hk _ ht]

/-- One step of the reflected parameter is the reflected step. -/
theorem step_reflect (N k : Nat) (c : Shell n × Shell n) (x y : Shell n)
    (h : rnd N k (-((1 + 1) * x * y)) = -rnd N k ((1 + 1) * x * y)) :
    step N k (c.1, -c.2) (x, -y) = ((step N k c (x, y)).1, -(step N k c (x, y)).2) := by
  show (rnd N k (x * x + -(-y * -y)) + c.1, rnd N k ((1 + 1) * x * -y) + -c.2)
    = (rnd N k (x * x + -(y * y)) + c.1, -(rnd N k ((1 + 1) * x * y) + c.2))
  rw [Shell.neg_mul_neg, ← Shell.mul_neg, h, Shell.neg_add_rev]

theorem porb_reflect (N k : Nat) (c : Shell n × Shell n) (T : Nat)
    (hodd : ∀ t, t < T → rnd N k (-((1 + 1) * (porb N k c t).1 * (porb N k c t).2))
      = -rnd N k ((1 + 1) * (porb N k c t).1 * (porb N k c t).2)) :
    ∀ t, t ≤ T → porb N k (c.1, -c.2) t = ((porb N k c t).1, -(porb N k c t).2)
  | 0, _ => rfl
  | t + 1, h => by
    show step N k (c.1, -c.2) (porb N k (c.1, -c.2) t) = ((step N k c (porb N k c t)).1, -(step N k c (porb N k c t)).2)
    rw [porb_reflect N k c T hodd t (Nat.le_of_succ_le h)]
    exact step_reflect N k c _ _ (hodd t (Nat.lt_of_succ_le h))

theorem out_reflect {N : Nat} (hn : n = 2 * N + 1) (H : Nat) (x y : Shell n) : out N H (x, -y) ↔ out N H (x, y) := by
  show (H < mag N x ∨ H < mag N (-y)) ↔ (H < mag N x ∨ H < mag N y)
  rw [mag_neg hn y]

theorem sg1 (A B : Shell n) :
    (((1 + 1) * A) * -B) = -(((1 + 1) * A) * B) :=
  Shell.Frame.RE.sound (Shell.Frame.look [A, B])
    (.mul (.mul (.add .one .one) (.var 0)) (.neg (.var 1)))
    (.neg (.mul (.mul (.add .one .one) (.var 0)) (.var 1))) (by decide +kernel)

theorem sg2 (A B : Shell n) :
    (((1 + 1) * -A) * B) = -(((1 + 1) * A) * B) :=
  Shell.Frame.RE.sound (Shell.Frame.look [A, B])
    (.mul (.mul (.add .one .one) (.neg (.var 0))) (.var 1))
    (.neg (.mul (.mul (.add .one .one) (.var 0)) (.var 1))) (by decide +kernel)

theorem sg3 (A B : Shell n) :
    (((1 + 1) * -A) * -B) = (((1 + 1) * A) * B) :=
  Shell.Frame.RE.sound (Shell.Frame.look [A, B])
    (.mul (.mul (.add .one .one) (.neg (.var 0))) (.neg (.var 1)))
    (.mul (.mul (.add .one .one) (.var 0)) (.var 1)) (by decide +kernel)


/-- A state is `±ofNat` of its magnitude. -/
theorem signed {N : Nat} (hn : n = 2 * N + 1) (u : Shell n) : u = Shell.ofNat (mag N u) ∨ u = -Shell.ofNat (mag N u) := by
  unfold mag
  exact match Nat.lt_or_ge N u.val with
    | Or.inr hle => Or.inl (by rw [ite_eq_left hle]; exact (Shell.ofNat_val u).symm)
    | Or.inl hgt => Or.inr (by
        rw [ite_eq_right (Nat.not_le.mpr hgt)]
        apply Shell.eq_neg_of_add_eq_zero
        conv => lhs; arg 1; rw [← Shell.ofNat_val u]
        rw [Shell.Frame.ofNat_add, FRC.Nat.add_sub_of_le (Nat.le_of_lt u.lt), Shell.Frame.ofNat_self])

theorem mag_ofNat {N : Nat} (hn : n = 2 * N + 1) {M : Nat} (h : M ≤ N) : mag N (Shell.ofNat M : Shell n) = M := by
  have hM : M < n := by rw [hn, Nat.two_mul, Nat.add_assoc]; exact Nat.lt_of_le_of_lt h (Nat.lt_add_of_pos_right (Nat.succ_pos N))
  have hv : (Shell.ofNat M : Shell n).val = M := FRC.Nat.mod_eq_of_lt hM
  unfold mag; rw [hv, ite_eq_left h]

/-- Under the realisation bound the product `2xy` has the even magnitude `2|x||y|`. -/
theorem mag_prod {N : Nat} (hn : n = 2 * N + 1) (x y : Shell n) (hb : 2 * (mag N x * mag N y) ≤ N) :
    mag N ((1 + 1) * x * y) = 2 * (mag N x * mag N y) := by
  have hP : (1 + 1 : Shell n) * Shell.ofNat (mag N x) * Shell.ofNat (mag N y) = Shell.ofNat (2 * (mag N x * mag N y)) := by
    show ((Shell.ofNat 1 : Shell n) + Shell.ofNat 1) * Shell.ofNat (mag N x) * Shell.ofNat (mag N y) = _
    rw [Shell.Frame.ofNat_add, Shell.Frame.ofNat_mul, Shell.Frame.ofNat_mul, FRC.Nat.mul_assoc]
  have cases : (1 + 1 : Shell n) * x * y = Shell.ofNat (2 * (mag N x * mag N y)) ∨
      (1 + 1 : Shell n) * x * y = -Shell.ofNat (2 * (mag N x * mag N y)) := by
    rw [← hP]
    exact match signed hn x, signed hn y with
      | Or.inl ex, Or.inl ey => Or.inl (by conv => lhs; rw [ex, ey])
      | Or.inl ex, Or.inr ey => Or.inr (by conv => lhs; rw [ex, ey]
                                           exact sg1 _ _)
      | Or.inr ex, Or.inl ey => Or.inr (by conv => lhs; rw [ex, ey]
                                           exact sg2 _ _)
      | Or.inr ex, Or.inr ey => Or.inl (by conv => lhs; rw [ex, ey]
                                           exact sg3 _ _)
  exact match cases with
    | Or.inl e => by rw [e, mag_ofNat hn hb]
    | Or.inr e => by rw [e, mag_neg hn, mag_ofNat hn hb]

/-- 42:F4 (b), `κ` odd — the orbit of `(a, −b)` is the reflection of the orbit of `(a, b)`, and the escape test is
invariant, so `P(a, −b) = P(a, b)`. -/
theorem reflect_odd {N k : Nat} (hn : n = 2 * N + 1) (hk : k % 2 = 1) (c : Shell n × Shell n) (t : Nat) :
    porb N k (c.1, -c.2) t = ((porb N k c t).1, -(porb N k c t).2) := by
  have hk0 : 0 < k := Nat.pos_of_ne_zero (fun e => by rw [e] at hk; exact absurd hk (by decide))
  exact porb_reflect N k c t (fun s _ => rnd_odd hn hk0 _ (no_ties_odd hk _)) t (Nat.le_refl t)

/-- 42:F4 (b), `κ ≡ 2 (mod 4)` — under the realisation bound `2H² ≤ N` the reflection holds up to the escape. -/
theorem reflect_two {N k H : Nat} (hn : n = 2 * N + 1) (hk : k % 4 = 2) (hH : 2 * (H * H) ≤ N) (c : Shell n × Shell n)
    (T : Nat) (hin : ∀ t, t < T → ¬ out N H (porb N k c t)) :
    ∀ t, t ≤ T → porb N k (c.1, -c.2) t = ((porb N k c t).1, -(porb N k c t).2) := by
  have hk0 : 0 < k := Nat.pos_of_ne_zero (fun e => by rw [e] at hk; exact absurd hk (by decide))
  refine porb_reflect N k c T (fun s hs => ?_)
  have h1 : ¬ (H < mag N (porb N k c s).1) := fun e => hin s hs (Or.inl e)
  have h2 : ¬ (H < mag N (porb N k c s).2) := fun e => hin s hs (Or.inr e)
  have hb : 2 * (mag N (porb N k c s).1 * mag N (porb N k c s).2) ≤ N :=
    Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.not_lt.mp h1) (Nat.not_lt.mp h2))) hH
  apply rnd_odd hn hk0
  rw [mag_prod hn _ _ hb]
  exact no_ties_even hk _

end register

/-- 42:F4 (a) — the half class of the drive: `g⁻²ᵏ x = −x`, so `D_g^{2κ}` maps the picture `P(a, b)` to
`P(−a, −b)`. -/
theorem half_class {p κ : Nat} [Pos p] {g g' : Shell p} (F : Shell.Frame p κ g) (hg : g * g' = 1) (x : Shell p) :
    g' ^ (2 * κ) * x = -x := by
  have h1 : g' ^ (2 * κ) * g ^ (2 * κ) = 1 := by rw [← Shell.mul_pow, Shell.mul_comm g' g, hg, Shell.one_pow]
  rw [F.half_period] at h1
  have h2 : -(g' ^ (2 * κ)) = 1 := by rw [← Shell.mul_one (g' ^ (2 * κ)), Shell.mul_neg]; exact h1
  have h3 : g' ^ (2 * κ) = -1 := by rw [← Shell.neg_neg (g' ^ (2 * κ)), h2]
  rw [h3, Shell.neg_one_mul]

/-! ## 42:F5 — the one-to-one window -/

section window
variable {p : Nat} [Pos p]

theorem rd_id (A A2 B B2 W I : Shell p) :
    (((A + -W) + ((B + -W) * I)) + -((A2 + -W) + ((B2 + -W) * I))) = ((A + -A2) + ((B + -B2) * I)) :=
  Shell.Frame.RE.sound (Shell.Frame.look [A, A2, B, B2, W, I])
    (.add (.add (.add (.var 0) (.neg (.var 4))) (.mul (.add (.var 2) (.neg (.var 4))) (.var 5))) (.neg (.add (.add (.var 1) (.neg (.var 4))) (.mul (.add (.var 3) (.neg (.var 4))) (.var 5)))))
    (.add (.add (.var 0) (.neg (.var 1))) (.mul (.add (.var 2) (.neg (.var 3))) (.var 5))) (by decide +kernel)

theorem off_id (A T A2 : Shell p) :
    (((A + T) + -A2) + -T) = (A + -A2) :=
  Shell.Frame.RE.sound (Shell.Frame.look [A, T, A2])
    (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.var 1)))
    (.add (.var 0) (.neg (.var 2))) (by decide +kernel)

theorem neg_sub_id (X D : Shell p) :
    (0 + -(X + -D)) = (D + -X) :=
  Shell.Frame.RE.sound (Shell.Frame.look [X, D])
    (.add .zero (.neg (.add (.var 0) (.neg (.var 1)))))
    (.add (.var 1) (.neg (.var 0))) (by decide +kernel)


/-- The reading `(a, b) ↦ a + b i` of the window `|a|, |b| ≤ w`, with offsets `a + w`, `b + w` in `[0, 2w]`. -/
def rd (w : Nat) (i : Shell p) (a b : Nat) : Shell p :=
  (Shell.ofNat a + -Shell.ofNat w) + (Shell.ofNat b + -Shell.ofNat w) * i

/-- The reading of the doubled window `|d|, |e| ≤ 2w`, with offsets in `[0, 4w]`. -/
def rdD (w : Nat) (i : Shell p) (d e : Nat) : Shell p :=
  (Shell.ofNat d + -Shell.ofNat (2 * w)) + (Shell.ofNat e + -Shell.ofNat (2 * w)) * i

theorem ofNat_sub' {x y : Nat} (h : y ≤ x) : (Shell.ofNat (x - y) : Shell p) = Shell.ofNat x + -Shell.ofNat y := by
  have e : (Shell.ofNat (x - y) : Shell p) + Shell.ofNat y = Shell.ofNat x := by
    rw [Shell.Frame.ofNat_add, FRC.Nat.sub_add_cancel h]
  rw [← e, Shell.add_assoc, Shell.add_neg, Shell.add_zero]

theorem eq_of_sub_zero {x y : Shell p} (h : x + -y = 0) : x = y := by
  have e : x + -y + y = 0 + y := by rw [h]
  rw [Shell.add_assoc, Shell.neg_add, Shell.add_zero, Shell.zero_add] at e; exact e

theorem four_w (w : Nat) : 4 * w = 2 * w + 2 * w := by rw [← FRC.Nat.add_mul]

/-- A point of the doubled window as a difference of two points of the window. -/
theorem split (w d : Nat) (hd : d ≤ 4 * w) : ∃ a a', a ≤ 2 * w ∧ a' ≤ 2 * w ∧
    (Shell.ofNat a + -Shell.ofNat a' : Shell p) = Shell.ofNat d + -Shell.ofNat (2 * w) ∧ (a = a' → d = 2 * w) :=
  match Nat.lt_or_ge d (2 * w) with
  | Or.inl hlt =>
    have h1 : 1 ≤ 2 * w - d := FRC.Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hlt)
    ⟨0, 2 * w - d, Nat.zero_le _, Nat.sub_le _ _, by rw [ofNat_sub' (Nat.le_of_lt hlt)]; exact neg_sub_id _ _,
      fun e => absurd (show 1 ≤ 0 by rw [← e] at h1; exact h1) (by decide)⟩
  | Or.inr hge => ⟨d - 2 * w, 0, FRC.Nat.sub_le_of_le_add (by rw [← four_w]; exact hd), Nat.zero_le _, by
        rw [ofNat_sub' hge]; show _ = Shell.ofNat d + -Shell.ofNat (2 * w)
        rw [show (Shell.ofNat 0 : Shell p) = 0 from rfl, Shell.neg_zero, Shell.add_zero],
      fun e => by have := FRC.Nat.sub_add_cancel hge; rw [e, Nat.zero_add] at this; exact this.symm⟩

/-- 42:F5 — **the one-to-one window.** The reading `(a, b) ↦ a + b i` is one-to-one on the window `|a|, |b| ≤ w`
exactly when no pair `(d, e) ≠ (0, 0)` with `|d|, |e| ≤ 2w` has `d + e i = 0`. -/
theorem window_criterion (w : Nat) (i : Shell p) :
    (∀ a b a' b', a ≤ 2 * w → b ≤ 2 * w → a' ≤ 2 * w → b' ≤ 2 * w → rd w i a b = rd w i a' b' → a = a' ∧ b = b') ↔
    (∀ d e, d ≤ 4 * w → e ≤ 4 * w → rdD w i d e = 0 → d = 2 * w ∧ e = 2 * w) := by
  constructor
  · intro hI d e hd he h0
    obtain ⟨a, a', ha, ha', hda, ia⟩ := split (p := p) w d hd
    obtain ⟨b, b', hb, hb', hdb, ib⟩ := split (p := p) w e he
    have hrd : rd w i a b = rd w i a' b' := by
      apply eq_of_sub_zero
      unfold rd; rw [rd_id, hda, hdb]; exact h0
    obtain ⟨e1, e2⟩ := hI a b a' b' ha hb ha' hb' hrd
    exact ⟨ia e1, ib e2⟩
  · intro hK a b a' b' ha hb ha' hb' hrd
    have la : a' ≤ a + 2 * w := Nat.le_trans ha' (Nat.le_add_left _ _)
    have lb : b' ≤ b + 2 * w := Nat.le_trans hb' (Nat.le_add_left _ _)
    have bd : ∀ x x', x ≤ 2 * w → x + 2 * w - x' ≤ 4 * w := fun x x' hx => by
      rw [four_w]; exact Nat.le_trans (Nat.sub_le _ _) (Nat.add_le_add_right hx _)
    have dx : ∀ x x', x' ≤ x + 2 * w →
        (Shell.ofNat (x + 2 * w - x') : Shell p) + -Shell.ofNat (2 * w) = Shell.ofNat x + -Shell.ofNat x' := by
      intro x x' hx
      rw [ofNat_sub' hx, ← Shell.Frame.ofNat_add, off_id]
    have h0 : rdD w i (a + 2 * w - a') (b + 2 * w - b') = 0 := by
      unfold rdD; rw [dx a a' la, dx b b' lb, ← rd_id _ _ _ _ (Shell.ofNat w) i]
      show rd w i a b + -rd w i a' b' = 0
      rw [hrd, Shell.add_neg]
    obtain ⟨e1, e2⟩ := hK _ _ (bd a a' ha) (bd b b' hb) h0
    have cancel : ∀ x x', x' ≤ x + 2 * w → x + 2 * w - x' = 2 * w → x = x' := fun x x' hx e => by
      have := FRC.Nat.sub_add_cancel hx
      rw [e, Nat.add_comm (2 * w) x'] at this
      exact (FRC.Nat.add_right_cancel this).symm
    exact ⟨cancel a a' la e1, cancel b b' lb e2⟩

end window

/-! ## 42:F6 — the precession positions -/

/-- `(D x) mod (D y) = D (x mod y)`. -/
theorem mod_mul_left' (D x y : Nat) (hD : 0 < D) (hy : 0 < y) : (D * x) % (D * y) = D * (x % y) := by
  obtain ⟨q, hq⟩ := FRC.Nat.mod_spec y hy x
  have hr : x % y < y := FRC.Nat.mod_lt' x hy
  have hdr : D * (x % y) < D * y := by
    have h := FRC.Nat.mul_lt_mul_of_lt_of_pos hr hD
    rw [Nat.mul_comm (x % y) D, Nat.mul_comm y D] at h; exact h
  apply FRC.Nat.mod_unique hdr
  calc D * x = D * (y * q + x % y) := by rw [← hq]
    _ = D * (y * q) + D * (x % y) := Nat.mul_add D (y * q) (x % y)
    _ = D * y * q + D * (x % y) := by rw [FRC.Nat.mul_assoc]

/-- The advance of the drive per cycle of the host's counter, `4S mod 4κ`, and the position after `k` cycles. -/
def advance (κ S : Nat) : Nat := (4 * S) % (4 * κ)
def position (κ S k : Nat) : Nat := (k * advance κ S) % (4 * κ)

/-- 42:F6 — **the precession positions.** With `d = gcd(κ, S)` given by `κ = d κ'`, `S = d S'` and a Bezout certificate
`a S' = b κ' + 1`: the advance is `(Ω − 1) mod 4κ = 4S mod 4κ`; the positions are the multiples `4d m`, `m < κ'`, each
reached within `κ'` cycles; the precession closes after exactly `κ' = κ/d` cycles; it meets the quarter class `κ`
exactly when `4d ∣ κ`, and the half class `2κ` exactly when `2d ∣ κ`. -/
theorem precession_positions (κ' S' d a b : Nat) (hd : 0 < d) (hk : 0 < κ') (hbz : a * S' = b * κ' + 1) :
    ((4 * (d * S') + 1) - 1) % (4 * (d * κ')) = advance (d * κ') (d * S') ∧
    (∀ k, position (d * κ') (d * S') k = 4 * d * ((k * S') % κ')) ∧
    (∀ m, m < κ' → ∃ k, k < κ' ∧ position (d * κ') (d * S') k = 4 * d * m) ∧
    (position (d * κ') (d * S') κ' = 0 ∧ ∀ k, 0 < k → k < κ' → position (d * κ') (d * S') k ≠ 0) ∧
    ((∃ k, position (d * κ') (d * S') k = d * κ') ↔ ∃ e, d * κ' = 4 * d * e) ∧
    ((∃ k, position (d * κ') (d * S') k = 2 * (d * κ')) ↔ ∃ e, d * κ' = 2 * d * e) := by
  have h4d : 0 < 4 * d := Nat.mul_pos (by decide) hd
  have hL : 0 < 4 * (d * κ') := Nat.mul_pos (by decide) (Nat.mul_pos hd hk)
  have pf : ∀ k, position (d * κ') (d * S') k = 4 * d * ((k * S') % κ') := by
    intro k
    unfold position advance
    rw [FRC.Nat.mul_mod_mod k (4 * (d * S')) (4 * (d * κ')) hL]
    have e1 : k * (4 * (d * S')) = 4 * d * (k * S') := by
      rw [FRC.Nat.mul_left_comm k 4, FRC.Nat.mul_left_comm k d, ← FRC.Nat.mul_assoc 4 d]
    rw [e1, ← FRC.Nat.mul_assoc 4 d κ', mod_mul_left' (4 * d) _ _ h4d hk]
  have key : ∀ m, m * a * S' = κ' * (m * b) + m := fun m => by
    rw [FRC.Nat.mul_assoc, hbz, Nat.mul_succ, ← FRC.Nat.mul_assoc, Nat.mul_comm (m * b) κ']
  have red : ∀ m, m < κ' → (m * a * S') % κ' = m := fun m hm => by
    rw [key, FRC.Nat.add_mul_mod_self_left _ _ _ hk, FRC.Nat.mod_eq_of_lt hm]
  have surj : ∀ m, m < κ' → ∃ k, k < κ' ∧ position (d * κ') (d * S') k = 4 * d * m := fun m hm =>
    ⟨(m * a) % κ', FRC.Nat.mod_lt' _ hk, by
      rw [pf, ← FRC.Nat.mul_mod_left' (m * a) S' κ' hk, red m hm]⟩
  have pos_ne : ∀ r, r ≠ 0 → 4 * d * r ≠ 0 := fun r hr => Nat.ne_of_gt (Nat.mul_pos h4d (Nat.pos_of_ne_zero hr))
  have cancel : ∀ x y, d * x = d * y → x = y := fun x y e => Nat.eq_of_mul_eq_mul_left hd e
  have e4 : ∀ e, 4 * d * e = d * (4 * e) := fun e => by rw [FRC.Nat.mul_assoc, FRC.Nat.mul_left_comm 4 d e]
  have e2 : ∀ e, 2 * d * e = d * (2 * e) := fun e => by rw [FRC.Nat.mul_assoc, FRC.Nat.mul_left_comm 2 d e]
  have lt_mul : ∀ e c, 0 < c * e → 2 ≤ c → e < c * e := fun e c h hc => by
    have he : 0 < e := Nat.pos_of_ne_zero (fun e0 => by rw [e0, Nat.mul_zero] at h; exact Nat.lt_irrefl 0 h)
    have : 2 * e ≤ c * e := Nat.mul_le_mul_right e hc
    rw [Nat.two_mul] at this
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left he) this
  refine ⟨by rw [FRC.Nat.add_sub_cancel]; rfl, pf, surj, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [pf]
    have := FRC.Nat.add_mul_mod_self_left 0 S' κ' hk
    rw [Nat.add_zero] at this; rw [this]; rfl
  · intro k hk0 hkk h0
    rw [pf] at h0
    have hr : (k * S') % κ' = 0 := match Nat.decEq ((k * S') % κ') 0 with
      | isTrue e => e
      | isFalse e => absurd h0 (pos_ne _ e)
    have e1 : (k * a * S') % κ' = 0 := by
      rw [FRC.Nat.mul_assoc, FRC.Nat.mul_left_comm k a S', ← FRC.Nat.mul_mod_mod a (k * S') κ' hk, hr, Nat.mul_zero]; rfl
    rw [red k hkk] at e1
    exact Nat.ne_of_gt hk0 e1
  · intro ⟨k, hk1⟩
    rw [pf] at hk1
    exact ⟨_, hk1.symm⟩
  · intro ⟨e, he⟩
    have hk4 := cancel _ _ (he.trans (e4 e))
    obtain ⟨k, _, hk1⟩ := surj e (by rw [hk4]; exact lt_mul e 4 (by rw [← hk4]; exact hk) (by decide))
    exact ⟨k, by rw [hk1, he]⟩
  · intro ⟨k, hk1⟩
    rw [pf] at hk1
    refine ⟨(k * S') % κ', ?_⟩
    have e3 : 4 * d * ((k * S') % κ') = 2 * (2 * d * ((k * S') % κ')) := by
      rw [← FRC.Nat.mul_assoc, ← FRC.Nat.mul_assoc]
    rw [e3] at hk1
    exact (Nat.eq_of_mul_eq_mul_left (by decide) hk1).symm
  · intro ⟨e, he⟩
    have hk2 := cancel _ _ (he.trans (e2 e))
    obtain ⟨k, _, hk1⟩ := surj e (by rw [hk2]; exact lt_mul e 2 (by rw [← hk2]; exact hk) (Nat.le_refl 2))
    refine ⟨k, ?_⟩
    rw [hk1, he, ← FRC.Nat.mul_assoc, ← FRC.Nat.mul_assoc]


end Picture
end FRC
