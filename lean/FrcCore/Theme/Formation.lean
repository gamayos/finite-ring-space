import FrcCore.Theme.Logic

/-!
# Formation universes, traces and bounded certificates (prototype for 29-finitism, 9 October 2026)

The objects of `29-finitism` (The Undeclared Posit of Potential Infinity) in the core's grammar: a universe of
formations is a finite set of objects `0, …, size − 1` with a formation image `form x`, `none` where formation fails;
a trace is what a completed check reads — `t` mentioned objects and the formation atoms it asserts among them; a check
passes in a universe under a reading of its objects. No imports beyond the logic theme; no axioms.
-/

namespace FRC.Formation

/-- A universe of formations: `size` objects and the formation image `form x` of each (`none`: the act fails at `x`). -/
structure Universe where
  size : Nat
  form : Nat → Option Nat

/-- Closed: every formation image is an object of the universe. -/
def Universe.Closed (U : Universe) : Prop := ∀ x y, x < U.size → U.form x = some y → y < U.size

/-- The trace of a completed check: `t` mentioned objects `0, …, t − 1` and the formation atoms it asserts,
`atom i j = true` reading "the formation image of `i` is `j`". -/
structure Trace where
  t : Nat
  atom : Nat → Nat → Bool

/-- The check passes in `U` under the reading `e`: the mentioned objects are distinct objects of `U` and every asserted
formation holds there. The check reads nothing else (the locality clause of Definition agent). -/
def Passes (T : Trace) (U : Universe) (e : Nat → Nat) : Prop :=
  (∀ i, i < T.t → e i < U.size) ∧
  (∀ i j, i < T.t → j < T.t → e i = e j → i = j) ∧
  (∀ i j, i < T.t → j < T.t → T.atom i j = true → U.form (e i) = some (e j))

/-! ### Theorem idleness — every passed check passes in a finite universe of its trace's size -/

/-- The minimal realization: exactly the trace's objects, each formed to the least object the trace asserts for it. -/
def minimal (T : Trace) : Universe :=
  ⟨T.t, fun i => Logic.leastBelow (fun j => T.atom i j) T.t⟩

/-- 29:C2, 29:C7 — the minimal realization has exactly the trace's `t` objects. -/
theorem minimal_size (T : Trace) : (minimal T).size = T.t := rfl

/-- A passed check asserts at most one image per object: the atoms are functional on the trace. -/
theorem atoms_functional (T : Trace) (U : Universe) (e : Nat → Nat) (h : Passes T U e) :
    ∀ i j j', i < T.t → j < T.t → j' < T.t → T.atom i j = true → T.atom i j' = true → j = j' :=
  fun i j j' hi hj hj' ha ha' =>
    have e1 := h.2.2 i j hi hj ha
    have e2 := h.2.2 i j' hi hj' ha'
    h.2.1 j j' hj hj' (Option.some.inj (e1.symm.trans e2))

/-- 29:C2 — Theorem idleness (the core form): a check that passes anywhere passes in the finite universe of its own
trace, read by the identity: `t(r)` objects suffice. -/
theorem realized (T : Trace) (U : Universe) (e : Nat → Nat) (h : Passes T U e) :
    Passes T (minimal T) (fun i => i) := by
  refine ⟨fun i hi => hi, fun i j _ _ hij => hij, fun i j hi hj ha => ?_⟩
  show Logic.leastBelow (fun k => T.atom i k) T.t = some j
  obtain ⟨y, hy⟩ := Logic.leastBelow_some (fun k => T.atom i k) T.t j hj ha
  have sp := Logic.leastBelow_spec (fun k => T.atom i k) T.t y hy
  rw [hy, atoms_functional T U e h i y j hi sp.1 hj sp.2.1 ha]

/-- 29:C2 — the minimal realization is closed: every image it assigns is one of its objects. -/
theorem minimal_closed (T : Trace) : (minimal T).Closed := fun x y _ hxy =>
  (Logic.leastBelow_spec (fun k => T.atom x k) T.t y hxy).1

/-! ### Corollary symmetry (the bound clause) — padding: the check passes in universes of every larger size -/

/-- `U` with `k` fresh objects appended, formation failing at each. -/
def pad (U : Universe) (k : Nat) : Universe :=
  ⟨U.size + k, fun x => if x < U.size then U.form x else none⟩

theorem pad_size (U : Universe) (k : Nat) : (pad U k).size = U.size + k := rfl

theorem pad_form (U : Universe) (k x : Nat) (hx : x < U.size) : (pad U k).form x = U.form x := by
  show (if x < U.size then U.form x else none) = U.form x
  rw [ite_eq_left hx]

/-- 29:C4 — Corollary symmetry, the bound: a passed check passes unchanged after padding by any number of formations,
so for every `B` there is a realizing universe of more than `B` objects and the passing entails no upper bound. -/
theorem passes_pad (T : Trace) (U : Universe) (e : Nat → Nat) (h : Passes T U e) (k : Nat) :
    Passes T (pad U k) e := by
  refine ⟨fun i hi => Nat.lt_of_lt_of_le (h.1 i hi) (Nat.le_add_right _ _), h.2.1, fun i j hi hj ha => ?_⟩
  rw [pad_form U k (e i) (h.1 i hi)]; exact h.2.2 i j hi hj ha

/-- 29:C4, 29:C19 — the realization at every size from `t` on: for every `k` the minimal realization padded by `k` fresh
formations has exactly `t + k` objects, is closed, and the check passes in it read by the identity. No upper bound and
no exact size is entailed. -/
theorem realization_at_size (T : Trace) (U : Universe) (e : Nat → Nat) (h : Passes T U e) (k : Nat) :
    Passes T (pad (minimal T) k) (fun i => i) ∧ (pad (minimal T) k).size = T.t + k ∧ (pad (minimal T) k).Closed :=
  ⟨passes_pad T (minimal T) _ (realized T U e h) k, rfl, fun x y hx hxy => by
    have hxy' : (if x < T.t then (minimal T).form x else none) = some y := hxy
    match Nat.lt_or_ge x T.t with
    | .inl hlt =>
      rw [ite_eq_left hlt] at hxy'
      exact Nat.lt_of_lt_of_le (minimal_closed T x y hlt hxy') (Nat.le_add_right _ _)
    | .inr hge =>
      rw [ite_eq_right (Nat.not_lt.2 hge)] at hxy'
      cases hxy'⟩

/-! ### The cyclic exhibit of Proposition posits — the successor act on the cycle of `n` points -/

/-- The successor on the cycle of `n` points: `x ↦ x + 1 (mod n)`. -/
def cyc (n x : Nat) : Nat := (x + 1) % n

/-- 29:B4 — the act is total: it stays on the cycle. -/
theorem cyc_lt (n : Nat) (hn : 0 < n) (x : Nat) : cyc n x < n := FRC.Nat.mod_lt' _ hn

theorem cyc_iter (n : Nat) (hn : 0 < n) (x : Nat) (hx : x < n) : ∀ k, Logic.iter (cyc n) x k = (x + k) % n
  | 0 => (FRC.Nat.mod_eq_of_lt hx).symm
  | k + 1 => by
    show cyc n (Logic.iter (cyc n) x k) = (x + (k + 1)) % n
    rw [cyc_iter n hn x hx k]
    show ((x + k) % n + 1) % n = (x + (k + 1)) % n
    rw [FRC.Nat.mod_add_mod _ _ _ hn, Nat.add_assoc]

/-- 29:B4 — the act returns to its start after `n` steps: the orbit is a cycle, so iteration makes nothing new. -/
theorem cyc_return (n : Nat) (hn : 0 < n) (x : Nat) (hx : x < n) : Logic.iter (cyc n) x n = x := by
  rw [cyc_iter n hn x hx n, Nat.add_comm]
  have : (n + x) % n = (n * 1 + x) % n := by rw [Nat.mul_one]
  rw [this, FRC.Nat.add_mul_mod_self_left x 1 n hn, FRC.Nat.mod_eq_of_lt hx]

/-- The act is injective on the cycle. -/
theorem cyc_inj (n : Nat) (hn : 0 < n) : ∀ x y, x < n → y < n → cyc n x = cyc n y → x = y := fun x y hx hy e => by
  have key : ∀ z, z < n → cyc n z = if z + 1 < n then z + 1 else 0 := fun z hz => by
    show (z + 1) % n = _
    by_cases h : z + 1 < n
    · rw [ite_eq_left h]; exact FRC.Nat.mod_eq_of_lt h
    · rw [ite_eq_right h]
      have : z + 1 = n := Nat.le_antisymm (Nat.succ_le_of_lt hz) (Nat.le_of_not_lt h)
      rw [this]; exact FRC.Nat.mod_self n hn
  rw [key x hx, key y hy] at e
  by_cases h1 : x + 1 < n <;> by_cases h2 : y + 1 < n
  · rw [ite_eq_left h1, ite_eq_left h2] at e; exact Nat.succ.inj e
  · rw [ite_eq_left h1, ite_eq_right h2] at e; exact absurd e (Nat.succ_ne_zero x)
  · rw [ite_eq_right h1, ite_eq_left h2] at e; exact absurd e.symm (Nat.succ_ne_zero y)
  · have ex : x + 1 = n := Nat.le_antisymm (Nat.succ_le_of_lt hx) (Nat.le_of_not_lt h1)
    have ey : y + 1 = n := Nat.le_antisymm (Nat.succ_le_of_lt hy) (Nat.le_of_not_lt h2)
    exact Nat.succ.inj (ex.trans ey.symm)

/-- 29:B4 — every point of the cycle is already an image: the act produces no new formation (the pigeonhole, `inj_onto`). -/
theorem cyc_onto (n : Nat) (hn : 0 < n) (z : Nat) (hz : z < n) : ∃ x, x < n ∧ cyc n x = z :=
  Logic.inj_onto n (cyc n) (fun x _ => cyc_lt n hn x) (cyc_inj n hn) z hz

/-! ### Lemma boundary, Case 1 — the disjoint double, its swap, and the parity of invariant conditions -/

/-- The disjoint double `U ⊔ U`: the objects `x < n` the first copy, `n + x` the second, each formed inside its copy. -/
def double (U : Universe) : Universe :=
  ⟨U.size + U.size, fun x => if x < U.size then U.form x
    else match U.form (x - U.size) with | some y => some (U.size + y) | none => none⟩

/-- The swap of the two copies. -/
def swap (U : Universe) (x : Nat) : Nat := if x < U.size then U.size + x else x - U.size

theorem swap_lt (U : Universe) (x : Nat) (hx : x < (double U).size) : swap U x < (double U).size := by
  show (if x < U.size then U.size + x else x - U.size) < U.size + U.size
  by_cases h : x < U.size
  · rw [ite_eq_left h]; exact Nat.add_lt_add_left h _
  · rw [ite_eq_right h]
    exact Nat.lt_of_lt_of_le (FRC.Nat.sub_lt_of_lt_add hx (Nat.le_of_not_lt h)) (Nat.le_add_left _ _)

/-- 29:C6 — the swap is an involution. -/
theorem swap_swap (U : Universe) (x : Nat) (hx : x < (double U).size) : swap U (swap U x) = x := by
  show (if (if x < U.size then U.size + x else x - U.size) < U.size then U.size + (if x < U.size then U.size + x else x - U.size)
        else (if x < U.size then U.size + x else x - U.size) - U.size) = x
  by_cases h : x < U.size
  · rw [ite_eq_left h]
    have : ¬ U.size + x < U.size := Nat.not_lt.2 (Nat.le_add_right _ _)
    rw [ite_eq_right this, FRC.Nat.add_sub_cancel_left]
  · rw [ite_eq_right h]
    have hlt : x - U.size < U.size := FRC.Nat.sub_lt_of_lt_add hx (Nat.le_of_not_lt h)
    rw [ite_eq_left hlt, FRC.Nat.add_sub_of_le (Nat.le_of_not_lt h)]

/-- 29:C6 — the swap moves every object: no fixed point. -/
theorem swap_ne (U : Universe) (x : Nat) (hx : x < (double U).size) : swap U x ≠ x := by
  show (if x < U.size then U.size + x else x - U.size) ≠ x
  by_cases h : x < U.size
  · rw [ite_eq_left h]; intro e
    have : U.size + x = 0 + x := by rw [Nat.zero_add]; exact e
    exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) h) (Nat.le_of_eq (FRC.Nat.add_right_cancel this)))
  · rw [ite_eq_right h]; intro e
    have hx2 : x < U.size + U.size := hx
    have hpos : 0 < U.size := match hU0 : U.size, hx2 with
      | 0, hx0 => absurd hx0 (Nat.not_lt_zero x)
      | m + 1, _ => Nat.succ_pos m
    have : x - U.size < x := Nat.sub_lt (Nat.lt_of_lt_of_le hpos (Nat.le_of_not_lt h)) hpos
    rw [e] at this; exact Nat.lt_irrefl x this

theorem double_form_left (U : Universe) (x : Nat) (hx : x < U.size) : (double U).form x = U.form x := by
  show (if x < U.size then U.form x else _) = U.form x
  rw [ite_eq_left hx]

theorem double_form_right (U : Universe) (x : Nat) (_hx : x < U.size) :
    (double U).form (U.size + x) = match U.form x with | some y => some (U.size + y) | none => none := by
  show (if U.size + x < U.size then _ else match U.form (U.size + x - U.size) with | some y => some (U.size + y) | none => none) = _
  have : ¬ U.size + x < U.size := Nat.not_lt.2 (Nat.le_add_right _ _)
  rw [ite_eq_right this, FRC.Nat.add_sub_cancel_left]

theorem double_form_right' (U : Universe) (x : Nat) (h : ¬ x < U.size) :
    (double U).form x = match U.form (x - U.size) with | some y => some (U.size + y) | none => none := by
  show (if x < U.size then _ else match U.form (x - U.size) with | some y => some (U.size + y) | none => none) = _
  rw [ite_eq_right h]

/-- 29:C6 — the swap is an automorphism of the double: it commutes with formation. -/
theorem swap_form (U : Universe) (hU : U.Closed) (x : Nat) (hx : x < (double U).size) :
    (double U).form (swap U x) = match (double U).form x with | some y => some (swap U y) | none => none := by
  by_cases h : x < U.size
  · have hs : swap U x = U.size + x := by show (if x < U.size then _ else _) = _; rw [ite_eq_left h]
    rw [hs, double_form_right U x h, double_form_left U x h]
    match hf : U.form x with
    | none => rfl
    | some y =>
      have hy : y < U.size := hU x y h hf
      show some (U.size + y) = some (if y < U.size then U.size + y else y - U.size)
      rw [ite_eq_left hy]
  · have hxs : x - U.size < U.size := FRC.Nat.sub_lt_of_lt_add hx (Nat.le_of_not_lt h)
    have hs : swap U x = x - U.size := by show (if x < U.size then _ else _) = _; rw [ite_eq_right h]
    rw [hs, double_form_left U _ hxs, double_form_right' U x h]
    match hf : U.form (x - U.size) with
    | none => rfl
    | some y =>
      show some y = some (if U.size + y < U.size then _ else U.size + y - U.size)
      have : ¬ U.size + y < U.size := Nat.not_lt.2 (Nat.le_add_right _ _)
      rw [ite_eq_right this, FRC.Nat.add_sub_cancel_left]

/-- 29:C6 — a passed check passes in the double, read in the first copy. -/
theorem passes_double (T : Trace) (U : Universe) (e : Nat → Nat) (h : Passes T U e) : Passes T (double U) e := by
  refine ⟨fun i hi => Nat.lt_of_lt_of_le (h.1 i hi) (Nat.le_add_right _ _), h.2.1, fun i j hi hj ha => ?_⟩
  rw [double_form_left U (e i) (h.1 i hi)]; exact h.2.2 i j hi hj ha

/-- Counting over two blocks. -/
theorem count_add (f : Nat → Bool) (a : Nat) : ∀ b, Logic.count f (a + b) = Logic.count f a + Logic.count (fun i => f (a + i)) b
  | 0 => rfl
  | b + 1 => by
    show Logic.count f (a + b) + cond (f (a + b)) 1 0 = Logic.count f a + (Logic.count (fun i => f (a + i)) b + cond (f (a + b)) 1 0)
    rw [count_add f a b, Nat.add_assoc]

theorem count_congr {f g : Nat → Bool} : ∀ {n : Nat}, (∀ i, i < n → f i = g i) → Logic.count f n = Logic.count g n
  | 0, _ => rfl
  | n + 1, h => by
    show Logic.count f n + cond (f n) 1 0 = Logic.count g n + cond (g n) 1 0
    rw [count_congr (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

/-- 29:C6 — Lemma boundary, Case 1: a condition invariant under the swap has an even number of satisfiers in the double,
its satisfiers come in pairs. -/
theorem invariant_count_even (U : Universe) (D : Nat → Bool)
    (hD : ∀ x, x < (double U).size → D (swap U x) = D x) :
    Logic.count D (double U).size = 2 * Logic.count D U.size := by
  show Logic.count D (U.size + U.size) = 2 * Logic.count D U.size
  rw [count_add D U.size U.size, Nat.two_mul]
  have : ∀ i, i < U.size → D (U.size + i) = D i := fun i hi => by
    have hs : swap U i = U.size + i := by show (if i < U.size then _ else _) = _; rw [ite_eq_left hi]
    rw [← hs]; exact hD i (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
  rw [count_congr this]

/-- 29:C6, 29:X1 — a swap-invariant condition has zero or at least two satisfiers, never exactly one. -/
theorem no_unique_invariant (U : Universe) (D : Nat → Bool)
    (hD : ∀ x, x < (double U).size → D (swap U x) = D x) : Logic.count D (double U).size ≠ 1 := by
  rw [invariant_count_even U D hD]
  intro h
  cases hc : Logic.count D U.size with
  | zero => rw [hc] at h; exact Nat.noConfusion h
  | succ c => rw [hc, Nat.mul_succ] at h; exact Nat.noConfusion (Nat.succ.inj h)

/-! ### Lemma boundary, Case 2 — the minimal realization confines satisfiers to the trace -/

/-- 29:C7, 29:X1 — Lemma boundary, Case 2: in the minimal realization a datum the trace never forms has no preimage,
so the backward condition "the object whose formation image is `x`" has zero satisfiers. -/
theorem no_preimage_in_minimal (T : Trace) (x : Nat) (hx : ∀ i, i < T.t → T.atom i x = false) :
    ∀ y, y < T.t → (minimal T).form y ≠ some x := fun y hy e =>
  have sp := Logic.leastBelow_spec (fun k => T.atom y k) T.t x e
  Bool.noConfusion ((hx y hy).symm.trans sp.2.1)

/-! ### Lemma innocence (ii) — induction is a theorem of every finite frame -/

/-- 29:B6, 29:E2, 29:X2 — Lemma innocence (ii): on the finite frame `[0, n)` the induction schema holds for every
property, from the least-number principle (`leastBelow`): a property true at `0` and closed under successor below `n`
holds below `n`. -/
theorem finite_induction (n : Nat) (P : Nat → Bool) (h0 : P 0 = true)
    (hs : ∀ x, x + 1 < n → P x = true → P (x + 1) = true) : ∀ x, x < n → P x = true := fun x hx => by
  match hP : P x with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨m, hm⟩ := Logic.leastBelow_some (fun y => !P y) n x hx (by rw [hP]; rfl)
    have sp := Logic.leastBelow_spec (fun y => !P y) n m hm
    cases m with
    | zero => have := sp.2.1; rw [h0] at this; exact Bool.noConfusion this
    | succ k =>
      have hk : P k = true := by
        have := sp.2.2 k (Nat.lt_succ_self k)
        match hPk : P k with
        | true => rfl
        | false => rw [hPk] at this; exact Bool.noConfusion this
      have := sp.2.1; rw [hs k sp.1 hk] at this; exact Bool.noConfusion this

/-! ### Proposition horizon — the buffer frame -/

/-- The buffer frame: `σ` seeds, each the root of a chain of `D` formations; object `s (D + 1) + k` is seed `s` at
level `k ≤ D`; formation steps up the chain and fails at the top. -/
def buffer (σ D : Nat) : Universe :=
  ⟨σ * (D + 1), fun x => if x % (D + 1) < D ∧ x < σ * (D + 1) then some (x + 1) else none⟩

theorem buffer_size (σ D : Nat) : (buffer σ D).size = σ * (D + 1) := rfl

/-- 29:C8 — every object below the top level has a formation image: the act succeeds at every level `k < D`. -/
theorem buffer_forms (σ D x : Nat) (hx : x < σ * (D + 1)) (hk : x % (D + 1) < D) :
    (buffer σ D).form x = some (x + 1) := by
  show (if x % (D + 1) < D ∧ x < σ * (D + 1) then some (x + 1) else none) = some (x + 1)
  rw [ite_eq_left ⟨hk, hx⟩]

/-- 29:C8 — the image is fresh: one level up, inside the frame. -/
theorem buffer_fresh (σ D x : Nat) (hx : x < σ * (D + 1)) (hk : x % (D + 1) < D) :
    x + 1 < σ * (D + 1) ∧ (x + 1) % (D + 1) = x % (D + 1) + 1 := by
  have hD : 0 < D + 1 := Nat.succ_pos D
  obtain ⟨q, hq⟩ := FRC.Nat.mod_spec (D + 1) hD x
  have hr : x % (D + 1) + 1 < D + 1 := Nat.add_lt_add_right hk 1
  have e : x + 1 = (D + 1) * q + (x % (D + 1) + 1) := by rw [← Nat.add_assoc, ← hq]
  refine ⟨?_, FRC.Nat.mod_unique hr e⟩
  -- x + 1 < σ(D+1): x lies in block q, x + 1 stays in block q since its residue is below D + 1
  have hq' : q < σ := match Nat.lt_or_ge q σ with
    | .inl hlt => hlt
    | .inr hσ =>
      have h1 : σ * (D + 1) ≤ (D + 1) * q := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hσ
      have h2 : (D + 1) * q ≤ x := by rw [hq]; exact Nat.le_add_right _ _
      absurd (Nat.lt_of_lt_of_le hx (Nat.le_trans h1 h2)) (Nat.lt_irrefl x)
  rw [e]
  calc (D + 1) * q + (x % (D + 1) + 1) < (D + 1) * q + (D + 1) := Nat.add_lt_add_left hr _
    _ = (D + 1) * (q + 1) := by rw [Nat.mul_succ]
    _ ≤ (D + 1) * σ := Nat.mul_le_mul_left _ hq'
    _ = σ * (D + 1) := Nat.mul_comm _ _

/-- The levels reached by iterating formation from a seed: `k` acts from seed `s` reach level `k`, for `k ≤ D`. -/
def chain (σ D s : Nat) : Nat → Option Nat
  | 0 => some (s * (D + 1))
  | k + 1 => match chain σ D s k with | some x => (buffer σ D).form x | none => none

/-- 29:C8 — `k` acts from seed `s` reach level `k`, for `k ≤ D`. -/
theorem chain_level (σ D s : Nat) (hs : s < σ) : ∀ k, k ≤ D → chain σ D s k = some (s * (D + 1) + k)
  | 0, _ => rfl
  | k + 1, hk => by
    show (match chain σ D s k with | some x => (buffer σ D).form x | none => none) = some (s * (D + 1) + (k + 1))
    rw [chain_level σ D s hs k (Nat.le_of_succ_le hk)]
    have hD : 0 < D + 1 := Nat.succ_pos D
    have hmod : (s * (D + 1) + k) % (D + 1) = k :=
      FRC.Nat.mod_unique (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_of_succ_le hk)) (Nat.le_refl _)) (by rw [Nat.mul_comm])
    have hlt : s * (D + 1) + k < σ * (D + 1) :=
      calc s * (D + 1) + k < s * (D + 1) + (D + 1) := Nat.add_lt_add_left (Nat.lt_succ_of_le (Nat.le_of_succ_le hk)) _
        _ = (s + 1) * (D + 1) := by rw [Nat.succ_mul]
        _ ≤ σ * (D + 1) := Nat.mul_le_mul_right _ hs
    show (buffer σ D).form (s * (D + 1) + k) = some (s * (D + 1) + (k + 1))
    rw [buffer_forms σ D _ hlt (by rw [hmod]; exact Nat.lt_of_succ_le hk)]
    rfl

/-- 29:C8 — Proposition horizon (i), (ii) in the core: in the buffer frame of `σ` seeds and `D` rounds, every
object reached by fewer than `D` acts from a seed has a formation image, and the image is one level further: no act on
an object below level `D` fails. -/
theorem illusion (σ D s k : Nat) (hs : s < σ) (hk : k < D) :
    ∃ x y, chain σ D s k = some x ∧ (buffer σ D).form x = some y ∧ chain σ D s (k + 1) = some y ∧ x < y ∧
      y < (buffer σ D).size := by
  have hx := chain_level σ D s hs k (Nat.le_of_lt hk)
  have hy := chain_level σ D s hs (k + 1) hk
  refine ⟨s * (D + 1) + k, s * (D + 1) + (k + 1), hx, ?_, hy, Nat.lt_succ_self _, ?_⟩
  · have hmod : (s * (D + 1) + k) % (D + 1) = k :=
      FRC.Nat.mod_unique (Nat.lt_succ_of_lt hk) (by rw [Nat.mul_comm])
    have hlt : s * (D + 1) + k < σ * (D + 1) :=
      calc s * (D + 1) + k < s * (D + 1) + (D + 1) := Nat.add_lt_add_left (Nat.lt_succ_of_lt hk) _
        _ = (s + 1) * (D + 1) := by rw [Nat.succ_mul]
        _ ≤ σ * (D + 1) := Nat.mul_le_mul_right _ hs
    rw [buffer_forms σ D _ hlt (by rw [hmod]; exact hk)]; rfl
  · calc s * (D + 1) + (k + 1) < s * (D + 1) + (D + 1) := Nat.add_lt_add_left (Nat.succ_lt_succ hk) _
      _ = (s + 1) * (D + 1) := by rw [Nat.succ_mul]
      _ ≤ σ * (D + 1) := Nat.mul_le_mul_right _ hs

/-! ### Corollary asymmetry — a check terminates, and a trace is itself a bounded record -/

/-- 29:C3 — the check of a trace in a universe under a reading is decided by exhaustive evaluation over the `t` objects
and the `t²` atoms: a completed check is a terminating computation. -/
def decPasses (T : Trace) (U : Universe) (e : Nat → Nat) : Decidable (Passes T U e) :=
  have d1 : Decidable (∀ i, i < T.t → e i < U.size) := FRC.Shell.decForallLT (fun i => e i < U.size) T.t
  have d2' : Decidable (∀ i, i < T.t → ∀ j, j < T.t → e i = e j → i = j) :=
    @FRC.Shell.decForallLT (fun i => ∀ j, j < T.t → e i = e j → i = j)
      (fun i => @FRC.Shell.decForallLT (fun j => e i = e j → i = j) (fun _ => inferInstance) T.t) T.t
  have d2 : Decidable (∀ i j, i < T.t → j < T.t → e i = e j → i = j) :=
    @decidable_of_iff _ _ ⟨fun h i j hi hj => h i hi j hj, fun h i hi j hj => h i j hi hj⟩ d2'
  have d3' : Decidable (∀ i, i < T.t → ∀ j, j < T.t → T.atom i j = true → U.form (e i) = some (e j)) :=
    @FRC.Shell.decForallLT (fun i => ∀ j, j < T.t → T.atom i j = true → U.form (e i) = some (e j))
      (fun i => @FRC.Shell.decForallLT (fun j => T.atom i j = true → U.form (e i) = some (e j)) (fun _ => inferInstance) T.t) T.t
  have d3 : Decidable (∀ i j, i < T.t → j < T.t → T.atom i j = true → U.form (e i) = some (e j)) :=
    @decidable_of_iff _ _ ⟨fun h i j hi hj => h i hi j hj, fun h i hi j hj => h i j hi hj⟩ d3'
  @instDecidableAnd _ _ d1 (@instDecidableAnd _ _ d2 d3)

/-- The entries `f 0, …, f (n − 1)` as a list. -/
def rowList (f : Nat → Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => rowList f n ++ [f n]

theorem length_append (l m : List Bool) : (l ++ m).length = l.length + m.length := by
  induction l with
  | nil => show m.length = 0 + m.length; rw [Nat.zero_add]
  | cons a l ih => show (l ++ m).length + 1 = (l.length + 1) + m.length; rw [ih, Nat.succ_add]

theorem rowList_length (f : Nat → Bool) : ∀ n, (rowList f n).length = n
  | 0 => rfl
  | n + 1 => by show (rowList f n ++ [f n]).length = n + 1; rw [length_append, rowList_length f n]; rfl

/-- The atom table of a trace, row by row: the record that encodes the check. -/
def record (T : Trace) : Nat → List Bool
  | 0 => []
  | i + 1 => record T i ++ rowList (T.atom i) T.t

/-- 29:C3 — Corollary asymmetry: the table of a trace of `t` objects is a record of `t²` symbols, under a fixed
assignment of the names. A certificate that stands alone also holds a reference to each named object
(`certificate`, `Theme/History.lean`). -/
theorem record_length (T : Trace) : ∀ i, (record T i).length = i * T.t
  | 0 => by rw [Nat.zero_mul]; rfl
  | i + 1 => by
    show (record T i ++ rowList (T.atom i) T.t).length = (i + 1) * T.t
    rw [length_append, record_length T i, rowList_length, Nat.succ_mul]

/-- 29:C3 — the record of the whole trace has `t²` symbols. -/
theorem record_square (T : Trace) : (record T T.t).length = T.t * T.t := record_length T T.t

/-! ### Lemma reach — the objects that an agent presents are fewer than its records (9 December 2026) -/

/-- 29:C11, 29:X1 — Lemma reach: if the records of an agent of capacity `K` over `s ≥ 2` letters present `n` objects, one
object per record (`code` sends each presented object to a record that presents it, injectively), then
`n < s ^ (K + 1)`, at any length of the history. -/
theorem reach_lt (s : Nat) (hs : 2 ≤ s) (K n : Nat) (code : Nat → Nat)
    (hc : ∀ i, i < n → code i < Logic.records s K)
    (hinj : ∀ i j, i < n → j < n → code i = code j → i = j) : n < s ^ (K + 1) :=
  (Nat.lt_or_ge n (s ^ (K + 1))).elim id
    (fun h => (Logic.no_mirror (Nat.lt_of_lt_of_le (Logic.records_lt s hs K) h) code hc hinj).elim)

/-- 29:C11 — The stages of a shortest sequence of acts are pairwise distinct: if `n` is the least number of acts of `f` that
lead from `x₀` to the object reached by `n` acts, then no two of the stages `0, …, n` are one object. -/
theorem shortest_distinct (f : Nat → Nat) (x₀ n : Nat)
    (hmin : ∀ k, k < n → Logic.iter f x₀ k ≠ Logic.iter f x₀ n) :
    ∀ i j, i < j → j ≤ n → Logic.iter f x₀ i ≠ Logic.iter f x₀ j := fun i j hij hjn h => by
  have e1 : Logic.iter f x₀ (i + (n - j)) = Logic.iter f x₀ (j + (n - j)) := by
    rw [Logic.iter_add f x₀ i (n - j), Logic.iter_add f x₀ j (n - j), h]
  rw [FRC.Nat.add_sub_of_le hjn] at e1
  have hlt : i + (n - j) < n := by
    have h1 : i + (n - j) < j + (n - j) := Nat.add_lt_add_right hij _
    rw [FRC.Nat.add_sub_of_le hjn] at h1; exact h1
  exact hmin (i + (n - j)) hlt e1

/-- 29:C11 — Lemma reach, the second clause: let `n` be the least number of acts that lead from a datum `x₀` to an
object, and let a record present each stage, one object per record (`code` sends an object to its record, and two
stages with one record are one object). Then `n + 1 < s ^ (K + 1)`: the object results from fewer than
`s ^ (K + 1)` acts on the datum. -/
theorem provenance_lt (s : Nat) (hs : 2 ≤ s) (K : Nat) (f : Nat → Nat) (x₀ n : Nat)
    (hmin : ∀ k, k < n → Logic.iter f x₀ k ≠ Logic.iter f x₀ n) (code : Nat → Nat)
    (hc : ∀ i, i < n + 1 → code (Logic.iter f x₀ i) < Logic.records s K)
    (hinj : ∀ i j, i < n + 1 → j < n + 1 → code (Logic.iter f x₀ i) = code (Logic.iter f x₀ j) →
      Logic.iter f x₀ i = Logic.iter f x₀ j) : n + 1 < s ^ (K + 1) :=
  reach_lt s hs K (n + 1) (fun i => code (Logic.iter f x₀ i)) hc (fun i j hi hj h => by
    have hobj := hinj i j hi hj h
    match Nat.lt_trichotomy i j with
    | .inl hlt => exact absurd hobj (shortest_distinct f x₀ n hmin i j hlt (Nat.le_of_lt_succ hj))
    | .inr (.inl heq) => exact heq
    | .inr (.inr hgt) => exact absurd hobj.symm (shortest_distinct f x₀ n hmin j i hgt (Nat.le_of_lt_succ hi)))

/-! ### The cyclic frame — no act fails and no stage returns -/

/-- The cycle of `M` formations as a universe: every object has its formation image. -/
def cycle (M : Nat) : Universe := ⟨M, fun x => some (cyc M x)⟩

/-- 29:C16 — on a cycle no formation act fails: every object has an image, and the image is an object of the cycle. -/
theorem cycle_total (M : Nat) (hM : 0 < M) (x : Nat) : ∃ y, (cycle M).form x = some y ∧ y < (cycle M).size :=
  ⟨cyc M x, rfl, cyc_lt M hM x⟩

/-- 29:C16 — On a cycle of `M` formations the stages `0, …, n − 1` with `n ≤ M` are pairwise distinct objects. -/
theorem no_return (M n : Nat) (hn : n ≤ M) (i j : Nat) (hi : i < n) (hj : j < n) (h : i % M = j % M) : i = j := by
  rw [FRC.Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi hn), FRC.Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hj hn)] at h
  exact h

/-- 29:C16 — no return: on a cycle of `M ≥ s ^ (K + 1)` formations let records present the stages `0, …, n − 1` that an
agent of capacity `K` reaches from one datum, one object per record (`code` sends an object to its record, and two
stages with one record are one object). Then `n < s ^ (K + 1)`, and the stages `0, …, n` are pairwise distinct
objects: no stage returns, and the act on the last presented stage yields an object that the agent does not present. -/
theorem cycle_no_return (s : Nat) (hs : 2 ≤ s) (K n M : Nat) (hM : s ^ (K + 1) ≤ M) (code : Nat → Nat)
    (hc : ∀ i, i < n → code (Logic.iter (cyc M) 0 i) < Logic.records s K)
    (hinj : ∀ i j, i < n → j < n → code (Logic.iter (cyc M) 0 i) = code (Logic.iter (cyc M) 0 j) →
      Logic.iter (cyc M) 0 i = Logic.iter (cyc M) 0 j) :
    n < s ^ (K + 1) ∧ ∀ i j, i < n + 1 → j < n + 1 → Logic.iter (cyc M) 0 i = Logic.iter (cyc M) 0 j → i = j := by
  have hpos : 0 < M := Nat.lt_of_lt_of_le (FRC.Nat.pos_pow_of_pos (K + 1) (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hs)) hM
  have stage : ∀ i, Logic.iter (cyc M) 0 i = i % M := fun i => by rw [cyc_iter M hpos 0 hpos i, Nat.zero_add]
  have hnM : n ≤ M := (Nat.lt_or_ge M n).elim (fun hlt => by
    exfalso
    refine Logic.no_mirror (Nat.lt_of_lt_of_le (Logic.records_lt s hs K) hM) (fun i => code (Logic.iter (cyc M) 0 i))
      (fun i hi => hc i (Nat.lt_trans hi hlt)) (fun i j hi hj h => ?_)
    have h' := hinj i j (Nat.lt_trans hi hlt) (Nat.lt_trans hj hlt) h
    rw [stage i, stage j] at h'
    exact no_return M M (Nat.le_refl M) i j hi hj h') id
  have hn : n < s ^ (K + 1) := reach_lt s hs K n (fun i => code (Logic.iter (cyc M) 0 i)) hc (fun i j hi hj h => by
    have h' := hinj i j hi hj h
    rw [stage i, stage j] at h'
    exact no_return M n hnM i j hi hj h')
  refine ⟨hn, fun i j hi hj h => ?_⟩
  rw [stage i, stage j] at h
  exact no_return M (n + 1) (Nat.le_trans (Nat.succ_le_of_lt hn) hM) i j hi hj h

/-! ### Proposition horizon (iii) — corresponding regions give every check the same outcome -/

/-- 29:C15 — Proposition horizon (iii): let `φ` send a region `A` of `U` into `V`, injectively, and preserve the
formation arrows between objects of the region in both directions. A check whose objects are read into the region has
the same outcome in `U` under `e` and in `V` under `φ ∘ e`. -/
theorem passes_region (T : Trace) (U V : Universe) (A : Nat → Prop) (φ : Nat → Nat) (e : Nat → Nat)
    (hA : ∀ i, i < T.t → A (e i))
    (hU : ∀ x, A x → x < U.size) (hV : ∀ x, A x → φ x < V.size)
    (hinj : ∀ x y, A x → A y → φ x = φ y → x = y)
    (hform : ∀ x y, A x → A y → (U.form x = some y ↔ V.form (φ x) = some (φ y))) :
    Passes T U e ↔ Passes T V (fun i => φ (e i)) :=
  ⟨fun h => ⟨fun i hi => hV _ (hA i hi),
      fun i j hi hj hij => h.2.1 i j hi hj (hinj _ _ (hA i hi) (hA j hj) hij),
      fun i j hi hj ha => (hform _ _ (hA i hi) (hA j hj)).1 (h.2.2 i j hi hj ha)⟩,
   fun h => ⟨fun i hi => hU _ (hA i hi),
      fun i j hi hj hij => h.2.1 i j hi hj (congrArg φ hij),
      fun i j hi hj ha => (hform _ _ (hA i hi) (hA j hj)).2 (h.2.2 i j hi hj ha)⟩⟩

/-- 29:C15 — a frame and its extension by `k` fresh objects give every check read into the frame the same outcome. -/
theorem passes_pad_iff (T : Trace) (U : Universe) (k : Nat) (e : Nat → Nat) (he : ∀ i, i < T.t → e i < U.size) :
    Passes T U e ↔ Passes T (pad U k) e :=
  passes_region T U (pad U k) (fun x => x < U.size) (fun x => x) e he (fun _ hx => hx)
    (fun _ hx => Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)) (fun _ _ _ _ h => h)
    (fun x y hx _ => by rw [pad_form U k x hx])

/-- The universe holds the arc of `n` stages: among its objects `0, …, n − 1` the formation arrows are exactly
`x ↦ x + 1`. -/
def Arc (U : Universe) (n : Nat) : Prop :=
  n ≤ U.size ∧ ∀ x y, x < n → y < n → (U.form x = some y ↔ x + 1 = y)

/-- 29:C15 — two universes that hold the arc of `n` stages give every check read into the arc the same outcome. -/
theorem arc_agree (T : Trace) (U V : Universe) (n : Nat) (hU : Arc U n) (hV : Arc V n) (e : Nat → Nat)
    (he : ∀ i, i < T.t → e i < n) : Passes T U e ↔ Passes T V e :=
  passes_region T U V (fun x => x < n) (fun x => x) e he
    (fun _ hx => Nat.lt_of_lt_of_le hx hU.1) (fun _ hx => Nat.lt_of_lt_of_le hx hV.1)
    (fun _ _ _ _ h => h)
    (fun x y hx hy => (hU.2 x y hx hy).trans (hV.2 x y hx hy).symm)

/-- 29:C15 — a cycle of more than `n` formations holds the arc of `n` stages. -/
theorem cycle_arc (M n : Nat) (hn : n < M) : Arc (cycle M) n :=
  ⟨Nat.le_of_lt hn, fun x y hx _ => by
    have hx1 : x + 1 < M := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hx) hn
    show some ((x + 1) % M) = some y ↔ x + 1 = y
    rw [FRC.Nat.mod_eq_of_lt hx1]
    exact ⟨fun h => Option.some.inj h, fun h => congrArg some h⟩⟩

/-- 29:C15 — a chain of depth `D` holds the arc of `n` stages for `n ≤ D + 1`. -/
theorem chain_arc (D n : Nat) (hn : n ≤ D + 1) : Arc (buffer 1 D) n :=
  ⟨by show n ≤ 1 * (D + 1); rw [Nat.one_mul]; exact hn, fun x y hx hy => by
    have hxD : x < D + 1 := Nat.lt_of_lt_of_le hx hn
    have hmod : x % (D + 1) = x := FRC.Nat.mod_eq_of_lt hxD
    have hx1 : x < 1 * (D + 1) := by rw [Nat.one_mul]; exact hxD
    constructor
    · intro h
      have h' : (if x % (D + 1) < D ∧ x < 1 * (D + 1) then some (x + 1) else none) = some y := h
      by_cases c : x % (D + 1) < D ∧ x < 1 * (D + 1)
      · rw [ite_eq_left c] at h'; exact Option.some.inj h'
      · rw [ite_eq_right c] at h'; cases h'
    · intro h
      have hy' : x + 1 < D + 1 := by rw [h]; exact Nat.lt_of_lt_of_le hy hn
      have c : x % (D + 1) < D ∧ x < 1 * (D + 1) := ⟨by rw [hmod]; exact Nat.lt_of_succ_lt_succ hy', hx1⟩
      show (if x % (D + 1) < D ∧ x < 1 * (D + 1) then some (x + 1) else none) = some y
      rw [ite_eq_left c, h]⟩

/-! ### Lemma boundary (ii)–(iv) — descriptions and the objects of the trace -/

/-- The description `D` has exactly one satisfier in every realization of the check of `T`: in every universe in
which the check passes, under every reading. A description is a condition on the objects of a universe, with the
reading of the trace's objects as its parameters. -/
def EntailsUnique (T : Trace) (D : Universe → (Nat → Nat) → Nat → Prop) : Prop :=
  ∀ U e, Passes T U e → ∃ x, x < U.size ∧ D U e x ∧ ∀ y, y < U.size → D U e y → y = x

/-- The record of `T` determines `D` at the trace object `i`: in every realization the reading of `i` is the only
satisfier of `D`. -/
def Determines (T : Trace) (D : Universe → (Nat → Nat) → Nat → Prop) (i : Nat) : Prop :=
  i < T.t ∧ ∀ U e, Passes T U e → D U e (e i) ∧ ∀ y, y < U.size → D U e y → y = e i

/-- 29:C13 — Lemma boundary (ii): if `D` has exactly one satisfier in every realization of a check, the satisfier
in the minimal realization is an object of the trace. -/
theorem unique_in_minimal (T : Trace) (D : Universe → (Nat → Nat) → Nat → Prop) (U₀ : Universe) (e₀ : Nat → Nat)
    (h₀ : Passes T U₀ e₀) (hD : EntailsUnique T D) :
    ∃ i, i < T.t ∧ D (minimal T) (fun i => i) i ∧ ∀ y, y < T.t → D (minimal T) (fun i => i) y → y = i :=
  hD (minimal T) (fun i => i) (realized T U₀ e₀ h₀)

/-- 29:C13 — Lemma boundary (iii), the criterion: for a description with exactly one satisfier in every realization,
the record determines `D` at the trace object `i` exactly when `D` holds of the reading of `i` in every realization. -/
theorem determines_iff (T : Trace) (D : Universe → (Nat → Nat) → Nat → Prop) (hD : EntailsUnique T D) (i : Nat)
    (hi : i < T.t) : Determines T D i ↔ ∀ U e, Passes T U e → D U e (e i) :=
  ⟨fun h U e hp => (h.2 U e hp).1, fun h => ⟨hi, fun U e hp => by
    obtain ⟨x, _, _, hux⟩ := hD U e hp
    have hx : e i = x := hux (e i) (hp.1 i hi) (h U e hp)
    exact ⟨h U e hp, fun y hy hDy => (hux y hy hDy).trans hx.symm⟩⟩⟩

/-- 29:C13 — a determined description: if the trace asserts that the formation image of `j` is `i`, the record
determines the description "the formation image of `j`" at `i`. -/
theorem image_determined (T : Trace) (j i : Nat) (hj : j < T.t) (hi : i < T.t) (ha : T.atom j i = true) :
    Determines T (fun U e x => U.form (e j) = some x) i :=
  ⟨hi, fun _ _ hp => ⟨hp.2.2 j i hj hi ha, fun _ _ hy =>
    Option.some.inj (hy.symm.trans (hp.2.2 j i hj hi ha))⟩⟩

/-- 29:C13 — a record determines a description at one trace object only. -/
theorem determines_unique (T : Trace) (D : Universe → (Nat → Nat) → Nat → Prop) (U₀ : Universe) (e₀ : Nat → Nat)
    (h₀ : Passes T U₀ e₀) (i j : Nat) (hi : Determines T D i) (hj : Determines T D j) : i = j :=
  h₀.2.1 i j hi.1 hj.1 (((hj.2 U₀ e₀ h₀).2 (e₀ i) (h₀.1 i hi.1) (hi.2 U₀ e₀ h₀).1))

/-- If no `i < n` has `f i`, the count is zero. -/
theorem count_eq_zero {f : Nat → Bool} : ∀ {n : Nat}, (∀ i, i < n → f i = false) → Logic.count f n = 0
  | 0, _ => rfl
  | n + 1, h => by
    show Logic.count f n + cond (f n) 1 0 = 0
    rw [count_eq_zero (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]; rfl

/-- If the count is zero, no `i < n` has `f i`. -/
theorem count_zero {f : Nat → Bool} : ∀ {n : Nat}, Logic.count f n = 0 → ∀ i, i < n → f i = false
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    have h' : Logic.count f n + cond (f n) 1 0 = 0 := h
    match hf : f n with
    | true => rw [hf] at h'; exact absurd h' (Nat.succ_ne_zero _)
    | false =>
      rw [hf] at h'
      match Nat.lt_or_ge i n with
      | .inl hlt => exact count_zero h' i hlt
      | .inr hge =>
        have hin : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) hge
        rw [hin]; exact hf

/-- If the count is one, exactly one `x < n` has `f x`. -/
theorem count_one {f : Nat → Bool} : ∀ {n : Nat}, Logic.count f n = 1 →
    ∃ x, x < n ∧ f x = true ∧ ∀ y, y < n → f y = true → y = x
  | 0, h => Nat.noConfusion h
  | n + 1, h => by
    have h' : Logic.count f n + cond (f n) 1 0 = 1 := h
    match hf : f n with
    | true =>
      rw [hf] at h'
      have h0 : Logic.count f n = 0 := Nat.succ.inj h'
      refine ⟨n, Nat.lt_succ_self n, hf, fun y hy hfy => ?_⟩
      match Nat.lt_or_ge y n with
      | .inl hlt => rw [count_zero h0 y hlt] at hfy; exact Bool.noConfusion hfy
      | .inr hge => exact Nat.le_antisymm (Nat.le_of_lt_succ hy) hge
    | false =>
      rw [hf] at h'
      obtain ⟨x, hx, hfx, hu⟩ := count_one (f := f) (n := n) h'
      refine ⟨x, Nat.lt_succ_of_lt hx, hfx, fun y hy hfy => ?_⟩
      match Nat.lt_or_ge y n with
      | .inl hlt => exact hu y hlt hfy
      | .inr hge =>
        have hyn : y = n := Nat.le_antisymm (Nat.le_of_lt_succ hy) hge
        rw [hyn, hf] at hfy; exact Bool.noConfusion hfy

/-- If exactly one `x < n` has `f x`, the count is one. -/
theorem count_unique {f : Nat → Bool} : ∀ {n : Nat} (x : Nat), x < n → f x = true →
    (∀ y, y < n → f y = true → y = x) → Logic.count f n = 1
  | 0, x, hx, _, _ => absurd hx (Nat.not_lt_zero x)
  | n + 1, x, hx, hfx, hu => by
    show Logic.count f n + cond (f n) 1 0 = 1
    match Nat.lt_or_ge x n with
    | .inl hlt =>
      have hfn : f n = false := by
        match hf : f n with
        | false => rfl
        | true => exact absurd (hu n (Nat.lt_succ_self n) hf) (Nat.ne_of_gt hlt)
      rw [count_unique x hlt hfx (fun y hy hfy => hu y (Nat.lt_succ_of_lt hy) hfy), hfn]; rfl
    | .inr hge =>
      have hxn : x = n := Nat.le_antisymm (Nat.le_of_lt_succ hx) hge
      have hz : Logic.count f n = 0 := count_eq_zero (fun i hi => by
        match hf : f i with
        | false => rfl
        | true => exact absurd ((hu i (Nat.lt_succ_of_lt hi) hf).trans hxn) (Nat.ne_of_lt hi))
      rw [hz, ← hxn, hfx]; rfl

/-- `x` is isolated in `U`: it has no formation image and is the image of no object. -/
def isoB (U : Universe) (x : Nat) : Bool :=
  (U.form x).isNone && decide (Logic.count (fun y => decide (U.form y = some x)) U.size = 0)

theorem isoB_intro (U : Universe) (x : Nat) (h1 : U.form x = none)
    (h2 : Logic.count (fun y => decide (U.form y = some x)) U.size = 0) : isoB U x = true := by
  unfold isoB; rw [h1, decide_eq_true h2]; rfl

theorem isoB_elim (U : Universe) (x : Nat) (h : isoB U x = true) :
    U.form x = none ∧ Logic.count (fun y => decide (U.form y = some x)) U.size = 0 := by
  unfold isoB at h
  match hf : U.form x with
  | some z => rw [hf] at h; have h' : false = true := h; exact Bool.noConfusion h'
  | none =>
    rw [hf] at h
    match hd : decide (Logic.count (fun y => decide (U.form y = some x)) U.size = 0) with
    | true => exact ⟨rfl, of_decide_eq_true hd⟩
    | false => rw [hd] at h; have h' : false = true := h; exact Bool.noConfusion h'

/-- The number of isolated objects of `U`. -/
def isoCount (U : Universe) : Nat := Logic.count (isoB U) U.size

/-- The description "the isolated object, if there is exactly one, and otherwise the datum", the datum being the
reading of the trace's object `0`. -/
def isoOrDatum : Universe → (Nat → Nat) → Nat → Prop :=
  fun U e x => (isoCount U = 1 ∧ isoB U x = true) ∨ (isoCount U ≠ 1 ∧ x = e 0)

/-- 29:C14 — the description has exactly one satisfier in every universe that holds the datum, by cases. -/
theorem isoOrDatum_unique (U : Universe) (e : Nat → Nat) (h0 : e 0 < U.size) :
    ∃ x, x < U.size ∧ isoOrDatum U e x ∧ ∀ y, y < U.size → isoOrDatum U e y → y = x := by
  match Nat.decEq (isoCount U) 1 with
  | isTrue h1 =>
    obtain ⟨x, hx, hfx, hu⟩ := count_one (f := isoB U) (n := U.size) h1
    exact ⟨x, hx, Or.inl ⟨h1, hfx⟩, fun y hy hD => match hD with
      | Or.inl ⟨_, hy'⟩ => hu y hy hy'
      | Or.inr ⟨hne, _⟩ => absurd h1 hne⟩
  | isFalse h1 =>
    exact ⟨e 0, h0, Or.inr ⟨h1, rfl⟩, fun y _ hD => match hD with
      | Or.inl ⟨heq, _⟩ => absurd heq h1
      | Or.inr ⟨_, hy'⟩ => hy'⟩

/-- The trace of one object, the datum, with no asserted formation. -/
def datumTrace : Trace := ⟨1, fun _ _ => false⟩

/-- 29:C14 — the description has exactly one satisfier in every realization of the check of the one-object trace. -/
theorem isoOrDatum_entailed : EntailsUnique datumTrace isoOrDatum :=
  fun U e h => isoOrDatum_unique U e (h.1 0 (Nat.lt_succ_self 0))

/-- 29:C14 — in the minimal realization the satisfier is the datum. -/
theorem isoOrDatum_minimal : isoOrDatum (minimal datumTrace) (fun i => i) 0 := Or.inl ⟨rfl, rfl⟩

/-- The chain of depth `D` from the datum `0`, with one further object `D + 1` that no arrow touches. -/
def spur (D : Nat) : Universe := ⟨D + 2, fun x => if x < D then some (x + 1) else none⟩

theorem spur_form_lt (D x : Nat) (hx : x < D) : (spur D).form x = some (x + 1) := by
  show (if x < D then some (x + 1) else none) = some (x + 1)
  rw [ite_eq_left hx]

theorem spur_form_ge (D x : Nat) (hx : ¬ x < D) : (spur D).form x = none := by
  show (if x < D then some (x + 1) else none) = none
  rw [ite_eq_right hx]

/-- 29:C14 — the further object is the image of no object: no act yields it. -/
theorem spur_no_image (D y : Nat) : (spur D).form y ≠ some (D + 1) := fun h => by
  by_cases hy : y < D
  · rw [spur_form_lt D y hy] at h
    have hyD : y = D := Nat.succ.inj (Option.some.inj h)
    rw [hyD] at hy; exact Nat.lt_irrefl D hy
  · rw [spur_form_ge D y hy] at h; cases h

/-- In the chain of depth `D ≥ 1` with one further object, the further object is the only isolated one. -/
theorem spur_iso (D : Nat) (hD : 1 ≤ D) (x : Nat) (hx : x < D + 2) : isoB (spur D) x = true ↔ x = D + 1 := by
  constructor
  · intro h
    have h1 := isoB_elim (spur D) x h
    match Nat.lt_or_ge x D with
    | .inl hlt => have h2 := h1.1; rw [spur_form_lt D x hlt] at h2; cases h2
    | .inr hge =>
      match Nat.lt_or_ge D x with
      | .inl hgt => exact Nat.le_antisymm (Nat.le_of_lt_succ hx) hgt
      | .inr hle =>
        exfalso
        have hxD : x = D := Nat.le_antisymm hle hge
        have hpre : D - 1 < D := Nat.sub_lt hD (Nat.lt_succ_self 0)
        have hz := count_zero h1.2 (D - 1) (Nat.lt_of_lt_of_le hpre (Nat.le_add_right D 2))
        have hform : (spur D).form (D - 1) = some x := by
          rw [spur_form_lt D (D - 1) hpre, hxD, FRC.Nat.sub_add_cancel hD]
        rw [decide_eq_true hform] at hz
        exact Bool.noConfusion hz
  · intro h
    rw [h]
    exact isoB_intro (spur D) (D + 1) (spur_form_ge D (D + 1) (Nat.not_lt.2 (Nat.le_succ D)))
      (count_eq_zero (fun y _ => decide_eq_false (spur_no_image D y)))

/-- 29:C14 — in the chain of every depth `D ≥ 1` with one further object, the description denotes the further object,
which is not the reading of the datum. -/
theorem isoOrDatum_spur (D : Nat) (hD : 1 ≤ D) :
    isoOrDatum (spur D) (fun _ => 0) (D + 1) ∧ D + 1 ≠ 0 ∧ Passes datumTrace (spur D) (fun _ => 0) := by
  have hone : isoCount (spur D) = 1 :=
    count_unique (D + 1) (Nat.lt_succ_self (D + 1)) ((spur_iso D hD (D + 1) (Nat.lt_succ_self _)).2 rfl)
      (fun y hy hfy => (spur_iso D hD y hy).1 hfy)
  exact ⟨Or.inl ⟨hone, (spur_iso D hD (D + 1) (Nat.lt_succ_self _)).2 rfl⟩, Nat.succ_ne_zero D,
    fun i _ => Nat.zero_lt_succ (D + 1), fun i j hi hj _ => by
      have hi0 : i = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.zero_le i)
      have hj0 : j = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.zero_le j)
      rw [hi0, hj0], fun i j _ _ ha => Bool.noConfusion ha⟩

/-- 29:C14 — Lemma boundary (iv): no record of the one-object trace determines the description, although the passing
of its check gives the description exactly one satisfier in every realization. -/
theorem isoOrDatum_not_determined : ¬ ∃ i, Determines datumTrace isoOrDatum i := fun ⟨i, hi, hdet⟩ => by
  have hi0 : i = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.zero_le i)
  obtain ⟨hsp, hne, hpass⟩ := isoOrDatum_spur 1 (Nat.le_refl 1)
  have := (hdet (spur 1) (fun _ => 0) hpass).2 (1 + 1) (Nat.lt_succ_self 2) hsp
  exact hne this

end FRC.Formation
