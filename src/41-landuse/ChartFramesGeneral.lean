/-!
41-landuse, task T34: the chart proposition (Proposition 3.7, ledger B7) proved for every shell.
Lean 4 core (v4.34.0), no Mathlib; the declarations depend on the kernel's two axioms `propext` and `Quot.sound` only
(no `Classical.choice`, no `sorry`); `ChartFramesGeneral.log` records `#print axioms` for every theorem.

The setting. A ring level has `L` sectors; the shell `F_p` is framed by its generator `g`, `p − 1 = L·q`, and `λ₀ = g^q` is
the adjacency step, the unit of order `L`. A chart of the cycle is a map `j ↦ a λ^j` with `a` a unit and `λ` of order `L`,
`(p − 1) φ(L)` of them (the import A12, 9-system row F4). Every such `λ` is `λ₀^k` with `gcd(k, L) = 1`, and read to the base
`λ₀` on the coset `a⟨λ₀⟩` of its own labels, by the discrete logarithm, the chart is the pair `(c, k)` with `c` the logarithm
of `a`: the sector of index `j` lands at the position `c + k·j` of the cycle `Z/L`. This reduction is the proposition's own
first step; everything after it is proved here on the positions, so the shell enters only through `L` and `q`. The theorems
are blind to `Ω` and to `p`: they hold for every `L ≥ 3` and every `q ≥ 1`, with `p − 1 = L q`. The laboratory instance
`(L, p) = (12, 13)` is `q = 1`; `ChartFrames.lean` decides it by enumeration in the field itself, `chart_frames.py` enumerates
sixty-five pairs.

Definitions: `pos L c k j = (c + k j) mod L`; `Compatible L c k` (the image of `j + 1` is the successor or the predecessor of
the image of `j`, for every `j`); the lists `charts L q` (origin exponent below `L q`, multiplier exponent below `L` coprime to
`L`), `compatibleCharts L q` (multiplier exponent `1` or `L − 1`) and `cosetCharts L q a₀` (the compatible charts of one coset,
origins `a₀ + q c`, `c < L`).

Theorems:
* `pos_succ`               — adjacent labels are `k` sectors apart in content: the skip reading of the multiplier `λ₀^k`
                             (the instance's `skip_multiplier`);
* `compatible_iff`         — a chart preserves adjacency exactly when `k ≡ 1` or `k ≡ L − 1 (mod L)`, the multiplier `λ₀`
                             or `λ₀⁻¹` (the instance's `compatible_iff`);
* `compatible_mem`         — the compatible charts of the shell are exactly the list `compatibleCharts`;
* `compatible_sub_charts`  — the compatible charts are charts (`1` and `L − 1` are coprime to `L`);
* `charts_length`          — the charts number `(p − 1)·φ(L)` (the instance's `charts_count`);
* `compatible_length`, `compatible_nodup` — the compatible charts are `2(p − 1)` distinct charts (`compatible_count`);
* `coset_length`, `coset_nodup`, `coset_sub_compatible`, `compatible_in_coset` — they fall into `q` cosets of `2L`;
* `reading_injective`      — two compatible charts of a coset with the same positions are the same chart;
* `dihedral`               — on a coset each origin `c < L` and each orientation occurs in exactly one compatible chart
                             (the instance's `dihedral`): the `2L` pairs `(c, ±1)`, the dihedral orbit, and the frame data of
                             a ring digit are one element of it.
-/
namespace FRC.LandUse.General

/-- The position of the sector of index `j` under the chart `(c, k)`: `c + k·j` in `Z/L`. -/
def pos (L c k j : Nat) : Nat := (c + k * j) % L

theorem pos_lt (L c k j : Nat) (hL : 0 < L) : pos L c k j < L := Nat.mod_lt _ hL

theorem pos_zero (L c k : Nat) : pos L c k 0 = c % L := by unfold pos; rw [Nat.mul_zero, Nat.add_zero]

/-- Adjacent labels are `k` sectors apart in content. -/
theorem pos_succ (L c k j : Nat) : pos L c k (j + 1) = (pos L c k j + k) % L := by
  unfold pos
  rw [Nat.mod_add_mod, Nat.mul_succ, Nat.add_assoc]

/-- The two cases of a sum of two residues modulo `L`. -/
theorem add_cases (L a b : Nat) (ha : a < L) (hb : b < L) :
    (a + b) % L = a + b ∨ (a + b) % L + L = a + b := by
  rcases Nat.lt_or_ge (a + b) L with h | h
  · left; exact Nat.mod_eq_of_lt h
  · right
    have e : a + b = (a + b - L) + L := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- A chart preserves adjacency: the image of `j + 1` is the successor or the predecessor of the image of `j`, for every `j`. -/
def Compatible (L c k : Nat) : Prop :=
  ∀ j, pos L c k (j + 1) = (pos L c k j + 1) % L ∨ (pos L c k (j + 1) + 1) % L = pos L c k j

/-- The multiplier enters only through its residue. -/
theorem pos_succ_mod (L c k j : Nat) : pos L c k (j + 1) = (pos L c k j + k % L) % L := by
  rw [pos_succ, Nat.add_mod_mod]

theorem compatible_of_one (L c k : Nat) (hk : k % L = 1) : Compatible L c k := by
  intro j; left
  rw [pos_succ_mod, hk]

theorem compatible_of_neg (L c k : Nat) (hL : 0 < L) (hk : k % L = L - 1) : Compatible L c k := by
  intro j; right
  rw [pos_succ_mod, hk]
  have hp := pos_lt L c k j hL
  rcases add_cases L (pos L c k j) (L - 1) hp (by omega) with h | h
  · have hb := Nat.mod_lt (pos L c k j + (L - 1)) hL
    rw [h]
    have : pos L c k j + (L - 1) + 1 = L := by omega
    rw [this, Nat.mod_self]; omega
  · have e : (pos L c k j + (L - 1)) % L + 1 = pos L c k j := by omega
    rw [e, Nat.mod_eq_of_lt hp]

/-- A chart preserves adjacency exactly when its multiplier is `λ₀` or `λ₀⁻¹`: `k ≡ 1` or `k ≡ L − 1 (mod L)`, for `L ≥ 3`. -/
theorem compatible_iff (L c k : Nat) (hL : 3 ≤ L) : Compatible L c k ↔ (k % L = 1 ∨ k % L = L - 1) := by
  have hL0 : 0 < L := by omega
  constructor
  · intro h
    have h0 := h 0
    rw [pos_succ_mod, pos_zero] at h0
    have ha : c % L < L := Nat.mod_lt _ hL0
    have hb : k % L < L := Nat.mod_lt _ hL0
    have c1 := add_cases L (c % L) (k % L) ha hb
    have c2 := add_cases L (c % L) 1 ha (by omega)
    have hx : (c % L + k % L) % L < L := Nat.mod_lt _ hL0
    have c3 := add_cases L ((c % L + k % L) % L) 1 hx (by omega)
    rcases h0 with h0 | h0
    · left; omega
    · right; omega
  · rintro (h | h)
    · exact compatible_of_one L c k h
    · exact compatible_of_neg L c k hL0 h

/-- The positions determine the chart: two compatible charts `(c, s)`, `(c', s')` of a coset, `c, c' < L` and
`s, s' ∈ {1, L − 1}`, with the same positions are the same pair. With `compatible_iff` this makes the compatible charts of a
coset exactly the `2L` pairs `(c, ±1)`: the dihedral orbit, one chart per origin and orientation. -/
theorem reading_injective (L c c' s s' : Nat) (hL : 3 ≤ L) (hc : c < L) (hc' : c' < L)
    (hs : s = 1 ∨ s = L - 1) (hs' : s' = 1 ∨ s' = L - 1)
    (h : ∀ j, pos L c s j = pos L c' s' j) : c = c' ∧ s = s' := by
  have hL0 : 0 < L := by omega
  have h0 := h 0; rw [pos_zero, pos_zero, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'] at h0
  subst h0
  have h1 := h 1
  unfold pos at h1
  rw [Nat.mul_one, Nat.mul_one] at h1
  rcases add_cases L c s hc (by omega) with a1 | a1 <;> rcases add_cases L c s' hc (by omega) with a2 | a2 <;>
    constructor <;> omega

/-- The charts of the shell, by exponent: the origin `α < p − 1 = L·q` and the multiplier exponent `m < L` coprime to `L`. -/
def coprimes (L : Nat) : List Nat := (List.range L).filter (fun m => Nat.gcd m L == 1)
def charts (L q : Nat) : List (Nat × Nat) := (List.range (L * q)).flatMap (fun a => (coprimes L).map (fun m => (a, m)))
/-- The compatible charts: multiplier exponent `1` or `L − 1`. -/
def compatibleCharts (L q : Nat) : List (Nat × Nat) := (List.range (L * q)).flatMap (fun a => [(a, 1), (a, L - 1)])
/-- The compatible charts of the coset of `a₀`: the origins `a₀ + q·c`, `c < L`. -/
def cosetCharts (L q a₀ : Nat) : List (Nat × Nat) := (List.range L).flatMap (fun c => [(a₀ + q * c, 1), (a₀ + q * c, L - 1)])

theorem sum_const (n v : Nat) : ((List.range n).map (fun _ => v)).sum = n * v := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [Nat.succ_mul]

/-- The charts number `(p − 1)·φ(L)`, with `φ(L)` the count of the exponents below `L` coprime to `L`. -/
theorem charts_length (L q : Nat) : (charts L q).length = (L * q) * (coprimes L).length := by
  unfold charts
  rw [List.length_flatMap]
  simp only [List.length_map]
  exact sum_const (L * q) (coprimes L).length

/-- The compatible charts number `2(p − 1)`. -/
theorem compatible_length (L q : Nat) : (compatibleCharts L q).length = 2 * (L * q) := by
  unfold compatibleCharts
  rw [List.length_flatMap]
  have h : (fun a : Nat => [(a, 1), (a, L - 1)].length) = (fun _ => 2) := by funext a; rfl
  rw [h, sum_const, Nat.mul_comm]

/-- On each coset the compatible charts number `2L`: the dihedral orbit. -/
theorem coset_length (L q a₀ : Nat) : (cosetCharts L q a₀).length = 2 * L := by
  unfold cosetCharts
  rw [List.length_flatMap]
  have h : (fun c : Nat => [(a₀ + q * c, 1), (a₀ + q * c, L - 1)].length) = (fun _ => 2) := by funext c; rfl
  rw [h, sum_const, Nat.mul_comm]

/-- A chart of the shell is compatible exactly when its multiplier exponent is `1` or `L − 1`, for `L ≥ 3`: the compatible
charts are the list `compatibleCharts`. -/
theorem compatible_mem (L q a m : Nat) (hL : 3 ≤ L) (hm : m < L) :
    ((a, m) ∈ compatibleCharts L q) ↔ (a < L * q ∧ Compatible L a m) := by
  have hL0 : 0 < L := by omega
  unfold compatibleCharts
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a', ha', hmem⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hmem
    rw [List.mem_range] at ha'
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact ⟨ha', compatible_of_one L a' 1 (Nat.mod_eq_of_lt (by omega))⟩
    · rw [h1, h2]; exact ⟨ha', compatible_of_neg L a' (L - 1) hL0 (Nat.mod_eq_of_lt (by omega))⟩
  · rintro ⟨ha, hc⟩
    refine ⟨a, List.mem_range.mpr ha, ?_⟩
    rw [compatible_iff L a m hL, Nat.mod_eq_of_lt hm] at hc
    rcases hc with h | h <;> rw [h] <;> simp

/-- The two compatible exponents are coprime to `L`: the compatible charts are charts. -/
theorem one_mem_coprimes (L : Nat) (hL : 2 ≤ L) : 1 ∈ coprimes L := by
  unfold coprimes
  rw [List.mem_filter, List.mem_range]
  exact ⟨by omega, by rw [Nat.gcd_one_left]; rfl⟩

theorem pred_mem_coprimes (L : Nat) (hL : 2 ≤ L) : L - 1 ∈ coprimes L := by
  unfold coprimes
  rw [List.mem_filter, List.mem_range]
  refine ⟨by omega, ?_⟩
  have h : Nat.gcd (L - 1) L = 1 := by
    rw [← Nat.gcd_sub_self_right (Nat.sub_le L 1)]
    have e : L - (L - 1) = 1 := by omega
    rw [e, Nat.gcd_one_right]
  rw [h]; rfl

theorem compatible_sub_charts (L q : Nat) (hL : 2 ≤ L) (x : Nat × Nat) (hx : x ∈ compatibleCharts L q) :
    x ∈ charts L q := by
  unfold compatibleCharts at hx
  unfold charts
  rw [List.mem_flatMap] at hx ⊢
  obtain ⟨a, ha, hmem⟩ := hx
  refine ⟨a, ha, ?_⟩
  rw [List.mem_map]
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with h | h
  · exact ⟨1, one_mem_coprimes L hL, h.symm⟩
  · exact ⟨L - 1, pred_mem_coprimes L hL, h.symm⟩

/-- The list of compatible charts repeats no chart, for `L ≥ 3`: its length is a count of distinct charts. -/
theorem pair_nodup (L n : Nat) (hL : 3 ≤ L) (f : Nat → Nat) (hf : ∀ a b, a < b → f a < f b) :
    ((List.range n).flatMap (fun a => [(f a, 1), (f a, L - 1)])).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.nodup_append]
    refine ⟨ih, ?_, ?_⟩
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, by simp, List.nodup_nil⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq]
      omega
    · intro x hx y hy
      rw [List.mem_flatMap] at hx
      obtain ⟨a, ha, hxa⟩ := hx
      rw [List.mem_range] at ha
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_nil_iff, or_false] at hxa hy
      have hlt := hf a n ha
      rcases hxa with rfl | rfl <;> rcases hy with rfl | rfl <;> simp <;> omega

theorem compatible_nodup (L q : Nat) (hL : 3 ≤ L) : (compatibleCharts L q).Nodup :=
  pair_nodup L (L * q) hL (fun a => a) (fun _ _ h => h)

theorem coset_nodup (L q a₀ : Nat) (hL : 3 ≤ L) (hq : 0 < q) : (cosetCharts L q a₀).Nodup :=
  pair_nodup L L hL (fun c => a₀ + q * c) (fun a b h => by
    have := Nat.mul_lt_mul_of_pos_left h hq
    omega)

/-- The charts of a coset are compatible charts of the shell, for `a₀ < q`; and every compatible chart lies on the coset of
`a % q`: the `2(p − 1)` compatible charts fall into `q` cosets of `2L`. -/
theorem coset_sub_compatible (L q a₀ : Nat) (ha₀ : a₀ < q) (x : Nat × Nat) (hx : x ∈ cosetCharts L q a₀) :
    x ∈ compatibleCharts L q := by
  unfold cosetCharts at hx
  unfold compatibleCharts
  rw [List.mem_flatMap] at hx ⊢
  obtain ⟨c, hc, hmem⟩ := hx
  rw [List.mem_range] at hc
  refine ⟨a₀ + q * c, List.mem_range.mpr ?_, hmem⟩
  have h1 : q * (c + 1) ≤ q * L := Nat.mul_le_mul_left q hc
  rw [Nat.mul_succ] at h1
  rw [Nat.mul_comm L q]; omega

theorem compatible_in_coset (L q : Nat) (hq : 0 < q) (x : Nat × Nat) (hx : x ∈ compatibleCharts L q) :
    x ∈ cosetCharts L q (x.1 % q) := by
  unfold compatibleCharts at hx
  unfold cosetCharts
  rw [List.mem_flatMap] at hx ⊢
  obtain ⟨a, ha, hmem⟩ := hx
  rw [List.mem_range] at ha
  refine ⟨a / q, List.mem_range.mpr ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hq]; exact ha
  · have e : x.1 = a := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
      rcases hmem with rfl | rfl <;> rfl
    rw [e, Nat.mod_add_div a q]
    exact hmem

/-- The dihedral statement of the instance file, for every shell: on a coset each origin `c < L` and each orientation
occurs in exactly one compatible chart. -/
theorem dihedral (L q a₀ c s : Nat) (hL : 3 ≤ L) (hq : 0 < q) (hc : c < L) (hs : s = 1 ∨ s = L - 1) :
    List.count (a₀ + q * c, s) (cosetCharts L q a₀) = 1 := by
  rw [List.Nodup.count (coset_nodup L q a₀ hL hq)]
  have hmem : (a₀ + q * c, s) ∈ cosetCharts L q a₀ := by
    unfold cosetCharts
    rw [List.mem_flatMap]
    refine ⟨c, List.mem_range.mpr hc, ?_⟩
    rcases hs with rfl | rfl <;> simp
  simp [hmem]

end FRC.LandUse.General

#print axioms FRC.LandUse.General.pos_succ
#print axioms FRC.LandUse.General.compatible_iff
#print axioms FRC.LandUse.General.reading_injective
#print axioms FRC.LandUse.General.charts_length
#print axioms FRC.LandUse.General.compatible_length
#print axioms FRC.LandUse.General.coset_length
#print axioms FRC.LandUse.General.compatible_mem
#print axioms FRC.LandUse.General.one_mem_coprimes
#print axioms FRC.LandUse.General.pred_mem_coprimes
#print axioms FRC.LandUse.General.compatible_sub_charts
#print axioms FRC.LandUse.General.compatible_nodup
#print axioms FRC.LandUse.General.coset_nodup
#print axioms FRC.LandUse.General.coset_sub_compatible
#print axioms FRC.LandUse.General.compatible_in_coset
#print axioms FRC.LandUse.General.dihedral
