/-!
41-landuse, task T34 (decision D5-a of 1 December 2026): the frame data of a ring digit are a chart.

A ring level of the register has `L = 12` sectors (D4), the unit cycle `C_12 = F_13^×` of the smallest laboratory Subject.
9-system, row F4 (a chart is an eigenfunction): the charts of a cycle of `L` states in the shell `F_p` are the maps
`j ↦ a λ^j` with `a` a unit and `λ` of order `L`, `(p − 1) φ(L)` of them; the multiplier `λ` is the step from one state to the
next. The register's digit convention (one digit step is one step to an adjacent content, the Robinson property P2) fixes
the multiplier as the adjacency generator `λ₀ = 2` up to inversion. Read on the cycle of `λ₀`, a chart induces the
permutation `j ↦ log_{λ₀}(a λ^j) − log_{λ₀} a` of `Z/12`.

Theorems (Lean core, no axioms; `decide` on the finite enumeration):
* `charts_count`       — the charts of `C_12` in `F_13` number `48 = (13 − 1) φ(12)`;
* `compatible_count`   — those whose induced permutation is `j ↦ ±j + c`, the Robinson-compatible charts, number `24 = 2 · 12`,
                          the dihedral group `D_12` (origin × orientation);
* `compatible_iff`     — a chart is Robinson-compatible exactly when its multiplier is `λ₀` or `λ₀⁻¹` (`2` or `7`);
* `skip_multiplier`    — the multiplier `6 = 2^5` induces `j ↦ 5 j`: adjacent labels are five sectors apart in content, and
                          `11 = 2^7` induces `j ↦ 7 j`.
The frame data a product ships per ring, the sector origin (R3) and the orientation convention, are one element of `D_12`:
the corpus's frame `(0, 1, g)` on `C_12`, with the origin the sector origin, the unit the digit step and the generator the
adjacency. (`chart_frames.py` enumerates the same for every `(L, p)` with `L ∣ p − 1`, `p ≤ 61`.)
-/
namespace FRC.LandUse

def p : Nat := 13
def L : Nat := 12
/-- The units of `F_13`. -/
def units : List Nat := List.range' 1 12
def pw (l j : Nat) : Nat := (l ^ j) % p
/-- `λ` has order 12 in `F_13^×`. -/
def ord12 (l : Nat) : Bool := pw l 12 == 1 && (List.range' 1 11).all (fun k => pw l k != 1)
/-- The charts `(a, λ)` of F4: `a` a unit, `λ` of order 12. -/
def charts : List (Nat × Nat) := units.flatMap (fun a => (units.filter ord12).map (fun l => (a, l)))
/-- The label of sector `j` in the chart `(a, λ)`: `a λ^j`. -/
def label (a l j : Nat) : Nat := (a * pw l j) % p
/-- The discrete logarithm to the base `λ₀ = 2` on the units of `F_13`. -/
def dlog2 (x : Nat) : Nat := ((List.range 12).find? (fun j => pw 2 j == x)).getD 0
/-- The permutation of `Z/12` induced by the chart, read on the cycle of `λ₀`. -/
def perm (a l j : Nat) : Nat := (dlog2 (label a l j) + 12 - dlog2 a) % 12
/-- Robinson-compatible: the induced permutation is `j ↦ j` or `j ↦ −j` (the origin is already removed). -/
def compatible (a l : Nat) : Bool :=
  (List.range 12).all (fun j => perm a l j == j) || (List.range 12).all (fun j => perm a l j == (12 - j) % 12)

theorem order_twelve : units.filter ord12 = [2, 6, 7, 11] := by decide

theorem charts_count : charts.length = 48 := by decide

theorem compatible_count : (charts.filter (fun c => compatible c.1 c.2)).length = 24 := by decide

theorem compatible_iff : ∀ c ∈ charts, compatible c.1 c.2 = (c.2 == 2 || c.2 == 7) := by decide

theorem skip_multiplier : ∀ a ∈ units, ∀ j ∈ List.range 12, perm a 6 j = (5 * j) % 12 ∧ perm a 11 j = (7 * j) % 12 := by decide

/-- The frame data of a ring digit: the compatible charts are the 12 origins × 2 orientations, one chart each. -/
theorem dihedral : ∀ j ∈ List.range 12, ∀ b : Bool,
    ((charts.filter (fun c => compatible c.1 c.2)).filter (fun c => dlog2 c.1 == j && ((c.2 == 2) == b))).length = 1 := by
  decide

end FRC.LandUse

#print axioms FRC.LandUse.charts_count
#print axioms FRC.LandUse.compatible_count
#print axioms FRC.LandUse.compatible_iff
#print axioms FRC.LandUse.skip_multiplier
#print axioms FRC.LandUse.dihedral
#print axioms FRC.LandUse.order_twelve
