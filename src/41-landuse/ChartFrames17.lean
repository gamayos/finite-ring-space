/-!
41-landuse, task T37 (decisions D41-a to D45 of 12 December 2026): the chart proposition at the hexadecimal register's pair
`(L, p) = (16, 17)`. A ring level has `L = 16` sectors, one hexadecimal digit, and `16 = p − 1` for the shell `F_17`
(`p = 4κ + 1` with `κ = 4`): the sector cycle is the whole unit group `C_16 = F_17^×`, one coset (`q = 1`). The primitive root
`g = 3` frames the shell and is itself the adjacency step, `λ₀ = g = 3`, the unit of order sixteen.

A chart of the cycle is `j ↦ a λ^j` with `a` a unit and `λ` of order sixteen (row F4 of 9-system, the import A12):
`16 · φ(16) = 128` charts. Read on the cycle of its own labels by the logarithm to the base `λ₀`, a chart induces the permutation
`j ↦ log₃(a λ^j) − log₃ a mod 16` of `Z/16`. Theorems (Lean core, no axioms; `decide` on the enumeration):
* `order_sixteen`     — the units of order sixteen are the eight primitive roots `3, 5, 6, 7, 10, 11, 12, 14`;
* `charts_count`      — the charts number `128 = (17 − 1) φ(16)`;
* `compatible_count`  — the adjacency-preserving charts number `32 = 2 · 16`;
* `compatible_iff`    — a chart is compatible exactly when its multiplier is `λ₀` or `λ₀⁻¹` (`3` or `6`);
* `skip_multiplier`   — `10 = 3³` induces `j ↦ 3j`, `5 = 3⁵` induces `j ↦ 5j`, `11 = 3⁷` induces `j ↦ 7j`;
* `dihedral`          — on the one coset, each origin `j < 16` and each orientation occurs in exactly one compatible chart:
                        the `2L = 32` elements of the dihedral orbit.
`ChartFramesGeneral.lean` proves the same for every `L ≥ 3` and every `q`; `chart_frames.py` enumerates sixty-five pairs, `(16, 17)`
among them.
-/
set_option maxRecDepth 4096

namespace FRC.LandUse.Hex

def p : Nat := 17
def L : Nat := 16
def g : Nat := 3
def lam0 : Nat := 3
def units : List Nat := List.range' 1 16
def pw (l j : Nat) : Nat := (l ^ j) % p
/-- `λ` has order sixteen in `F_17^×`. -/
def ord16 (l : Nat) : Bool := pw l 16 == 1 && (List.range' 1 15).all (fun k => pw l k != 1)
/-- The charts `(a, λ)`: `a` a unit, `λ` of order sixteen. -/
def charts : List (Nat × Nat) := units.flatMap (fun a => (units.filter ord16).map (fun l => (a, l)))
/-- The label of sector `j` in the chart `(a, λ)`: `a λ^j`. -/
def label (a l j : Nat) : Nat := (a * pw l j) % p
/-- The discrete logarithm to the base `g = 3` on `F_17^×`; the position on the one coset. -/
def dlog3 (x : Nat) : Nat := ((List.range 16).find? (fun e => pw g e == x)).getD 0
def posOn (x : Nat) : Nat := dlog3 x
/-- The permutation of `Z/16` induced by the chart, read on the cycle of `λ₀`. -/
def perm (a l j : Nat) : Nat := (posOn (label a l j) + 16 - posOn a) % 16
/-- Adjacency-preserving: the induced permutation is `j ↦ j` or `j ↦ −j` (the origin already removed). -/
def compatible (a l : Nat) : Bool :=
  (List.range 16).all (fun j => perm a l j == j) || (List.range 16).all (fun j => perm a l j == (16 - j) % 16)

theorem order_sixteen : units.filter ord16 = [3, 5, 6, 7, 10, 11, 12, 14] := by decide

theorem lam0_pows : pw lam0 3 = 10 ∧ pw lam0 5 = 5 ∧ pw lam0 7 = 11 ∧ pw lam0 9 = 14 ∧ pw lam0 11 = 7 ∧ pw lam0 13 = 12 ∧ pw lam0 15 = 6 := by decide

theorem charts_count : charts.length = 128 := by decide

theorem compatible_count : (charts.filter (fun c => compatible c.1 c.2)).length = 32 := by decide

theorem compatible_iff : ∀ c ∈ charts, compatible c.1 c.2 = (c.2 == 3 || c.2 == 6) := by decide

theorem skip_multiplier : ∀ a ∈ units, ∀ j ∈ List.range 16,
    perm a 10 j = (3 * j) % 16 ∧ perm a 5 j = (5 * j) % 16 ∧ perm a 11 j = (7 * j) % 16 := by decide

/-- On the one coset, each origin and each orientation in exactly one compatible chart: the dihedral orbit of thirty-two. -/
theorem dihedral : ∀ j ∈ List.range 16, ∀ b : Bool,
    ((charts.filter (fun c => compatible c.1 c.2)).filter (fun c => posOn c.1 == j && ((c.2 == 3) == b))).length = 1 := by
  decide

end FRC.LandUse.Hex

#print axioms FRC.LandUse.Hex.order_sixteen
#print axioms FRC.LandUse.Hex.lam0_pows
#print axioms FRC.LandUse.Hex.charts_count
#print axioms FRC.LandUse.Hex.compatible_count
#print axioms FRC.LandUse.Hex.compatible_iff
#print axioms FRC.LandUse.Hex.skip_multiplier
#print axioms FRC.LandUse.Hex.dihedral
