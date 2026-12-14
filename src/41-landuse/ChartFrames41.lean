/-!
41-landuse, task T35 (decision D37-a of 11 December 2026): the chart proposition at the decimal register's laboratory pair
`(L, p) = (10, 41)`. The ring level has `L = 10` sectors; the smallest Subject shell whose unit cycle contains a ten-cycle is
`F_41` (`p = 4κ + 1` with `κ = 10`; `10 ∣ 40 = p − 1`, `q = 4`). The primitive root `g = 6` frames the shell; the adjacency step
is `λ₀ = g^4 = 25`, the unit of order ten; the four cosets of `⟨25⟩` in `F_41^×` are `6^i ⟨25⟩`, `i < 4`.

A chart of the cycle is `j ↦ a λ^j` with `a` a unit and `λ` of order ten (row F4 of 9-system, the import A12): `40 · φ(10) = 160`
charts. Read on the coset `a⟨λ₀⟩` of its own labels by the logarithm to the base `λ₀`, a chart induces the permutation
`j ↦ (log₆(a λ^j) − log₆ a) / 4 mod 10` of `Z/10`. Theorems (Lean core, no axioms; `decide` on the enumeration, `maxRecDepth` raised for the 160-element list):
* `order_ten`         — the units of order ten are `4 = 25³, 23 = 25⁹, 25, 31 = 25⁷`;
* `charts_count`      — the charts number `160 = (41 − 1) φ(10)`;
* `compatible_count`  — the adjacency-preserving charts number `80 = 2 · 40`;
* `compatible_iff`    — a chart is compatible exactly when its multiplier is `λ₀` or `λ₀⁻¹` (`25` or `23`);
* `skip_multiplier`   — `4 = 25³` induces `j ↦ 3j` and `31 = 25⁷` induces `j ↦ 7j`;
* `dihedral`          — on each of the four cosets, each origin `j < 10` and each orientation occurs in exactly one compatible
                        chart: the `2L = 20` elements of the dihedral orbit, four cosets of twenty.
`ChartFramesGeneral.lean` proves the same for every `L ≥ 3` and every `q`; `chart_frames.py` enumerates sixty-five pairs, `(10, 41)`
among them.
-/
set_option maxRecDepth 4096

namespace FRC.LandUse.Decimal

def p : Nat := 41
def L : Nat := 10
def g : Nat := 6
def lam0 : Nat := 25
def units : List Nat := List.range' 1 40
def pw (l j : Nat) : Nat := (l ^ j) % p
/-- `λ` has order ten in `F_41^×`. -/
def ord10 (l : Nat) : Bool := pw l 10 == 1 && (List.range' 1 9).all (fun k => pw l k != 1)
/-- The charts `(a, λ)`: `a` a unit, `λ` of order ten. -/
def charts : List (Nat × Nat) := units.flatMap (fun a => (units.filter ord10).map (fun l => (a, l)))
/-- The label of sector `j` in the chart `(a, λ)`: `a λ^j`. -/
def label (a l j : Nat) : Nat := (a * pw l j) % p
/-- The discrete logarithm to the base `g = 6` on `F_41^×`. -/
def dlog6 (x : Nat) : Nat := ((List.range 40).find? (fun e => pw g e == x)).getD 0
/-- The coset of `⟨λ₀⟩` a unit lies in (`log₆ mod 4`) and its position on the coset (`log₆ / 4`). -/
def coset (x : Nat) : Nat := dlog6 x % 4
def posOn (x : Nat) : Nat := dlog6 x / 4
/-- The permutation of `Z/10` induced by the chart, read on the cycle of `λ₀` within the coset of `a`. -/
def perm (a l j : Nat) : Nat := (posOn (label a l j) + 10 - posOn a) % 10
/-- Adjacency-preserving: the induced permutation is `j ↦ j` or `j ↦ −j` (the origin already removed). -/
def compatible (a l : Nat) : Bool :=
  (List.range 10).all (fun j => perm a l j == j) || (List.range 10).all (fun j => perm a l j == (10 - j) % 10)

theorem order_ten : units.filter ord10 = [4, 23, 25, 31] := by decide

theorem lam0_pows : pw lam0 3 = 4 ∧ pw lam0 7 = 31 ∧ pw lam0 9 = 23 := by decide

theorem charts_count : charts.length = 160 := by decide

theorem compatible_count : (charts.filter (fun c => compatible c.1 c.2)).length = 80 := by decide

theorem compatible_iff : ∀ c ∈ charts, compatible c.1 c.2 = (c.2 == 25 || c.2 == 23) := by decide

theorem skip_multiplier : ∀ a ∈ units, ∀ j ∈ List.range 10, perm a 4 j = (3 * j) % 10 ∧ perm a 31 j = (7 * j) % 10 := by decide

/-- On each coset, each origin and each orientation in exactly one compatible chart: four dihedral orbits of twenty. -/
theorem dihedral : ∀ i ∈ List.range 4, ∀ j ∈ List.range 10, ∀ b : Bool,
    ((charts.filter (fun c => compatible c.1 c.2)).filter (fun c => coset c.1 == i && posOn c.1 == j && ((c.2 == 25) == b))).length = 1 := by
  decide

end FRC.LandUse.Decimal

#print axioms FRC.LandUse.Decimal.order_ten
#print axioms FRC.LandUse.Decimal.lam0_pows
#print axioms FRC.LandUse.Decimal.charts_count
#print axioms FRC.LandUse.Decimal.compatible_count
#print axioms FRC.LandUse.Decimal.compatible_iff
#print axioms FRC.LandUse.Decimal.skip_multiplier
#print axioms FRC.LandUse.Decimal.dihedral
