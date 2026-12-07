#!/usr/bin/env python3
"""predictions.py — the five predictions of 32-dark as the paper states them, with their present confrontations.

    P1  the redshift law a0(z) = cH(z)/2pi
    P2  the two-variable form of the intrinsic scatter, to first order in the spread
    P3  wide pairs in the Galactic field, on the law of the pair
    P5  cluster gas in the enhancement only while bulk-coherent
    P6  one global, isotropic scale

Every number is computed by the chart functions of the framework (frc/chart_dark.py, two directories above this file),
which the framework's ledger file frc/ledgers/p32_dark.py checks against the paper's numerals. This script prints the
numbers; the registry (darkcommon.py) applies the tolerances. It replaces the script of September 2026, which tested
the offset of pressure-supported systems and wide pairs in a field of 1.8 a0.

    python3 predictions.py"""
import math, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.abspath(os.path.join(HERE, "..", "..")))
from frc import chart_dark as CD                                             # noqa: E402


def hr(t): print("\n" + "=" * 78 + "\n" + t + "\n" + "=" * 78)


a0 = CD.floor()
print(f"a0 = c H0/2pi = {a0:.4e} m/s^2")

# ---------------------------------------------------------------------------------------------------------------------
hr("P1. the redshift law a0(z) = cH(z)/2pi")
pct, a1, rise = CD.ez_quarter()
print(f"  at fixed baryonic mass v_flat rises by {pct[0]:.1f} %, {pct[1]:.1f} % and {pct[2]:.1f} % at z = 0.5, 1, 2")
print(f"  the transition at z = 1: {a1:.3e} m/s^2, a rise of {rise:.2e}")
excess, excess_dex, excess_se = CD.refit_excess()
print(f"  the refit's amplitude is {100 * excess:.0f} % above the floor ({excess_dex:.2f} dex, {excess_se:.1f} of its standard errors)")
XS = (0.02, 0.1, 0.3, 1.0)                                                   # x_f, the modelled baryonic acceleration over the fitted scale
offsets = {(k, law): [CD.offset_needed(k, x, law) for x in XS] for k in (0, 1) for law in (False, True)}
for (k, law), v in offsets.items():
    print(f"  offsets of the baryonic acceleration, {'first' if k == 0 else 'last'} bin, {'the law' if law else 'a constant 1.20e-10'}: "
          + ", ".join(f"{t:.3f}" for t in v) + " dex at x_f = 0.02, 0.1, 0.3, 1")
crossing = CD.offset_crossing(1, 0.2)
print(f"  in the last bin a constant scale needs more than the survey's 0.2 dex below x_f = {crossing:.2f}")
shifts = (CD.mass_shift(1), CD.mass_shift(1, 0.3), CD.mass_shift(1, 1.0))
print("  the baryonic mass at fixed speed and fixed radius at z = 1: " + ", ".join(f"{s:.3f}" for s in shifts)
      + " dex (deep; x = 0.3 and x = 1, the count ratio at c H0/2pi)")
identity = [CD.speed_identity(x, dR, da) for x in (0.3, 1.0) for dR, da in ((1, 0), (0, 1))]
print("  zeta dlnM = (2 zeta - 1) dlnR - (1 - zeta) dlna0 at fixed speed: solved and first-order values "
      + "; ".join(f"{a:.5f}, {b:.5f}" for a, b in identity))
tension = (CD.zero_point_tension(1.0), CD.zero_point_tension())
tension_local = (CD.zero_point_tension(1.0, local=True), CD.zero_point_tension(local=True))
normalisation, carried = CD.local_zero_point()
print(f"  the measured zero point 0.00 +- 0.06 dex at the local slope: {tension[0]:.1f} to {tension[1]:.1f} standard errors from the law at fixed radius;")
print(f"  the local intercept's 0.16 dex is the slope's 0.08 over two decades of speed ({carried:.2f}) and does not add at fixed slope;")
print(f"  there, for samples of one mean speed, the local relation adds {normalisation:.3f} dex and the count is {tension_local[0]:.1f} to {tension_local[1]:.1f};")
print("  the gas masses are not measured and the radii are not compared, so this tension does not decide")

# ---------------------------------------------------------------------------------------------------------------------
hr("P2. the intrinsic scatter, to first order in the spread")
spread = CD.delta_alpha_bound(0.04, 1.0)
sigma = [CD.scatter_at_angle(x, spread) for x in (1.0, 0.1, 0.01)]
rise_deep = CD.scatter_rise()
print(f"  0.04 dex at x = 1 is a spread of {spread:.1f} degrees")
print("  at that spread the first-order scatter is " + ", ".join(f"{s:.3f}" for s in sigma) + " dex at x = 1, 0.1, 0.01")
print("  tan(alpha) x^(1/4) at x = 1e-2, 1e-3, 1e-4: " + ", ".join(f"{r:.3f}" for r in rise_deep) + " (the coefficient rises as x^(-1/4))")
print("  confrontation: not tested; the SPARC bins neither confirm nor reject one spread")

# ---------------------------------------------------------------------------------------------------------------------
hr("P3. wide pairs in the Galactic field")
field = CD.galactic_field()
wide = CD.pair_orientation(40, 0.75, 0.75); close = CD.pair_orientation(10, 0.75, 0.75)
print(f"  the baryonic field at the Sun: {field:.2f} a0; the internal field equals it at {CD.pair_crossing():.1f} kAU")
print(f"  two stars of 0.75 solar masses at 40 kAU: the orientation mean of the factor is {wide[0]:.3f} in acceleration,")
print(f"  {100 * (math.sqrt(wide[0]) - 1):.0f} % in velocity; at 10 kAU the factor runs from {close[1]:.3f} to {close[2]:.3f}")
pairs_mean, pairs_lo, pairs_hi, pairs_sigma = CD.pairs_confrontation()
print(f"  on the 27 pairs below 1e-9 m/s^2 the law gives {pairs_mean:.3f} in velocity ({pairs_lo:.2f} to {pairs_hi:.2f}),")
print(f"  {pairs_sigma:.1f} standard errors above the fitted factor of that sample: a tension")

# ---------------------------------------------------------------------------------------------------------------------
hr("P5. cluster gas in the enhancement only while bulk-coherent")
models, (ratio_lo, ratio_hi) = CD.merger_apertures()
sub, main = models["sub"], models["main"]
print(f"  1E 0657-558, the shocked gas at weight zero: {sub[0]:.1f} at the galaxies and {sub[1]:.1f} at the gas peak of the")
print(f"  subcluster, {main[0]:.1f} and {main[1]:.1f} in the main cluster (1e12 solar masses)")
print(f"  with every baryon at the galaxies coherent the ratios of galaxies to gas peak are {sub[2] / sub[1]:.2f} and {main[2] / main[1]:.2f}")
print(f"  the measured lensing mass of the galaxy apertures is {ratio_lo:.1f} to {ratio_hi:.1f} times the model: undecided")

# ---------------------------------------------------------------------------------------------------------------------
hr("P6. one global, isotropic scale")
monotone = CD.monotone_grid()
print(f"  the registered acceleration g_b nu(g_b/a0) rises with g_b on the grid: {monotone}")
print("  confrontation: lensing perturbers without detected light and one stream gap are candidates, undecided")

hr("SUMMARY: falsifiers")
print("""  P1  a transition at redshift away from cH(z)/2pi
  P2  at spreads measured independently, a scatter that does not follow the coefficient
  P3  Newtonian wide pairs
  P5  a lensing excess that follows the shocked gas of a merger, or no difference between relaxed and merging clusters
  P6  a dependence of a0 on direction or density beyond the outside field, or dark substructure""")
