#!/usr/bin/env python3
"""cluster_coherent.py — the cluster-core residual and the coherent addition of amplitudes (Section 6.2 of 32-dark).

The registered deep-regime force is an amplitude, and an amplitude adds the components of a source through their
coherence matrix (the paper's eq. cohsum). For mutually coherent components the boost over the smooth relation is
sqrt(N_eff), N_eff = (sum sqrt g_i)^2 / sum g_i (eq. neff). This script computes what that addition gives on the paper's
representative cluster, with the satellites of the K-band population of X-ray clusters, and what the residual needs.
The paper's result (row C12): N_eff rises outward where the residual falls, so the addition does not supply the
cluster-core residual. The residual is then read as ordinary matter under the relation.

Every number is computed by the chart functions of the framework (frc/chart_dark.py, two directories above this file).
This script replaces the one of September 2026, which stated the coherent addition as a conjecture for the residual
on an illustrative profile with six components.

    python3 cluster_coherent.py"""
import math, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.abspath(os.path.join(HERE, "..", "..")))
from frc import chart_dark as CD                                             # noqa: E402


def hr(t): print("\n" + "=" * 78 + "\n" + t + "\n" + "=" * 78)


def n_eff(g):
    """N_eff = (sum sqrt g_i)^2 / sum g_i for mutually coherent components."""
    return sum(math.sqrt(x) for x in g) ** 2 / sum(g)


hr("1. the coherent sum: N_eff = (sum sqrt g_i)^2 / sum g_i")
CASES = {"4 equal": [1, 1, 1, 1], "6 equal": [1] * 6, "central galaxy 4:1:1": [4, 1, 1], "central galaxy 9:1:1": [9, 1, 1]}
for name, g in CASES.items():
    print(f"  {name:>22}: N_eff = {n_eff(g):.3f}, boost sqrt(N_eff) = {math.sqrt(n_eff(g)):.3f}")
print("  equal components give N_eff = N; a dominant component lowers it")

hr("2. the representative cluster: the residual and the N_eff it needs")
nu_core, _, _ = CD.nu_core()
print(f"  the registration factor at the core, g_b/a0 = 0.1 and 0.25: {nu_core[0]:.2f} and {nu_core[1]:.2f}")
core = CD.cluster_core()
residual, neff = core["residual"], core["neff"]
for r, v in residual.items():
    print(f"  {r:>5} kpc: observed over registered {v:.2f}, N_eff needed {v * v:.1f}")
print(f"  satellites brighter than M_K = -21 inside r500 = {core['r500_kpc']:.0f} kpc: {core['satellites']:.0f}")

hr("3. the coherent sum over the gas, the central galaxy and the satellites")
for name, values in neff.items():
    print(f"  {name:>12}: " + ", ".join(f"{r} kpc {v:.1f}" for r, v in values.items()))
rises = all(v[1500] >= v[1000] >= v[250] for v in neff.values())
largest_250 = max(v[250] for v in neff.values())
print(f"  no selection falls outward: {rises}; the largest N_eff at 250 kpc is {largest_250:.1f} against the needed {residual[250] ** 2:.0f}")
print("  the coherent addition does not supply the cluster-core residual")

hr("4. the residual read as ordinary matter under the relation")
unseen = CD.cluster_unseen(step_kpc=5)
for r in unseen["unseen"]:
    print(f"  {r:>5} kpc: visible {unseen['visible'][r]:.3e}, needed {unseen['needed'][r]:.3e}, unseen {unseen['unseen'][r]:.3e} solar masses")
gas_ratio = unseen["unseen"][1000] / unseen["gas"][1000]
print(f"  the unseen mass inside 1 Mpc is {gas_ratio:.2f} times the gas inside 1 Mpc; the cumulative unseen mass peaks at {unseen['peak_kpc']} kpc")
print(f"  and falls to {unseen['unseen'][2000]:.2e} inside 2 Mpc: the shell between 1 and 2 Mpc would hold a negative unseen mass")
print("  with no unseen mass added beyond 1 Mpc the relation gives "
      + " and ".join(f"{100 * (v - 1):.0f} % more than the NFW total at {r} kpc" for r, v in unseen["held"].items()))
merger_lo, merger_hi = CD.merger_unseen()
print(f"  the two galaxy apertures of the merger need {merger_lo:.1f} to {merger_hi:.1f} x 1e12 solar masses of unseen mass inside 100 kpc")

hr("RESULT")
print("""  The coherent addition gives a boost that rises outward, where the residual falls: it does not account for the
  cluster-core residual (row C12). The residual stands as a measured datum that the construction does not explain.
  Read as ordinary matter it is 2.9 times the gas inside 1 Mpc, and no unseen component fits the representative
  profile beyond: the shell between 1 and 2 Mpc would hold a negative unseen mass. The profile has no stated
  uncertainties.""")
