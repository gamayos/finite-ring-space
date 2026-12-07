#!/usr/bin/env python3
"""make_figures.py — the four figures of 32-dark (ticket T78; the generator of the paper's passes r21 and r22, 6 December 2026).

    fig_rar.pdf          Figure 1: the radial acceleration relation with the rational form, the binned SPARC residuals of
                         both forms, and the rotation curve of the exponential disk
    fig_mechanism.pdf    Figure 2: the first-passage collapse of the killed walk (seeded) and the rotation angle
    scatter_efe.pdf      Figure 3: the intrinsic scatter against the SPARC bins, and the outer curve in an outside field
    cluster_lensing.pdf  Figure 4: the schematic of the merging cluster, drawn from the stated model (see figure_4)

A figure is drawn at 6.27 in, the width of the paper's text block, so the paper includes it unscaled and 10 pt type prints
at 10 pt. The script reads the SPARC table and the chart functions of the framework (frc/data/sparc/RAR.mrt,
frc/chart_dark.py), two directories above this file, and needs scipy for the Bessel functions of the disk. It writes into
figures/ beside this file; the registry (darkcommon.py) adds a PNG copy of every figure.

    python3 make_figures.py"""
import math, os, sys
import numpy as np
import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec
import matplotlib.patheffects as pe
from scipy.special import i0, i1, k0, k1

HERE = os.path.dirname(os.path.abspath(__file__))
frc_root, out = os.path.abspath(os.path.join(HERE, "..", "..")), os.path.join(HERE, "figures")
os.makedirs(out, exist_ok=True)
sys.path.insert(0, frc_root)
from frc import chart_dark as CD                                             # noqa: E402

W = 6.27                                                                      # the text block: 452.97 pt
plt.rcParams.update({"font.size": 10, "axes.titlesize": 10, "axes.labelsize": 10, "legend.fontsize": 9,
                     "xtick.labelsize": 9, "ytick.labelsize": 9, "legend.handlelength": 1.6, "legend.borderaxespad": 0.4,
                     "legend.labelspacing": 0.3, "axes.titlepad": 5})
c = 2.998e8; G = 6.674e-11; Msun = 1.989e30; kpc = 3.086e19; Mpc = 1000 * kpc
a0 = c * (67.4 * 1000 / Mpc) / (2 * np.pi)
nu = lambda x: 1.0 / (1 - np.exp(-np.sqrt(x)))
nu_rat = lambda x: 0.5 * (1 + np.sqrt(1 + 4.0 / x))
alpha = lambda x: np.arcsin(np.sqrt(np.exp(-np.sqrt(x))))


def figure_1():
    """fig_rar.pdf: the relation, the binned SPARC residuals of both forms, the rotation curve."""
    rows = []
    for line in open(os.path.join(frc_root, "frc", "data", "sparc", "RAR.mrt")):
        f = line.split()
        if len(f) == 4:
            try: rows.append([float(v) for v in f])
            except ValueError: pass
    rows = np.array(rows); assert len(rows) == 2693, len(rows)
    lgb, lgo = rows[:, 0], rows[:, 2]
    edges = [-12.0 + 0.2 * k for k in range(18)]; bins = []
    for lo, hi in zip(edges[:-1], edges[1:]):
        m = (lgb >= lo) & (lgb < hi)
        if m.sum() < 10: continue
        xb = 10 ** lgb[m] / a0; res = lgo[m] - lgb[m] - np.log10(nu(xb))
        bins.append((0.5 * (lo + hi), res.mean(), res.std() / np.sqrt(len(res)), res.std(), len(res), np.log10(nu_rat(xb) / nu(xb)).mean()))
    bins = np.array(bins)
    print("Figure 1: bins", len(bins), "points", int(bins[:, 4].sum()), "of", len(rows),
          "; scatter in a bin %.3f to %.3f" % (bins[:, 3].min(), bins[:, 3].max()))
    fig = plt.figure(figsize=(W, 3.9)); gs = GridSpec(2, 2, height_ratios=[2.5, 1.0], hspace=0.08, wspace=0.42)
    ax0 = fig.add_subplot(gs[0, 0]); axr = fig.add_subplot(gs[1, 0], sharex=ax0); ax1 = fig.add_subplot(gs[:, 1])
    gb = np.logspace(-13, -8, 400); x = gb / a0
    ax0.loglog(gb, gb * nu(x), "b", lw=3.2, label="registered", zorder=2)
    ax0.loglog(gb, gb, "k--", lw=0.9, label="Newtonian, slope 1")
    ax0.loglog(gb, np.sqrt(gb * a0), "g-.", lw=1.0, label=r"deep, slope $\frac{1}{2}$")
    ax0.loglog(gb, gb * nu_rat(x), color="#ff66ff", ls=(0, (3, 3)), lw=1.3, label="rational form", zorder=3)   # drawn on the registered curve: the two differ by at most 0.02 dex
    ax0.axvline(a0, color="gray", ls=":", lw=0.8); ax0.text(a0 * 1.2, 1.6e-13, r"$a_0$", color="gray")
    ax0.set_ylabel(r"$g_{\rm obs}\ \mathrm{[m\,s^{-2}]}$"); ax0.set_title("Radial acceleration relation")
    ax0.legend(loc="upper left", frameon=False); ax0.set_xlim(1e-13, 1e-8); plt.setp(ax0.get_xticklabels(), visible=False)
    axr.axhline(0, color="b", lw=1.4)
    axr.semilogx(10 ** bins[:, 0], bins[:, 5], color="m", ls=":", lw=1.0, marker="s", ms=3.0, mfc="none")
    axr.errorbar(10 ** bins[:, 0], bins[:, 1], yerr=bins[:, 2], fmt="o", ms=3.2, color="k", lw=0.8, capsize=1.5)
    axr.text(0.97, 0.9, "SPARC bin means", transform=axr.transAxes, ha="right", va="top", fontsize=9)
    axr.axvline(a0, color="gray", ls=":", lw=0.8)
    axr.set_ylim(-0.06, 0.19); axr.set_xlabel(r"$g_{\rm bar}\ \mathrm{[m\,s^{-2}]}$"); axr.set_ylabel("residual [dex]")
    axr.set_xticks([1e-13, 1e-12, 1e-11, 1e-10, 1e-9, 1e-8])
    Mdisk, Rd = 5e10 * Msun, 3 * kpc
    r = np.linspace(0.1, 30, 300) * kpc; xd = r / (2 * Rd)
    vb2 = (G * Mdisk / Rd) * xd ** 2 * (i0(xd) * k0(xd) - i1(xd) * k1(xd)) * 2
    gbar = vb2 / r; vobs = np.sqrt(r * gbar * nu(gbar / a0))
    ax1.plot(r / kpc, np.sqrt(vb2) / 1000, "k--", lw=1.1, label="baryonic")
    ax1.plot(r / kpc, vobs / 1000, "b", lw=1.8, label="registered")
    ax1.set_xlabel("$r$ [kpc]"); ax1.set_ylabel("$v$ [km s$^{-1}$]"); ax1.set_title("Rotation curve")
    ax1.legend(loc="lower right", frameon=False); ax1.set_ylim(0, None)
    fig.subplots_adjust(left=0.125, right=0.985, top=0.93, bottom=0.125)
    fig.savefig(os.path.join(out, "fig_rar.pdf"))


def figure_2():
    """fig_mechanism.pdf: the first-passage law against the simulated walk, the rotation angle."""
    def escape_prob(a, q, trials=20000, seed=0):
        rng = np.random.default_rng(seed); esc = 0
        for _ in range(trials):
            pos = 0
            while True:
                if rng.random() < q: break
                pos += 1 if rng.random() < 0.5 else -1
                if pos >= a: esc += 1; break
        return esc / trials
    pts = np.array([(a * np.sqrt(2 * q), escape_prob(a, q, seed=a * 100 + int(q * 1000))) for a in (3, 5, 8, 10) for q in (0.01, 0.02, 0.04)])
    u = np.linspace(0, 3, 100)
    fig, ax = plt.subplots(1, 2, figsize=(W, 2.9))
    ax[0].plot(pts[:, 0], pts[:, 1], "o", ms=4.5, color="steelblue", label="simulated walk")
    ax[0].plot(u, np.exp(-u), "r-", lw=1.6, label=r"$e^{-A}$")
    ax[0].set_xlabel(r"$A=a\,\sqrt{2s}=\sqrt{x}$"); ax[0].set_ylabel("unresolved weight $q$")
    ax[0].set_title("First-passage law"); ax[0].legend(loc="upper right", frameon=False)
    xx = np.logspace(-3, 3, 400)
    ax[1].semilogx(xx, np.degrees(alpha(xx)), "r", lw=1.8)
    ax[1].axhline(37, color="gray", ls=":", lw=0.5)
    ax[1].axvline(1, color="gray", ls=":", lw=0.7); ax[1].text(1.4, 4, r"$a_0$", color="gray")
    ax[1].text(1.3e-3, 86.5, "wavenumber domain", fontsize=9, color="dimgray", va="center")
    ax[1].text(7e2, 7, "space domain", fontsize=9, color="dimgray", ha="right", va="bottom")
    ax[1].set_xlabel(r"$x=g_{\rm bar}/a_0$"); ax[1].set_ylabel(r"rotation angle $\alpha$ [deg]")
    ax[1].set_title(r"$\sin^2\alpha=e^{-\sqrt{x}}$"); ax[1].set_ylim(0, 92); ax[1].set_xticks([1e-3, 1e-2, 1e-1, 1, 10, 100, 1000])
    fig.subplots_adjust(left=0.095, right=0.985, top=0.91, bottom=0.165, wspace=0.34)
    fig.savefig(os.path.join(out, "fig_mechanism.pdf"))


def figure_3():
    """scatter_efe.pdf: the scatter law against the SPARC bins, the disk in an outside field (the chart module's functions)."""
    a0c = CD.floor(); bound = CD.delta_alpha_bound(0.04, 1.0)
    n_pts, rms, exp_rms, intr, mean, bins = CD.sparc_residuals()
    xs = [10 ** (-2.5 + 5 * k / 400) for k in range(401)]
    M, Rd, rout = (float(v) for v in CD.DATA["galactic"]["efe_disk"])
    radii = [0.3 + (rout - 0.3) * k / 199 for k in range(200)]
    kpc_si = CD._si()[2]
    vb = CD.disk_curve(M, Rd, radii)[0]
    x_in = [(v * 1e3) ** 2 / (r * kpc_si) / a0c for v, r in zip(vb, radii)]
    def baryonic(e):
        if e == 0: return 0.0
        lo, hi = 1e-9, 10.0
        for _ in range(100):
            mid = math.sqrt(lo * hi)
            lo, hi = (mid, hi) if mid * CD.nu(mid) < e else (lo, mid)
        return lo
    def speed(x, r, y): return math.sqrt(r * kpc_si * x * a0c * CD.nu(y)) / 1e3
    curves = []
    for e in (0.0, 0.1, 0.5):
        eb = baryonic(e)
        curves.append((e, [speed(x, r, math.hypot(x, eb)) for x, r in zip(x_in, radii)], [speed(x, r, x + eb) for x, r in zip(x_in, radii)],
                       [speed(x, r, abs(x - eb)) for x, r in zip(x_in, radii)]))
    print("Figure 3: outer speeds " + "; ".join(f"e = {e:g}: {p[-1]:.1f}, sides {n[-1]:.1f} and {f[-1]:.1f}" for e, p, n, f in curves))
    fig, ax = plt.subplots(1, 2, figsize=(W, 3.1))
    ax[0].plot(xs, [CD.scatter_at_angle(x, bound) for x in xs], color="#1f4e9c", lw=1.8, label=rf"$\delta\alpha={bound:.1f}^\circ$")
    for deg, ls in ((6, "--"), (11, ":")):
        ax[0].plot(xs, [CD.scatter_at_angle(x, deg) for x in xs], color="#b2452c", lw=1.2, ls=ls, label=rf"$\delta\alpha={deg}^\circ$")
    cx = [10 ** (0.5 * (float(lo) + float(hi))) for lo, hi in bins]; cy = [v[1] for v in bins.values()]
    xerr = [[cc - 10 ** float(lo) for cc, (lo, hi) in zip(cx, bins)], [10 ** float(hi) - cc for cc, (lo, hi) in zip(cx, bins)]]
    ax[0].errorbar(cx, cy, xerr=xerr, fmt="o", color="black", ms=4, capsize=0, lw=1.0, label="SPARC bins")
    ax[0].axvline(1, color="gray", ls=":", lw=0.8); ax[0].text(1.25, 0.012, r"$a_0$", color="gray")
    ax[0].set_xscale("log"); ax[0].set_xlim(10 ** -2.5, 10 ** 2.5); ax[0].set_ylim(0, 0.30); ax[0].set_xticks([1e-2, 1e-1, 1, 10, 100])
    ax[0].set_xlabel(r"$x=g_{\rm bar}/a_0$"); ax[0].set_ylabel(r"intrinsic scatter $\sigma$ [dex]")
    ax[0].set_title("Intrinsic scatter"); ax[0].legend(loc="upper right", frameon=False)
    for (e, perp, near, far), col in zip(curves, ("black", "#4bd14b", "#d62728")):
        # e = 0 and e = 0.1 differ by less than 1 km/s: the thinner green line is drawn on the thicker black one
        ax[1].plot(radii, perp, color=col, lw={0.0: 3.4, 0.1: 1.2}.get(e, 1.6), zorder={0.0: 2, 0.1: 4}.get(e, 3), label=rf"$e={e:g}$")
        if e == 0.1:
            ax[1].plot(radii, near, color=col, lw=1.1, ls="--", label=rf"$e={e:g}$, in the plane"); ax[1].plot(radii, far, color=col, lw=1.1, ls="--")
    ax[1].set_xlabel("$r$ [kpc]"); ax[1].set_ylabel("$v$ [km s$^{-1}$]"); ax[1].set_title("Disk in an outside field")
    ax[1].set_xlim(0, rout); ax[1].set_ylim(0, None); ax[1].legend(loc="lower right", frameon=False)
    fig.subplots_adjust(left=0.105, right=0.985, top=0.92, bottom=0.155, wspace=0.30)
    fig.savefig(os.path.join(out, "scatter_efe.pdf"))


def figure_4():
    """cluster_lensing.pdf: the coherence weight on a schematic merger. The model: gas of surface density
    exp(−r²/2σ_g²) with σ_g = 300 kpc at the centre, of five times the mass of the galaxies; two clumps of galaxies at
    x = ±420 kpc with σ = 150 kpc. The enhancement follows the surface density weighted by w_c. Left: w_c = 1 for the
    gas and the galaxies. Right: w_c = 0 for the shocked gas. The marks are the maxima of the weighted density."""
    g = np.linspace(-1500, 1500, 301); X, Y = np.meshgrid(g, g)
    sg, ss, d = 300.0, 150.0, 420.0
    gas = 5.0 / (2 * np.pi * sg ** 2) * np.exp(-(X ** 2 + Y ** 2) / (2 * sg ** 2))
    gal = sum(0.5 / (2 * np.pi * ss ** 2) * np.exp(-((X - x0) ** 2 + Y ** 2) / (2 * ss ** 2)) for x0 in (-d, d))
    fig, ax = plt.subplots(1, 2, figsize=(W, 3.25), sharey=True)
    for a, wgas, title in ((ax[0], 1.0, "coherence-blind"), (ax[1], 0.0, "coherence-weighted")):
        enh = wgas * gas + gal
        a.imshow(gas, extent=(-1500, 1500, -1500, 1500), origin="lower", cmap="Blues", vmin=0, vmax=gas.max() * 1.15)
        a.contour(X, Y, enh, levels=np.linspace(0.3, 0.95, 6) * enh.max(), colors="k", linewidths=0.7)
        peaks = [(-d, 0), (d, 0)] if wgas == 0 else [(0, 0)]
        a.plot([-d, d], [0, 0], "*", color="red", ms=14, ls="none", label="galaxies")
        a.plot([p[0] for p in peaks], [p[1] for p in peaks], "x", color="#00b400", ms=9, mew=1.6, ls="none", label="peak",   # a cross with a thin white edge: it reads on the gas,
               path_effects=[pe.withStroke(linewidth=2.5, foreground="white")])                                              # and the star of the galaxies stays visible under it
        j = np.unravel_index(np.argmax(enh), enh.shape); assert min(abs(X[j] - p[0]) + abs(Y[j]) for p in peaks) < 25, (X[j], Y[j])
        a.set_title(title); a.set_xlabel("$x$ [kpc]"); a.set_xticks([-1000, 0, 1000]); a.set_yticks([-1000, 0, 1000])
        a.legend(loc="upper right", frameon=False, handletextpad=0.2)
    ax[0].set_ylabel("$y$ [kpc]")
    fig.subplots_adjust(left=0.115, right=0.985, top=0.92, bottom=0.15, wspace=0.08)
    fig.savefig(os.path.join(out, "cluster_lensing.pdf"))


for f, name in ((figure_1, "fig_rar"), (figure_2, "fig_mechanism"), (figure_3, "scatter_efe"), (figure_4, "cluster_lensing")): f(); print(name + ".pdf saved")
