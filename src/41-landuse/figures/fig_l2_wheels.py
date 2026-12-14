"""fig_l2_wheels.py -- the sixteen second-level prefixes of the register of record (T27; T37 stage G, 13 December 2026): one wheel per
(hemisphere, biome digit) in the order of the biome rings. Outer ring: the sixteen sectors of a ring prefix, or the sixteen codewords
of a codebook prefix, in the diagram palette (register_common.wheel_colour; the map's colours are the schema of colour_schemes.py), numbered 0-F, each with its dominant Koeppen group and that
group's share. Middle ring: the Koeppen composition (the five groups) of every sector or codeword. Inner disc: for a ring prefix the
phase density of the prefix's residual on its top plane (72 bins, square-root scaled); for a codebook prefix the occupancy of the
sixteen codewords. At the centre the prefix (N5), its node count, the plane-1 excess and the verdict of the rule. Chart-grade
[approx]: the frame data of record (register_frames.npz) and census counts. Output: figures/fig_l2_wheels.pdf."""
import numpy as np
from matplotlib.patches import Wedge
from register_common import *

from register import read_level

def ph_of(R, model, m, h, b):
    """the phase of the nodes m (all in prefix (h, b)) on the top plane of the L2 frame of that prefix, from the origin of the frame."""
    _, R1 = read_level(model['frames'][(1, h)], R['X'][m]); fr = model['frames'][(2, h * 16 + b)]
    Z = (R1 - fr['mu']) @ fr['comp'].T; return (np.arctan2(Z[:, 1], Z[:, 0]) - fr['origin']) % (2 * np.pi)

R = load_record(); model = R['model']
fig, axes = plt.subplots(4, 4, figsize=(TW, 7.0))
for i, ax in enumerate(axes.ravel()):
    h, b = i // 8, i % 8; fr = model['frames'].get((2, h * 16 + b)); kind = level2_kind(model, h, b)
    m = (R['hemi'] == h) & (R['digits'][:, 0] == b); dig = R['digits'][m, 1]; n = int(m.sum())
    cols = [wheel_colour(h, k, B) for k in range(B)]
    ring = fr is not None and fr['ring']
    if ring:   # the phase density of the residual on the prefix's top plane
        th = ph_of(R, model, m, h, b); hist, edges = np.histogram(th, bins=72, range=(0, 2 * np.pi)); hist = np.sqrt(hist / max(hist.max(), 1))
        for j in range(72):
            a0 = np.degrees(edges[j]); a1 = np.degrees(edges[j + 1]); r = 0.26 + 0.24 * hist[j]; k = int(np.floor(edges[j] / (2 * np.pi) * B))
            ax.add_patch(Wedge((0, 0), r, a0, a1, width=r - 0.26, facecolor=cols[k], edgecolor='none', alpha=0.9))
    else:      # the occupancy of the sixteen codewords
        occ = np.bincount(dig, minlength=B)[:B].astype(float); occ = np.sqrt(occ / max(occ.max(), 1))
        for k in range(B):
            a0 = 360.0 * k / B + 1.5; a1 = 360.0 * (k + 1) / B - 1.5; r = 0.26 + 0.24 * occ[k]
            ax.add_patch(Wedge((0, 0), r, a0, a1, width=r - 0.26, facecolor=cols[k], edgecolor='none', alpha=0.9))
    for k in range(B):
        a0 = 360.0 * k / B; a1 = 360.0 * (k + 1) / B; mk = m.copy(); mk[m] = dig == k
        kk = R['koppen'][mk]; kk = kk[kk > 0]; comp = np.array([np.sum([GROUP[v] == g for v in kk]) for g in 'ABCDE'], float); r0 = 0.56
        for g, v in zip('ABCDE', comp):
            if v == 0: continue
            dr = 0.20 * v / comp.sum(); ax.add_patch(Wedge((0, 0), r0 + dr, a0, a1, width=dr, facecolor=KOPPEN_MUTED[g], edgecolor='white', linewidth=0.3)); r0 += dr
        ax.add_patch(Wedge((0, 0), 1.0, a0, a1, width=0.18, facecolor=cols[k], edgecolor='white', linewidth=0.8))
        am = np.radians((a0 + a1) / 2); dom = 'ABCDE'[int(comp.argmax())] if comp.sum() else '-'; share = comp.max() / comp.sum() if comp.sum() else 0
        rl = 1.15 if k % 2 == 0 else 1.47
        ax.text(rl * np.cos(am), rl * np.sin(am), f'{k:X}\n{dom} {share:.2f}' if comp.sum() else f'{k:X}', ha='center', va='center', fontsize=FS - 3, color=INK, linespacing=0.9)
    ax.text(0, 0, f"{HEMI[h]}{b}\n{n:,}", ha='center', va='center', fontsize=FS - 1.5, color=INK, linespacing=1.0)
    ex = (f"{fr['excess']:.3f}" if (fr is not None and not ring and round(fr['excess'], 2) >= 0.30) else f"{fr['excess']:.2f}") if fr is not None else ''   # a codebook prefix whose excess rounds to the threshold is printed to three decimals
    verdict = (f"{HEMI[h]}{b}: " + (f"ring, {fr['width']:.1f} radii" if ring else 'codebook') + f", excess {ex}") if fr is not None else f'{HEMI[h]}{b}: shared codebook'
    ax.set_title(verdict, fontsize=FS - 1.5, y=0.985)
    ax.set_xlim(-1.68, 1.68); ax.set_ylim(-1.68, 1.68); ax.set_aspect('equal'); ax.axis('off')
hs = [plt.Line2D([], [], marker='s', linestyle='none', markersize=6, color=KOPPEN_MUTED[g], label=f'{g}  {KOPPEN_NAME[g]}') for g in 'ABCDE']
fig.legend(handles=hs, loc='lower center', ncol=5, frameon=False, fontsize=FS - 1, title='Köppen group (middle ring)', title_fontsize=FS - 1, bbox_to_anchor=(0.5, 0.0), columnspacing=1.6, handletextpad=0.4)
fig.subplots_adjust(wspace=0.0, hspace=0.12, left=0.0, right=1.0, top=0.985, bottom=0.05)
savefig(fig, 'fig_l2_wheels.pdf')
