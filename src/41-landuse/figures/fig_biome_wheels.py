"""fig_biome_wheels.py -- the two biome rings of the register of record (T27, stage F of T37). Per hemisphere: outer ring, the eight
sectors in the diagram palette (register_common.wheel_colour; the map's colours are the schema of colour_schemes.py, not this), numbered, each with its dominant Koeppen group and that group's share (the register_fit.py record and the
Koeppen column of the external table); middle rings, the Koeppen composition (the five groups) and the RESOLVE biome composition
(fourteen biomes) of every sector; inner disc, the phase density of the ring on the top plane (72 bins); at the centre the node count
and the plane-1 excess. A side panel keys the biomes and the Koeppen groups. Chart-grade [approx]. Output: figures/fig_biome_wheels.pdf."""
import numpy as np
from matplotlib.patches import Wedge
from register_common import *

R = load_record(); model = R['model']
fig = plt.figure(figsize=(TW, 4.2)); gs = fig.add_gridspec(1, 3, width_ratios=[1.15, 1.15, 0.72], wspace=0.0)
for h in (0, 1):
    ax = fig.add_subplot(gs[0, h]); fr = model['frames'][(1, h)]; cols = wheel_colours(h, B1); m = R['hemi'] == h
    Z = (R['X'][m] - fr['mu']) @ fr['comp'].T; th = (np.arctan2(Z[:, 1], Z[:, 0]) - fr['origin']) % (2 * np.pi); dig = R['digits'][m, 0]
    hist, edges = np.histogram(th, bins=72, range=(0, 2 * np.pi)); hist = np.sqrt(hist / hist.max())
    for i in range(72):
        a0 = np.degrees(edges[i]); a1 = np.degrees(edges[i + 1]); r = 0.26 + 0.22 * hist[i]; k = int(np.floor(edges[i] / (2 * np.pi) * B1))
        ax.add_patch(Wedge((0, 0), r, a0, a1, width=r - 0.26, facecolor=cols[k], edgecolor='none', alpha=0.9))
    for k in range(B1):
        a0 = 360.0 * k / B1; a1 = 360.0 * (k + 1) / B1; mk = m.copy(); mk[m] = dig == k
        kk = R['koppen'][mk]; kk = kk[kk > 0]; comp = np.array([np.sum([GROUP[v] == g for v in kk]) for g in 'ABCDE'], float)
        r0 = 0.52
        for g, v in zip('ABCDE', comp):
            if v == 0: continue
            dr = 0.14 * v / comp.sum(); ax.add_patch(Wedge((0, 0), r0 + dr, a0, a1, width=dr, facecolor=KOPPEN_MUTED[g], edgecolor='white', linewidth=0.3)); r0 += dr
        bb = R['biome'][mk]; bb = bb[bb > 0]; bc = np.bincount(bb, minlength=15)[1:15].astype(float); r0 = 0.68
        for bi in range(1, 15):
            v = bc[bi - 1]
            if v == 0: continue
            dr = 0.14 * v / bc.sum(); ax.add_patch(Wedge((0, 0), r0 + dr, a0, a1, width=dr, facecolor=BIOME_COL[bi], edgecolor='white', linewidth=0.3)); r0 += dr
        ax.add_patch(Wedge((0, 0), 1.0, a0, a1, width=0.16, facecolor=cols[k], edgecolor='white', linewidth=1.2))
        am = np.radians((a0 + a1) / 2); dom = 'ABCDE'[int(comp.argmax())] if comp.sum() else '-'; share = comp.max() / comp.sum() if comp.sum() else 0
        ax.text(1.2 * np.cos(am), 1.2 * np.sin(am), f'{k}\n{dom} {share:.2f}\n{np.median(np.abs(R["lat"][mk])):.0f}°', ha='center', va='center', fontsize=FS - 1, color=INK, linespacing=0.95)
    ax.text(0, 0, f"{HEMI[h]}\n{m.sum():,} nodes\nexcess {fr['excess']:.2f}", ha='center', va='center', fontsize=FS - 1, color=INK, linespacing=1.1)
    ax.set_title(f"{'north' if h == 0 else 'south'}: {'a circle' if not fr['arc'] else 'an arc'}, a sector\n{fr['width']:.1f} collision radii wide", fontsize=FS - 1, y=0.97, linespacing=1.0)
    ax.set_xlim(-1.45, 1.45); ax.set_ylim(-1.45, 1.45); ax.set_aspect('equal'); ax.axis('off')
ax = fig.add_subplot(gs[0, 2]); ax.axis('off')
hs = [plt.Line2D([], [], marker='s', linestyle='none', markersize=6, color=KOPPEN_MUTED[g], label=f'{g}  {KOPPEN_NAME[g]}') for g in 'ABCDE']
hs2 = [plt.Line2D([], [], marker='s', linestyle='none', markersize=6, color=BIOME_COL[b], label=BIOME_NAME[b]) for b in range(1, 15)]
leg1 = ax.legend(handles=hs, loc='upper left', frameon=False, fontsize=FS - 1, title='Köppen group (inner middle ring)', title_fontsize=FS - 1, labelspacing=0.5, bbox_to_anchor=(0.0, 0.98))
ax.add_artist(leg1)
ax.legend(handles=hs2, loc='lower left', frameon=False, fontsize=FS - 1, title='RESOLVE biome (outer middle ring)', title_fontsize=FS - 1, labelspacing=0.45, bbox_to_anchor=(0.0, 0.0))
fig.subplots_adjust(left=0.0, right=1.0, top=0.96, bottom=0.0)
savefig(fig, 'fig_biome_wheels.pdf')
