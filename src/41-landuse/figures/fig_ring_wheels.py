"""fig_ring_wheels.py -- V3 of the atlas (T27): the ring wheel per class on the census, under the frame of record (T12). Outer ring:
the twelve sectors in the colour system, numbered, each annotated with its dominant Koeppen group and that group's share (decision
D5-a of 11 December; the table `design` of t13_results.json, T13). Middle ring: the Koeppen composition of every sector (the five
groups A-E, stacked). Inner disc: the phase density of the class ring on the top plane (72 bins; for an unordered class the top-plane
phase is drawn in grey, the digit being the fallback index). The inset states the ladder reading of rule R2: the plane-1 excess and
the verdict (t12_results.json). Chart-grade [approx]. Output: figures/fig_ring_wheels.pdf."""
import json, numpy as np
from matplotlib.patches import Wedge
from atlas_common import *

R = load_register(); fr = load_frames()
T13 = json.load(open(os.path.join(VAL, 't13_global', 't13_results.json')))['design']
T12 = json.load(open(os.path.join(VAL, 't12_global', 't12_results.json')))['design']
GROUPS = ['A', 'B', 'C', 'D', 'E']
fig, axes = plt.subplots(4, 3, figsize=(TW, 8.6))
for ax, c in zip(axes.ravel(), ORDER):
    m = R['y'] == c; arc = fr[c]['arc']; ring = fr[c]['ring']; cols = sector_colours(arc); span = 300 if arc else 360
    th = phase(fr[c], R['X'][m]); d = T13[str(c)]; comp = np.array(d['composition'], float); dom = {row[0]: row for row in d['dominance']}
    # the phase density, inner disc (radius 0.30 .. 0.58)
    h, edges = np.histogram(th, bins=72, range=(0, 2 * np.pi)); h = h / h.max()
    for i in range(72):
        a0 = np.degrees(edges[i]); a1 = np.degrees(edges[i + 1]); r = 0.30 + 0.28 * h[i]
        k = int(np.floor(edges[i] / (2 * np.pi) * B2)); col = cols[k] if (ring and (not arc or edges[i] < np.radians(span))) else '#9a9a9a'
        ax.add_patch(Wedge((0, 0), r, a0, a1, width=r - 0.30, facecolor=col, edgecolor='none', alpha=0.9))
    # the Koeppen composition, middle ring (0.62 .. 0.80), stacked by group within each sector wedge
    for k in range(B2):
        tot = comp[k].sum(); a0 = span * k / B2 if ring else 360 * k / B2; a1 = span * (k + 1) / B2 if ring else 360 * (k + 1) / B2
        if tot == 0: continue
        r0 = 0.62
        for g, v in zip(GROUPS, comp[k]):
            if v == 0: continue
            dr = 0.18 * v / tot; ax.add_patch(Wedge((0, 0), r0 + dr, a0, a1, width=dr, facecolor=KOPPEN[g], edgecolor='white', linewidth=0.4)); r0 += dr
    # the sectors, outer ring (0.84 .. 1.0), numbered with the dominant group and share
    for k in range(B2):
        a0 = (span if ring else 360) * k / B2; a1 = (span if ring else 360) * (k + 1) / B2; am = np.radians((a0 + a1) / 2)
        ax.add_patch(Wedge((0, 0), 1.0, a0, a1, width=0.16, facecolor=cols[k] if ring else sector_hue(k, False, sat=0.5), edgecolor='white', linewidth=1.2))
        lab = f'{k}' + (f'\n{dom[k][2]} {dom[k][3]:.2f}' if k in dom else '')
        ax.text(1.19 * np.cos(am), 1.19 * np.sin(am), lab, ha='center', va='center', fontsize=FS - 1, color=INK, linespacing=0.95)
    if ring and arc: ax.add_patch(Wedge((0, 0), 1.0, span, 360, width=0.16, facecolor='white', edgecolor=GRID, linewidth=0.8, hatch='///'))
    x = T12[str(c)]; verdict = f"{NAMES[c]}: excess {x['excess']:.2f}, " + ('ring' if x['ring'] else 'unordered')
    ax.text(0, 0, f"{m.sum():,}\nnodes", ha='center', va='center', fontsize=FS - 1, color=INK)
    ax.set_title(verdict, fontsize=FS - 1, loc='center', y=0.985)
    ax.set_xlim(-1.42, 1.42); ax.set_ylim(-1.42, 1.42); ax.set_aspect('equal'); ax.axis('off')
# the two spare cells: the Koeppen legend and the key to the rings
ax = axes.ravel()[10]; ax.axis('off')
hs = [plt.Line2D([], [], marker='s', linestyle='none', markersize=7, color=KOPPEN[g], label=f'{g}  {KOPPEN_NAME[g]}') for g in GROUPS]
ax.legend(handles=hs, loc='center', frameon=False, fontsize=FS - 1, title='K\u00f6ppen group', title_fontsize=FS - 1, labelspacing=0.9)
ax = axes.ravel()[11]; ax.axis('off')
ax.text(0.02, 0.5, 'outside: the twelve sectors,\nnumbered, with the dominant\nK\u00f6ppen group and its share\n\nmiddle: the K\u00f6ppen\ncomposition of the sector\n\ninside: the phase density on\nthe top plane (grey where\nthe level is unordered)', ha='left', va='center', fontsize=FS - 1, color=INK, linespacing=1.25, transform=ax.transAxes)
fig.subplots_adjust(wspace=0.02, hspace=0.12, left=0.0, right=1.0, top=0.98, bottom=0.0)
savefig(fig, 'fig_ring_wheels.pdf')
