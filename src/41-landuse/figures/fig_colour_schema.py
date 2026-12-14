"""fig_colour_schema.py -- the default visualisation schema WA2b of the register (Definition 7.1, ledger B6; T37 stage H, 13 December
2026). Left: the hue-saturation disc of one sector (N2, the northern temperate broadleaf sector): its 256 (L1, L2) cells at the
positions of the table colour_wheels.json, the anchored regions (tree, water, built, bare at S 0.62-1.0; snow at S 0.50-0.58) and
the free ranges outlined and named; the area of a cell is its node count. Middle: the value rule of D55-a on the two biome rings,
the value falling with the ring distance from the equator-most sector (N1, S3), the sector's median |latitude| printed. Right: the
colour bytes hsv(#abcdef) and the anchors. Chart-grade [approx]. Output: figures/fig_colour_schema.pdf."""
import numpy as np
from matplotlib.patches import Wedge
from register_common import *
from colour_schemes import hsv_to_rgb as hsv, value_byte

R = load_record(); rgb, by, tables = map_colours(R['word']); hemi, dg, lat = R['hemi'], R['digits'], R['lat']
fig = plt.figure(figsize=(TW, 3.3)); gs = fig.add_gridspec(1, 3, width_ratios=[1.15, 1.45, 0.95], wspace=0.05, left=0.03, right=0.99, top=0.88, bottom=0.03)
# left: the disc of N2
ax = fig.add_subplot(gs[0, 0], projection='polar'); t = tables['WA2b']['N2']['cells']
hh = np.array([c[2] / 256.0 for c in t]) * 2 * np.pi; ss = np.array([c[3] / 255.0 for c in t]); nn = np.array([c[6] for c in t], float)
cc = hsv(hh / (2 * np.pi), ss, np.full(len(t), 0.92))
ax.scatter(hh, ss, s=3 + 60 * nn / nn.max(), c=cc, edgecolors='none')
regions = tables['anchors']['WA2b']['regions']; free = tables['anchors']['WA2b']['free']
for name, (h0, h1, s0, s1) in list(regions.items()) + [('free', f) for f in free]:
    th = np.radians(np.linspace(h0, h1, 40)); ax.plot(np.r_[th, th[::-1], th[0]], np.r_[np.full(40, s0), np.full(40, s1), s0], color=INK, linewidth=0.5)
    ax.text(np.radians((h0 + h1) / 2), s1 + 0.1, name, fontsize=FS - 2, ha='center', va='center', color=INK)
ax.set_ylim(0, 1.2); ax.set_yticks([0.5, 1.0]); ax.set_yticklabels(['S 0.5', '1.0'], fontsize=FS - 2); ax.set_xticks(np.radians(np.arange(0, 360, 60))); ax.tick_params(labelsize=FS - 2, pad=-2); ax.grid(color=GRID, linewidth=0.4)
ax.set_title('the disc of sector N2: its 256 cells', fontsize=FS - 1, y=1.08)
# middle: the value rule on the two rings
ax = fig.add_subplot(gs[0, 1]); ax.set_aspect('equal'); ax.axis('off')
for h, x0 in ((0, -1.3), (1, 1.3)):
    beq = tables['value'][HEMI[h]]['b_eq']; med = tables['value'][HEMI[h]]['median_abs_lat']
    for b in range(B1):
        v = value_byte(np.array([h]), np.array([b]), tables)[0] / 255.0; a0 = 360.0 * b / B1; a1 = 360.0 * (b + 1) / B1
        ax.add_patch(Wedge((x0, 0), 1.0, a0, a1, width=0.42, facecolor=(v, v, v), edgecolor='white', linewidth=0.8))
        am = np.radians((a0 + a1) / 2); ax.text(x0 + 1.22 * np.cos(am), 1.22 * np.sin(am), f'{b}\n{med[b]:.0f}°', ha='center', va='center', fontsize=FS - 2.5, color=INK, linespacing=0.9)
        ax.text(x0 + 0.79 * np.cos(am), 0.79 * np.sin(am), f'{v:.2f}', ha='center', va='center', fontsize=FS - 3, color='white' if v < 0.75 else INK)
    ax.text(x0, 0, f'{HEMI[h]}\nequator-most\nsector {beq}', ha='center', va='center', fontsize=FS - 2, color=INK, linespacing=1.0)
ax.set_xlim(-2.65, 2.65); ax.set_ylim(-1.55, 1.55); ax.set_title('the value byte: V by the ring distance\nfrom the equator-most sector', fontsize=FS - 1, y=1.0)
# right: the bytes and the anchors
ax = fig.add_subplot(gs[0, 2]); ax.axis('off'); ax.set_xlim(0, 1); ax.set_ylim(0, 1)
lines = ['hsv(#abcdef): three bytes', 'hue  = 16 hue_byte + L3 of 4096', 'sat  = the cell\'s byte (128-255)', 'val  = 255 - 24 d - 8 (1-H) - 4 (1-side)', '', 'cell = (L1, L2) rank in its sector;', 'the table keyed to the WorldCover', 'majority of the cell']
for i, s in enumerate(lines): ax.text(0.0, 0.98 - 0.072 * i, s, fontsize=FS - 2.5, color=INK, va='top', family='monospace' if i < 4 else None)
key = [('tree', 122.5, 0.8), ('water', 215, 0.8), ('built', 0, 0.8), ('bare', 50, 0.8), ('snow', 220, 0.54), ('free', 77.5, 0.8), ('free', 290, 0.8)]
for i, (nm, hd, s) in enumerate(key):
    ax.add_patch(plt.Rectangle((0.0, 0.34 - 0.05 * i), 0.1, 0.042, facecolor=hsv(np.array([hd / 360]), np.array([s]), np.array([0.92]))[0], edgecolor='none')); ax.text(0.13, 0.361 - 0.05 * i, nm + ('' if nm != 'free' else ' range'), fontsize=FS - 2, color=INK, va='center')
ax.set_title('the bytes and the anchors', fontsize=FS - 1, y=1.0)
savefig(fig, 'fig_colour_schema.pdf')
