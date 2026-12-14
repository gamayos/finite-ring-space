"""fig_colour_system_hex.py -- the colour system of Definition 7.1 (ledger B6) under the hexadecimal register, drawn once (T27, stage F
of T37). Top: the wheel of eight of each hemisphere (the biome digit), the southern a step darker. Middle: the second digit within one
sector's band -- a closed band for a circle, an open band with the gap unhued for an arc, sixteen tints at the sector's hue for a
codebook. Bottom: the third digit as saturation, four of sixteen steps. Chart-grade [approx]. Output: figures/fig_colour_system_hex.pdf."""
import numpy as np
from matplotlib.patches import Wedge
from register_common import *

fig = plt.figure(figsize=(TW, 4.6))
gs = fig.add_gridspec(3, 3, height_ratios=[2.4, 1.0, 0.9], hspace=0.35, wspace=0.15)
for j, h in enumerate((0, 1)):
    ax = fig.add_subplot(gs[0, j]); cols = biome_colours(h)
    for b in range(B1):
        a0 = 360.0 * b / B1; a1 = 360.0 * (b + 1) / B1
        ax.add_patch(Wedge((0, 0), 1.0, a0, a1, width=0.42, facecolor=cols[b], edgecolor='white', linewidth=1.5))
        am = np.radians((a0 + a1) / 2); ax.text(0.79 * np.cos(am), 0.79 * np.sin(am), str(b), ha='center', va='center', fontsize=FS - 1, color=INK)
    ax.text(0, 0, f'{HEMI[h]}\nbiome\ndigit', ha='center', va='center', fontsize=FS, color=INK, linespacing=1.1)
    ax.set_xlim(-1.1, 1.1); ax.set_ylim(-1.1, 1.1); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title(('the northern wheel' if h == 0 else 'the southern wheel, a step darker') + ':\nthe first digit, eight biomes', fontsize=FS, y=0.98)
ax = fig.add_subplot(gs[0, 2]); ax.axis('off')
ax.text(0.0, 0.5, 'the class N53DA:\n  N  the hemisphere (bit 0)\n  5  the biome digit (bits 1-3)\n  3  the second digit, L2\n  D  the third digit, L3\n  A  the fourth digit, L4\n\nthe word: four more digits\nbeyond the class', ha='left', va='center', fontsize=FS - 1, color=INK, family='monospace', linespacing=1.3, transform=ax.transAxes)
for j, (kind, title) in enumerate((('circle', 'L2 a circle: the closed band\nof the sector'), ('arc', 'L2 an arc: the open band,\nthe gap unhued'), ('codebook', 'L2 a codebook:\nsixteen tints in index order'))):
    ax = fig.add_subplot(gs[1, j])
    for k in range(B):
        ax.add_patch(plt.Rectangle((k, 0), 0.92, 0.84, facecolor=l2_colour(0, 2, k, kind), edgecolor='none'))
        if k % 5 == 0: ax.text(k + 0.46, -0.25, f'{k:X}', ha='center', va='top', fontsize=FS - 1, color=INK)
    if kind == 'arc': ax.add_patch(plt.Rectangle((B, 0), 2.2, 0.84, facecolor='white', edgecolor=GRID, linewidth=0.8, hatch='///'))
    ax.set_title(title, fontsize=FS, y=0.92); ax.set_xlim(-0.3, B + 2.6); ax.set_ylim(-0.7, 1.0); ax.axis('off')
ax = fig.add_subplot(gs[2, :])
for j, l3 in enumerate((15, 10, 5, 0)):
    for k in range(B): ax.add_patch(plt.Rectangle((k + 18 * (j % 2), 1 - j // 2), 0.92, 0.84, facecolor=l2_colour(0, 2, k, 'circle', l3=l3), edgecolor='none'))
    ax.text(B + 0.3 + 18 * (j % 2), 1 - j // 2 + 0.42, f'L3 = {l3:X}', ha='left', va='center', fontsize=FS - 1, color=INK)
ax.set_title('the third digit, L3: the saturation of the band (four of sixteen steps, biome sector 2 of the north)', fontsize=FS, loc='left', y=0.95)
ax.set_xlim(-0.3, 2 * B + 6); ax.set_ylim(-0.2, 2.1); ax.axis('off')
savefig(fig, 'fig_colour_system_hex.pdf')
