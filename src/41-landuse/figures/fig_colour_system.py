"""fig_colour_system.py -- V1 of the atlas (T27): the colour system of Definition 7.1 (ledger B6) drawn once. Top: the closed wheel of a
circle (twelve sectors, twelve hues), the open range of an arc (the gap unhued), and the second digit as saturation (three of twelve
steps shown). Bottom: the ten class base symbols. Drawn at the text width, type at \\small. Chart-grade [approx].
Output: figures/fig_colour_system.pdf."""
import numpy as np
from matplotlib.patches import Wedge
from atlas_common import *

fig = plt.figure(figsize=(TW, 4.1))
gs = fig.add_gridspec(2, 3, height_ratios=[3.0, 1.0], width_ratios=[1, 1, 1.45], hspace=0.05, wspace=0.12)
for j, (arc, title) in enumerate(((False, 'a circle:\nthe closed wheel'), (True, 'an arc: an open range,\nthe gap unhued'))):
    ax = fig.add_subplot(gs[0, j]); cols = sector_colours(arc); span = 300 if arc else 360
    for k in range(B2):
        a0 = span * k / B2; a1 = span * (k + 1) / B2
        ax.add_patch(Wedge((0, 0), 1.0, a0, a1, width=0.42, facecolor=cols[k], edgecolor='white', linewidth=1.5))
        am = np.radians((a0 + a1) / 2); ax.text(0.79 * np.cos(am), 0.79 * np.sin(am), str(k), ha='center', va='center', fontsize=FS - 1, color=INK)
    if arc: ax.add_patch(Wedge((0, 0), 1.0, 300, 360, width=0.42, facecolor='white', edgecolor=GRID, linewidth=1.0, hatch='///'))
    ax.text(0, 0, 'ring\ndigit', ha='center', va='center', fontsize=FS, color=INK)
    ax.set_xlim(-1.1, 1.1); ax.set_ylim(-1.1, 1.1); ax.set_aspect('equal'); ax.axis('off'); ax.set_title(title, fontsize=FS, y=0.98)
ax = fig.add_subplot(gs[0, 2])
for j, (sat, lab) in enumerate(((1.0, 'full'), (0.6, 'mid'), (0.25, 'low'))):
    for k in range(B2): ax.add_patch(plt.Rectangle((k, 2 - j), 0.92, 0.84, facecolor=sector_hue(k, False, sat=sat), edgecolor='none'))
    ax.text(B2 + 0.3, 2 - j + 0.42, lab, ha='left', va='center', fontsize=FS - 1, color=INK)
ax.set_title('the next digit: saturation\n(three of twelve steps)', fontsize=FS, y=0.98)
ax.set_xlim(-0.3, B2 + 2.4); ax.set_ylim(-0.3, 3.1); ax.axis('off')
ax = fig.add_subplot(gs[1, :])
for i, c in enumerate(ORDER):
    ax.plot(i, 0.55, marker=SYMBOL[c], color=INK, markersize=7, linestyle='none'); ax.text(i, 0.0, NAMES[c], ha='center', va='center', fontsize=FS - 1, color=INK)
ax.set_title('the class, as its base symbol', fontsize=FS, loc='left', y=0.86)
ax.set_xlim(-0.6, 9.6); ax.set_ylim(-0.4, 1.0); ax.axis('off')
savefig(fig, 'fig_colour_system.pdf')
