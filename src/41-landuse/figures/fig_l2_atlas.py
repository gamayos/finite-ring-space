"""fig_l2_atlas.py -- V2 of the atlas (T27): the class ring on the census grid, one world panel per class, every labelled census node
of the class coloured by its L2 digit under the frame of record (register_global.npz, T16; the hues of atlas_common), the other land
nodes in grey as the land mask. A ring class takes the hue wheel (closed for a circle, open for an arc); an unordered class (R2's
fallback index) takes the same twelve hues in index order, which the panel title says. Both hemispheres on one equirectangular chart.
Chart-grade [approx]. Output: figures/fig_l2_atlas.pdf."""
import numpy as np
from atlas_common import *

R = load_register(); fr = load_frames()
fig, axes = plt.subplots(5, 2, figsize=(TW, 7.9))
for ax, c in zip(axes.ravel(), ORDER):
    m = R['y'] == c; arc = fr[c]['arc']; ring = fr[c]['ring']; cols = sector_colours(arc)
    ax.scatter(R['lon'][~m], R['lat'][~m], s=0.3, c='#c8c8c8', marker='s', linewidths=0, rasterized=True)
    ax.scatter(R['lon'][m], R['lat'][m], s=0.45, c=cols[np.clip(R['s2'][m], 0, B2 - 1)], marker='s', linewidths=0, rasterized=True)
    ax.set_xlim(-180, 180); ax.set_ylim(-60, 84); ax.set_aspect('equal'); ax.set_xticks([]); ax.set_yticks([])
    for sp in ax.spines.values(): sp.set_color(GRID)
    kind = ('ring: an arc' if arc else 'ring: a circle') if ring else 'unordered'
    ax.set_title(f'{NAMES[c]} ({m.sum():,} nodes), {kind}', fontsize=FS, loc='left', pad=2)
    # the hue key of the panel
    for k in range(B2): ax.add_patch(plt.Rectangle((-176 + 9 * k, -57), 8.4, 9, facecolor=cols[k], edgecolor='none'))
    ax.text(-176, -44, ('digit' if ring else 'index') + ' 0', fontsize=FS - 1, color=INK, va='bottom'); ax.text(-176 + 9 * B2 - 1, -44, '11', fontsize=FS - 1, color=INK, va='bottom', ha='right')
fig.subplots_adjust(hspace=0.22, wspace=0.03, left=0.01, right=0.99, top=0.97, bottom=0.01)
savefig(fig, 'fig_l2_atlas.pdf')
