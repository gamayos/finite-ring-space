"""fig_biome_latitude.py -- the sector of the biome ring against latitude on every continent (T27, stage F of T37), one panel per
hemisphere. Per continent (the coordinate rule D-1 of the protocol) and sector with at least 40 nodes, the median |latitude| of the
census nodes in the sector under the register of record; the development tiles (sample_tiles.npz, the fourteen one-degree tiles)
encoded with the frames of record and marked at their nodes' modal sector and median |latitude|. Continents in a fixed categorical
order (Okabe-Ito). Chart-grade [approx]. Output: figures/fig_biome_latitude.pdf."""
import numpy as np
from register_common import *

CONTS = ['Africa', 'Asia', 'Europe', 'North America', 'Oceania', 'South America']
CCOL = dict(zip(CONTS, ['#D55E00', '#0072B2', '#009E73', '#E69F00', '#CC79A7', '#56B4E9']))
R = load_record(); model = R['model']; cont = continent(R['lon'], R['lat'])
T = np.load(os.path.join(VAL, 'sample_tiles.npz')); tiles = [str(t) for t in T['tiles']]
ht, dt, wt = encode(model, unit(T['X'].astype(np.float32)))
fig, axes = plt.subplots(1, 2, figsize=(TW, 3.3), sharey=True)
for ax, h in zip(axes, (0, 1)):
    m = R['hemi'] == h; cols = wheel_colours(h, B1)
    for co in CONTS:
        mc = m & (cont == co); xs, ys = [], []
        for k in range(B1):
            mk = mc & (R['digits'][:, 0] == k)
            if mk.sum() >= 40: xs.append(k); ys.append(np.median(np.abs(R['lat'][mk])))
        if xs: ax.plot(xs, ys, '-', color=CCOL[co], linewidth=1.8, alpha=0.9, label=co); ax.plot(xs, ys, 'o', color=CCOL[co], markersize=4.5)
    placed = []
    for t, name in enumerate(tiles):
        mt = (T['tile'] == t) & (ht == h)
        if mt.sum() < 40: continue
        ks = np.bincount(dt[mt, 0], minlength=B1).argmax(); yv = np.median(np.abs(T['lat'][mt]))
        ax.plot(ks, yv, marker='^', color=INK, markersize=5, alpha=0.7, linestyle='none')
        n_here = sum(1 for p in placed if p[0] == ks); placed.append((ks, yv))
        ax.annotate(name.replace('_', ' '), (ks, yv), xytext=(5, 3 + 9 * n_here) if ks < B1 - 1 else (-5, 3 + 9 * n_here), ha='left' if ks < B1 - 1 else 'right', textcoords='offset points', fontsize=FS - 1, color=INK)
    for k in range(B1): ax.add_patch(plt.Rectangle((k - 0.5, -5), 1, 3.5, facecolor=cols[k], edgecolor='none', clip_on=False))
    ax.set_xticks(range(B1)); ax.set_xlim(-0.6, B1 - 0.4); ax.set_ylim(0, 80); ax.grid(color=GRID, linewidth=0.5)
    ax.set_title(f"{'north' if h == 0 else 'south'}: the biome ring, a circle", fontsize=FS, loc='left')
    for sp in ('top', 'right'): ax.spines[sp].set_visible(False)
    ax.set_xlabel('biome digit')
axes[0].set_ylabel('median |latitude| (degrees)')
hs = [plt.Line2D([], [], color=CCOL[co], linewidth=1.8, marker='o', markersize=4.5, label=co) for co in CONTS]
hs.append(plt.Line2D([], [], marker='^', color=INK, alpha=0.7, markersize=5, linestyle='none', label='development tile at its modal sector and median |latitude|'))
fig.legend(handles=hs, loc='lower center', ncol=4, frameon=False, fontsize=FS - 1, bbox_to_anchor=(0.5, -0.08), columnspacing=1.2)
fig.subplots_adjust(wspace=0.08, left=0.08, right=0.99, top=0.92, bottom=0.26)
savefig(fig, 'fig_biome_latitude.pdf')
