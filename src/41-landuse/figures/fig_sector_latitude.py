"""fig_sector_latitude.py -- V4 of the atlas (T27): the sector of the class ring against latitude on every continent, for the four
classes the frame of record declares rings (tree, shrub, grass, water; T12). Per continent (the coordinate rule D-1 of the protocol)
and sector with at least 40 nodes, the median |latitude| of the census nodes in the sector under the register of record; the
development tiles (sample_tiles.npz, the fourteen one-degree tiles) marked at their nodes' median sector and median |latitude| under
the same frame, with the class symbol at 70 % opacity and in the legend. Continents in a fixed categorical order (Okabe-Ito). Chart-grade [approx]. Output: figures/fig_sector_latitude.pdf."""
import numpy as np
from atlas_common import *
import sys; sys.path.insert(0, VAL)

def continent(lon, lat):
    lon = np.asarray(lon); lat = np.asarray(lat); c = np.full(len(lon), 'Asia', dtype=object)
    na = (lon < -30) & ((lat > 15) | ((lat > 7) & (lon < -77))) | ((lon > -75) & (lon < -10) & (lat > 58))
    sa = (lon < -30) & ~na & (lat > -60)
    eu = ((lon >= -25) & (lon < 40) & (lat > 35.5)) | ((lon >= 40) & (lon < 60) & (lat > 42))
    eu &= ~((lon > 26) & (lat < 42) & (lon < 45)); eu &= ~((lon >= 7) & (lon < 12) & (lat < 37.5))
    af = ((lon >= -18) & (lon < 35) & (lat <= 35.5) & (lat > -36)) | ((lon >= 7) & (lon < 12) & (lat < 37.5) & (lat > 30)) | ((lon >= 35) & (lon < 52) & (lat < 15) & (lat > -36))
    oc = ((lon > 110) & (lat < -10)) | ((lon > 130) & (lat < 0)) | ((lon < -168) & (lat < 0))
    c[af] = 'Africa'; c[eu] = 'Europe'; c[oc] = 'Oceania'; c[na] = 'North America'; c[sa] = 'South America'; c[lat < -60] = 'Antarctica'; return c

CONTS = ['Africa', 'Asia', 'Europe', 'North America', 'Oceania', 'South America']
CCOL = dict(zip(CONTS, ['#D55E00', '#0072B2', '#009E73', '#E69F00', '#CC79A7', '#56B4E9']))
R = load_register(); fr = load_frames(); cont = continent(R['lon'], R['lat'])
T = np.load(os.path.join(VAL, 'sample_tiles.npz')); tiles = [str(t) for t in T['tiles']]
RING = [c for c in ORDER if fr[c]['ring']]
fig, axes = plt.subplots(2, 2, figsize=(TW, 5.6), sharey=True, sharex=True)
for ax, c in zip(axes.ravel(), RING):
    m = R['y'] == c; arc = fr[c]['arc']; cols = sector_colours(arc)
    for co in CONTS:
        mc = m & (cont == co); xs, ys = [], []
        for k in range(B2):
            mk = mc & (R['s2'] == k)
            if mk.sum() >= 40: xs.append(k); ys.append(np.median(np.abs(R['lat'][mk])))
        if xs: ax.plot(xs, ys, '-', color=CCOL[co], linewidth=1.8, alpha=0.9, label=co); ax.plot(xs, ys, 'o', color=CCOL[co], markersize=4.5)
    # the development tiles
    for t, name in enumerate(tiles):
        mt = (T['tile'] == t) & (T['y'] == c)
        if mt.sum() < 40: continue
        th = phase(fr[c], T['X'][mt] / np.linalg.norm(T['X'][mt], axis=1, keepdims=True)); s = np.floor(th / (2 * np.pi) * B2).astype(int)
        ks = np.bincount(s, minlength=B2).argmax(); ax.plot(ks, np.median(np.abs(T['lat'][mt])), marker=SYMBOL[c], color=INK, markersize=4.8, alpha=0.7, linestyle='none')
        ax.annotate(name.replace('_', ' '), (ks, np.median(np.abs(T['lat'][mt]))), xytext=(5, 3) if t % 2 == 0 else (-5, -10), ha='left' if t % 2 == 0 else 'right', textcoords='offset points', fontsize=FS - 1, color=INK)
    for k in range(B2): ax.add_patch(plt.Rectangle((k - 0.5, -5), 1, 3.5, facecolor=cols[k], edgecolor='none', clip_on=False))
    ax.set_xticks(range(B2)); ax.set_xlim(-0.6, B2 - 0.4); ax.set_ylim(0, 80); ax.grid(color=GRID, linewidth=0.5)
    ax.set_title(f"{NAMES[c]} ({'arc' if arc else 'circle'})", fontsize=FS, loc='left')
    for sp in ('top', 'right'): ax.spines[sp].set_visible(False)
for ax in axes[:, 0]: ax.set_ylabel('median |latitude| (degrees)')
for ax in axes[1, :]: ax.set_xlabel('sector of the class ring')
hs = [plt.Line2D([], [], color=CCOL[co], linewidth=1.8, marker='o', markersize=4.5, label=co) for co in CONTS]
hs.append(plt.Line2D([], [], marker='^', color=INK, alpha=0.7, markersize=4.8, linestyle='none', label='development tile at its median sector and |latitude| (the class symbol)'))
fig.legend(handles=hs, loc='lower center', ncol=4, frameon=False, fontsize=FS - 1, bbox_to_anchor=(0.5, -0.05), columnspacing=1.2)
fig.subplots_adjust(wspace=0.06, hspace=0.3, left=0.08, right=0.99, top=0.96, bottom=0.17)
savefig(fig, 'fig_sector_latitude.pdf')
