"""fig_count_dimension.py -- V7 of the atlas (T27): the local count dimension of the field against angular resolution, and the tail's
per-component spread in floor units (Section 4 of the manuscript; the feasibility report of 13 September, §3.1-3.2; census_count.py
and tail_structure.py). Left: for a sample of the global census (100,000 labelled nodes drawn with seed 13 from nodes_global.npz; the
pair counts scale with the square of the sampling fraction, the slopes do not) and for the fourteen development tiles
(sample_tiles.npz), the number of node pairs within the angle theta (cosine of the unit embeddings) at the thresholds of
census_count.py and above, and the local count dimension d = ln(N2/N1) / ln(theta2/theta1) between consecutive thresholds, drawn at
the geometric midpoint; the collision radius 0.021 rad = 1.20 degrees marked. Right: the standard deviation of each principal component
of the tile sample (components 1-64, PCA on the unit embeddings) in units of the per-axis floor 0.021/sqrt(64) = 0.0026 rad, the
tail (33-64) shaded. Chart-grade [approx]. Output: figures/fig_count_dimension.pdf and figures/count_dimension.json."""
import json, numpy as np, matplotlib.ticker, time
from sklearn.decomposition import PCA
from atlas_common import *

THS = np.array([0.021, 0.0265, 0.04, 0.05, 0.06, 0.08, 0.10, 0.12, 0.18, 0.27, 0.40, 0.55, 0.785])
FLOOR = 0.021 / 8.0

def pair_counts(X, ths, block=4000):
    X = X / np.linalg.norm(X, axis=1, keepdims=True); n = len(X); cth = np.cos(ths); counts = np.zeros(len(ths), np.int64)
    for a in range(0, n, block):
        A = X[a:a + block]
        for b in range(a, n, block):
            S = A @ X[b:b + block].T
            if a == b: S = np.triu(S, 1); S[np.tril_indices_from(S)] = -2
            for i, c in enumerate(cth): counts[i] += int((S >= c).sum())
    return counts

def dims(ths, counts):
    out = []
    for i in range(len(ths) - 1):
        if counts[i] > 0 and counts[i + 1] > 0: out.append((float(np.sqrt(ths[i] * ths[i + 1])), float(np.log(counts[i + 1] / counts[i]) / np.log(ths[i + 1] / ths[i]))))
    return out

t0 = time.time(); rs = np.random.RandomState(13)
N = np.load(os.path.join(VAL, 'nodes_global.npz')); idx = rs.choice(len(N['y']), 100000, replace=False); Xg = N['X'][idx].astype(np.float32)
T = np.load(os.path.join(VAL, 'sample_tiles.npz')); Xt = T['X'].astype(np.float32)
cg = pair_counts(Xg, THS); print('census sample pairs', cg.tolist(), f'[{time.time()-t0:.0f} s]', flush=True)
ct = pair_counts(Xt, THS); print('tile pairs', ct.tolist(), f'[{time.time()-t0:.0f} s]', flush=True)
dg = dims(THS, cg); dt = dims(THS, ct)
p = PCA(64, random_state=13).fit(Xt / np.linalg.norm(Xt, axis=1, keepdims=True)); sd = np.sqrt(p.explained_variance_) / FLOOR
json.dump(dict(thresholds_rad=THS.tolist(), census_sample_n=100000, census_pairs=cg.tolist(), tile_n=int(len(Xt)), tile_pairs=ct.tolist(), census_dims=dg, tile_dims=dt, tail_sd_floor_units=sd.tolist()),
          open(os.path.join(OUT, 'count_dimension.json'), 'w'), indent=1)
fig, axes = plt.subplots(1, 2, figsize=(TW, 3.1), gridspec_kw=dict(width_ratios=[1.15, 1]))
ax = axes[0]
for d, lab, col, mk, dy in ((dg, 'census sample\n(100,000 nodes)', '#0072B2', 'o', 0.9), (dt, 'tiles\n(27,910 nodes)', '#D55E00', 's', -0.9)):
    if d:
        x, y = zip(*d); ax.plot(np.degrees(x), y, '-', color=col, linewidth=1.8); ax.plot(np.degrees(x), y, mk, color=col, markersize=5)
        ax.text(*((7.5, 7.4) if dy > 0 else (3.3, 1.2)), lab, ha='left', va='bottom', fontsize=FS - 1, color=col)
ax.axvline(np.degrees(0.021), color=GRID, linewidth=1.2, linestyle='--'); ax.text(np.degrees(0.021) * 1.06, 1.0, 'collision radius', fontsize=FS - 1, color=INK, rotation=90, va='bottom')
ax.set_xscale('log'); ax.set_xlim(1.0, 50); ax.set_ylim(0, 15); ax.set_xticks([1.2, 2, 3, 5, 10, 20, 40]); ax.set_xticklabels(['1.2', '2', '3', '5', '10', '20', '40']); ax.xaxis.set_minor_locator(matplotlib.ticker.NullLocator()); ax.set_xlabel('angular resolution (degrees)'); ax.set_ylabel('local count dimension d'); ax.grid(color=GRID, linewidth=0.5)
for sp in ('top', 'right'): ax.spines[sp].set_visible(False)
ax = axes[1]
ax.bar(np.arange(1, 65), sd, width=0.8, color=['#0072B2' if i < 32 else '#56B4E9' for i in range(64)], linewidth=0)
ax.axhline(1, color=INK, linewidth=0.8); ax.text(64, 1.15, 'one floor unit', ha='right', fontsize=FS - 1, color=INK)
ax.axvspan(32.5, 64.5, color=LAND, alpha=0.35, linewidth=0); ax.text(48, max(sd) * 0.85, 'the tail (33 to 64)', ha='center', fontsize=FS - 1, color=INK)
ax.set_yscale('log'); ax.set_xlabel('principal component'); ax.set_ylabel('standard deviation (floor units)'); ax.grid(color=GRID, linewidth=0.5, axis='y')
for sp in ('top', 'right'): ax.spines[sp].set_visible(False)
fig.subplots_adjust(wspace=0.28, left=0.08, right=0.99, top=0.97, bottom=0.17)
savefig(fig, 'fig_count_dimension.pdf')
print('census dims', [(round(np.degrees(x), 2), round(y, 1)) for x, y in dg]); print('tile dims', [(round(np.degrees(x), 2), round(y, 1)) for x, y in dt]); print('tail sd range (33-64)', round(float(sd[32:].min()), 1), round(float(sd[32:].max()), 1))
