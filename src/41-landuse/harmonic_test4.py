"""harmonic_test4.py -- the second ring: within one tile (the regional fundamental removed by construction),
does the local content carry its own harmonic ladder?  Iterated: PCA within the tile, locking test on the
top eigenplanes with a permutation null, then the ladder against the local fundamental. Chart-grade [approx]."""
import numpy as np, math, itertools
from sklearn.decomposition import PCA
from design import merge_labels, load_census_02, NAMES   # D37-a (11 December 2026): ten classes, the census from its banked halves
d = np.load('sample_tiles.npz'); X = d['X'] / np.linalg.norm(d['X'], axis=1, keepdims=True); y = merge_labels(d['y']); tile = d['tile']; tiles = d['tiles']
names = NAMES
rs = np.random.RandomState(13)
def ph(Z, j): return np.arctan2(Z[:, 2*j+1], Z[:, 2*j])
def ladder(Xt, label, yt=None):
    Xt = Xt - Xt.mean(0)                      # local frame: the tile's own centre removed (the regional phase is a constant here)
    pca = PCA(16, random_state=13).fit(Xt); Z = pca.transform(Xt); ev = pca.explained_variance_ratio_
    perm = rs.permutation(len(Xt))
    # find the best-locked plane pair among the top 6 planes (excess over permutation null)
    rows = []
    for j, k in itertools.combinations(range(6), 2):
        for a in range(1, 4):
            for b in range(-3, 4):
                if b == 0: continue
                R = abs(np.mean(np.exp(1j*(a*ph(Z, j) - b*ph(Z, k))))); Rp = abs(np.mean(np.exp(1j*(a*ph(Z, j) - b*ph(Z, perm, ) if False else a*ph(Z, j) - b*ph(Z[perm], k)))))
                rows.append((R-Rp, R, Rp, j, k, a, b))
    rows.sort(reverse=True); ex, R, Rp, j, k, a, b = rows[0]
    th0 = ph(Z, 0)
    lad = []
    for kk in range(1, 6):
        best = max(((abs(np.mean(np.exp(1j*(ph(Z, kk) - m*th0)))), m) for m in range(-6, 7) if m != 0))
        null = abs(np.mean(np.exp(1j*(ph(Z, kk) - best[1]*th0[perm]))))
        lad.append(f'{kk}:m={best[1]:+d} R={best[0]:.2f}({null:.2f})')
    # what the local fundamental tracks: per-class circular mean within the tile
    cls = ''
    if yt is not None:
        parts = []
        for cval in np.unique(yt):
            m = yt == cval
            if m.sum() >= 40:
                z = np.mean(np.exp(1j*th0[m])); parts.append(f'{names[cval]} {math.degrees(np.angle(z)):+.0f}°/{abs(z):.2f}')
        cls = '; classes: ' + ', '.join(parts)
    print(f'{label}: n={len(Xt)}, local eigenplane variance {ev[0]+ev[1]:.2f},{ev[2]+ev[3]:.2f},{ev[4]+ev[5]:.2f}; top locking ({j},{k};{a},{b}) R={R:.2f} null={Rp:.2f} excess={ex:.2f}; '
          f'ladder vs local theta_0: ' + ' '.join(lad) + cls)
for t in range(len(tiles)):
    m = tile == t; ladder(X[m], str(tiles[t]), y[m])
