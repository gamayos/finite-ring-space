"""local_ring2.py -- is the local ring one global plane?  Principal angles between the tiles' local top-2
subspaces (after local centring), and the readout when one shared local plane is used for all tiles.
Chart-grade [approx]."""
import numpy as np, math, itertools
from sklearn.decomposition import PCA
from sklearn.neighbors import KNeighborsClassifier
from sklearn.model_selection import train_test_split
from scipy.linalg import subspace_angles
from design import merge_labels, load_census_02, NAMES   # D37-a (11 December 2026): ten classes, the census from its banked halves
d = np.load('sample_tiles.npz'); X = d['X'] / np.linalg.norm(d['X'], axis=1, keepdims=True); y = merge_labels(d['y']); tile = d['tile']; tiles = d['tiles']
planes = {}
for t in range(len(tiles)):
    m = tile == t; Xt = X[m] - X[m].mean(0); planes[t] = PCA(2, random_state=13).fit(Xt).components_.T
angs = [math.degrees(subspace_angles(planes[a], planes[b]).max()) for a, b in itertools.combinations(range(len(tiles)), 2)]
angs_min = [math.degrees(subspace_angles(planes[a], planes[b]).min()) for a, b in itertools.combinations(range(len(tiles)), 2)]
rs = np.random.RandomState(13)
rand = [math.degrees(subspace_angles(np.linalg.qr(rs.standard_normal((64, 2)))[0], np.linalg.qr(rs.standard_normal((64, 2)))[0]).max()) for _ in range(91)]
print(f'local top-2 planes across the 14 tiles: largest principal angle median {np.median(angs):.1f} deg (random 2-planes in 64-D: {np.median(rand):.1f}); smallest principal angle median {np.median(angs_min):.1f} deg')
# a shared local plane: pooled within-tile-centred data, one PCA; then per-tile phase readout on that shared plane
Xc = np.vstack([X[tile == t] - X[tile == t].mean(0) for t in range(len(tiles))]); yc = np.concatenate([y[tile == t] for t in range(len(tiles))]); tc = np.concatenate([tile[tile == t] for t in range(len(tiles))])
shared = PCA(8, random_state=13).fit(Xc); print('shared within-tile PCA variance shares (planes 0..3):', ', '.join(f'{shared.explained_variance_ratio_[2*j]+shared.explained_variance_ratio_[2*j+1]:.3f}' for j in range(4)))
def hist_acc(s_tr, ytr, s_te, yte, bins=32):
    b_tr = np.floor((s_tr % (2*np.pi)) / (2*np.pi) * bins).astype(int); b_te = np.floor((s_te % (2*np.pi)) / (2*np.pi) * bins).astype(int)
    maj = {b: np.bincount(ytr[b_tr == b]).argmax() for b in range(bins) if (b_tr == b).any()}; default = np.bincount(ytr).argmax()
    return float(np.mean([maj.get(b, default) == t for b, t in zip(b_te, yte)]))
acc_shared_local, acc_shared_global = [], []
Zs = shared.transform(Xc); th = np.arctan2(Zs[:, 1], Zs[:, 0])
for t in range(len(tiles)):
    m = np.nonzero(tc == t)[0]
    if len(np.unique(yc[m])) < 2: continue
    itr, ite = train_test_split(m, test_size=0.3, random_state=13)
    acc_shared_local.append(hist_acc(th[itr], yc[itr], th[ite], yc[ite]))          # shared plane, per-tile readout table
# one global readout table on the shared plane (no per-tile table): phase -> class, fit on all tiles' train halves
itr_all, ite_all = train_test_split(np.arange(len(Xc)), test_size=0.3, random_state=13, stratify=tc)
acc_global_table = hist_acc(th[itr_all], yc[itr_all], th[ite_all], yc[ite_all])
knn_global = float((KNeighborsClassifier(n_neighbors=10).fit(Xc[itr_all], yc[itr_all]).predict(Xc[ite_all]) == yc[ite_all]).mean())
print(f'shared local plane: mean per-tile phase readout {np.mean(acc_shared_local):.3f} (per-tile planes gave 0.759); one global phase->class table {acc_global_table:.3f}; 64-D kNN on centred data {knn_global:.3f}')
