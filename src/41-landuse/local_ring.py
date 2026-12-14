"""local_ring.py -- the local ring: within one region (tile), the phase of the top local eigenplane as the
land-cover coordinate.  Per tile: 70/30 split, local centring + PCA on the training split, readout = majority
label per 32-bin sector of the local phase, against the 64-D kNN within the tile; also the local phase + the
local amplitude (2-D polar) and the pooled global phase for comparison.  Chart-grade [approx]."""
import numpy as np, math
from sklearn.decomposition import PCA
from sklearn.neighbors import KNeighborsClassifier
from sklearn.model_selection import train_test_split
from design import merge_labels, load_census_02, NAMES   # D37-a (11 December 2026): ten classes, the census from its banked halves
d = np.load('sample_tiles.npz'); X = d['X'] / np.linalg.norm(d['X'], axis=1, keepdims=True); y = merge_labels(d['y']); tile = d['tile']; tiles = d['tiles']
def hist_acc(s_tr, ytr, s_te, yte, bins=32):
    b_tr = np.floor((s_tr % (2*np.pi)) / (2*np.pi) * bins).astype(int); b_te = np.floor((s_te % (2*np.pi)) / (2*np.pi) * bins).astype(int)
    maj = {}
    for b in range(bins):
        m = b_tr == b
        if m.any(): maj[b] = np.bincount(ytr[m]).argmax()
    default = np.bincount(ytr).argmax()
    return float(np.mean([maj.get(b, default) == t for b, t in zip(b_te, yte)]))
rows = []
for t in range(len(tiles)):
    m = np.nonzero(tile == t)[0]
    if len(np.unique(y[m])) < 2: continue
    itr, ite = train_test_split(m, test_size=0.3, random_state=13, stratify=None)
    mu = X[itr].mean(0); pca = PCA(4, random_state=13).fit(X[itr] - mu)
    Ztr, Zte = pca.transform(X[itr] - mu), pca.transform(X[ite] - mu)
    th_tr, th_te = np.arctan2(Ztr[:, 1], Ztr[:, 0]), np.arctan2(Zte[:, 1], Zte[:, 0])
    a1 = hist_acc(th_tr, y[itr], th_te, y[ite])
    knn = float((KNeighborsClassifier(n_neighbors=10).fit(X[itr], y[itr]).predict(X[ite]) == y[ite]).mean())
    # polar 2-D readout (phase + log-amplitude) with kNN
    P_tr = np.c_[np.cos(th_tr), np.sin(th_tr), np.log(np.hypot(Ztr[:, 0], Ztr[:, 1]) + 1e-6)]
    P_te = np.c_[np.cos(th_te), np.sin(th_te), np.log(np.hypot(Zte[:, 0], Zte[:, 1]) + 1e-6)]
    a2 = float((KNeighborsClassifier(n_neighbors=15).fit(P_tr, y[itr]).predict(P_te) == y[ite]).mean())
    maj = float(np.mean(y[ite] == np.bincount(y[itr]).argmax()))
    ncls = len(np.unique(y[m])); var = pca.explained_variance_ratio_[:2].sum()
    rows.append((str(tiles[t]), ncls, maj, a1, a2, knn, var))
    print(f'{str(tiles[t]):11s} classes {ncls:2d} majority {maj:.2f} | local-phase readout {a1:.3f} | phase+amplitude {a2:.3f} | 64-D kNN {knn:.3f} | local top-plane variance {var:.2f}')
r = np.array([[x[2], x[3], x[4], x[5]] for x in rows])
print(f'mean over tiles: majority {r[:,0].mean():.3f}, local phase {r[:,1].mean():.3f}, phase+amplitude {r[:,2].mean():.3f}, 64-D kNN {r[:,3].mean():.3f}; '
      f'local phase retains {(r[:,1]-r[:,0]).sum()/(r[:,3]-r[:,0]).sum():.2f} of the kNN gain over majority')
