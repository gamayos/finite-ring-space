"""chart_bounds.py -- class geometry of the labelled AlphaEarth sample and the bounds it puts on
any one-dimensional linear reading; the two-register (code + phase) reading. Chart-grade [approx].
"""
import numpy as np, math, sys
from sklearn.model_selection import train_test_split
from sklearn.discriminant_analysis import LinearDiscriminantAnalysis
from sklearn.decomposition import PCA
from sklearn.cluster import KMeans
from sklearn.neighbors import KNeighborsClassifier

SEED = 13
from design import merge_labels, load_census_02, NAMES   # D37-a (11 December 2026): ten classes, the census from its banked halves
d = np.load('sample_tiles.npz', allow_pickle=True)
X = d['X']; y = merge_labels(d['y'])
X = X / np.linalg.norm(X, axis=1, keepdims=True)
n = len(X)
classes, counts = np.unique(y, return_counts=True)
names = NAMES
itr, ite = train_test_split(np.arange(n), test_size=0.3, random_state=SEED, stratify=y)
Xtr, Xte, ytr, yte = X[itr], X[ite], y[itr], y[ite]

# A1 class geometry
C = np.stack([Xtr[ytr == c].mean(0) for c in classes])
Cn = C / np.linalg.norm(C, axis=1, keepdims=True)
G = Cn @ Cn.T
off = G[np.triu_indices(len(classes), 1)]
print('A1 class-centroid cosines: median %.3f, max %.3f (%s-%s), min %.3f' % (
    np.median(off), off.max(), *[names[classes[i]] for i in np.unravel_index(np.argmax(np.triu(G, 1)), G.shape)], off.min()))
lam = np.linalg.eigvalsh(Cn.T @ Cn)[::-1]
print('   participation ratio of the centroid Gram (effective number of orthogonal class directions): %.2f of %d' % ((lam.sum()**2) / (lam**2).sum(), len(classes)))
spread = {names[c]: float(np.mean(Xtr[ytr == c] @ Cn[i])) for i, c in enumerate(classes)}
print('   within-class mean cosine to own centroid: ' + ', '.join(f'{k} {v:.2f}' for k, v in spread.items()))
print('   centroid-norm (coherence) per class: ' + ', '.join(f'{names[c]} {np.linalg.norm(C[i]):.2f}' for i, c in enumerate(classes)))

# A2 the linear one-dimensional bound: for unit a, sum_i (a.c_i)^2 <= lambda_max(C^T C)
lmax = lam[0]
print(f'A2 lambda_max of the unit-centroid Gram = {lmax:.3f}: for ANY unit direction a, sum over the {len(classes)} classes of (a.c_i)^2 <= {lmax:.3f};')
lda = LinearDiscriminantAnalysis(n_components=1).fit(Xtr, ytr)
a = lda.scalings_[:, 0]; a = a / np.linalg.norm(a)
proj = X @ a
mu = np.array([proj[itr][ytr == c].mean() for c in classes]); sd = np.array([proj[itr][ytr == c].std() for c in classes])
order = np.argsort(mu)
print('   LDA-1 direction: class means along a (sorted) and within-class sd:')
print('   ' + ' | '.join(f'{names[classes[i]]} {mu[i]:+.3f}±{sd[i]:.3f}' for i in order))
sep = sum(1 for i in range(len(classes)) for j in range(i+1, len(classes)) if abs(mu[i]-mu[j]) > 2*max(sd[i], sd[j]))
print(f'   class pairs separated by > 2 sd along the best linear 1-D reading: {sep} of {len(classes)*(len(classes)-1)//2}')
print(f'   sum_i (a.c_i)^2 along LDA-1 (unit centroids) = {np.sum((Cn @ a)**2):.3f} (bound {lmax:.3f}); along PCA-1 = {np.sum((Cn @ PCA(1).fit(Xtr).components_[0])**2):.3f}')

# A3 two-register reading: coarse code (K symbols) + phase in the top paired eigenplane
pca = PCA(n_components=4, random_state=SEED).fit(Xtr); Z = pca.transform(X)
ph = np.arctan2(Z[:, 1], Z[:, 0])
for K in [7, 20, 70]:
    km = KMeans(n_clusters=K, n_init=4, random_state=SEED).fit(Xtr)
    code = km.predict(X)
    # readout: majority label per (code, phase-bin) cell
    B = 16
    pb = np.floor((ph % (2*np.pi)) / (2*np.pi) * B).astype(int)
    cell = code * B + pb
    maj = {}
    for c in np.unique(cell[itr]):
        m = cell[itr] == c; maj[c] = np.bincount(ytr[m]).argmax()
    default = classes[counts.argmax()]
    pred = np.array([maj.get(c, default) for c in cell[ite]])
    maj1 = {}
    for c in range(K):
        m = code[itr] == c; maj1[c] = np.bincount(ytr[m]).argmax() if m.any() else default
    pred1 = np.array([maj1[c] for c in code[ite]])
    print(f'A3 K={K:3d}: code alone {np.mean(pred1==yte):.3f}; code + top-plane phase (16 bins) {np.mean(pred==yte):.3f}')

# A5 symbol collisions for an M-symbol 1-D reading (LDA-1 quantised): pairs merged that are 64-D distinct
theta_eff = 0.021
for M in [190, 355, 865]:
    edges = np.quantile(proj, np.linspace(0, 1, M+1)[1:-1]); sym = np.searchsorted(edges, proj)
    rs = np.random.RandomState(SEED); idx = rs.choice(n, 4000, replace=False)
    S = X[idx] @ X[idx].T; same = sym[idx][:, None] == sym[idx][None, :]
    iu = np.triu_indices(len(idx), 1)
    merged = same[iu]; cosv = S[iu]; lab_same = (y[idx][:, None] == y[idx][None, :])[iu]
    print(f'A5 M={M}: fraction of pairs merged into one symbol {merged.mean():.4f}; of merged pairs, 64-D-distinguishable (angle > theta_eff) {np.mean(cosv[merged] < math.cos(theta_eff)):.4f}, '
          f'different WorldCover label {np.mean(~lab_same[merged]):.3f}, median cosine {np.median(cosv[merged]):.3f} (all pairs {np.median(cosv):.3f})')
