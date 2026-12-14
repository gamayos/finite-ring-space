"""chart_readings.py -- one-dimensional readings of the AlphaEarth register against
WorldCover labels.  Chart-grade [approx]; deterministic (fixed seeds are frame data).

Readings tested (each maps a 64-vector to one scalar or one angle):
  released coordinate x_i (64); released pair-plane phase (32); PCA-1; PCA top-plane phase;
  paired-eigenplane phases (the paper's E2a frame, 32); LDA-1 (supervised linear optimum);
  spectral ring (top two Laplacian eigenvectors of the cosine kNN graph -> angle);
  Hilbert index on quantised top-d PCA (d = 2, 3); codebook ring (k-means K, codes ordered
  on a cycle by spectral ordering of the centroid similarity).
Metrics: label accuracy (kNN readout on the reading) against 64-D baselines; binned mutual
information with the label; 10-NN overlap with the 64-D neighbourhood; ring-adjacency cosine.
"""
import numpy as np, sys, json, math, time
from sklearn.neighbors import KNeighborsClassifier, NearestNeighbors
from sklearn.linear_model import LogisticRegression
from sklearn.discriminant_analysis import LinearDiscriminantAnalysis
from sklearn.decomposition import PCA
from sklearn.cluster import KMeans
from sklearn.model_selection import train_test_split
from sklearn.metrics import mutual_info_score
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import eigsh

SEED = 13
d = np.load(sys.argv[1] if len(sys.argv) > 1 else 'sample_tiles.npz', allow_pickle=True)
from design import merge_labels, load_census_02, NAMES   # D37-a (11 December 2026): ten classes, the census from its banked halves
X = d['X']; y = merge_labels(d['y']); tile = d['tile']
X = X / np.linalg.norm(X, axis=1, keepdims=True)
n = len(X)
classes, counts = np.unique(y, return_counts=True)
names = NAMES
print(f'n = {n}, classes: ' + ', '.join(f'{names[c]}:{k}' for c, k in zip(classes, counts)))
Hy = -sum((k/n)*math.log2(k/n) for k in counts)
print(f'label entropy H(y) = {Hy:.3f} bits; majority-class rate = {counts.max()/n:.3f}')

itr, ite = train_test_split(np.arange(n), test_size=0.3, random_state=SEED, stratify=y)
Xtr, Xte, ytr, yte = X[itr], X[ite], y[itr], y[ite]

def acc_knn(Ftr, Fte, k=25):
    # kNN readout with a deterministic jitter to break the ties of a quantised reading
    r_ = np.random.RandomState(SEED)
    Ftr = Ftr + 1e-7 * r_.standard_normal(Ftr.shape); Fte = Fte + 1e-7 * r_.standard_normal(Fte.shape)
    clf = KNeighborsClassifier(n_neighbors=k, algorithm='brute' if Ftr.shape[1] <= 2 else 'auto').fit(Ftr, ytr)
    return float((clf.predict(Fte) == yte).mean())

def acc_hist(s_tr, s_te, bins=64, circular=False):
    # histogram-Bayes readout: majority label per bin of the reading (a register readout)
    if circular:
        btr = np.floor((s_tr % (2*np.pi)) / (2*np.pi) * bins).astype(int); bte = np.floor((s_te % (2*np.pi)) / (2*np.pi) * bins).astype(int)
    else:
        edges = np.quantile(s_tr, np.linspace(0, 1, bins+1)[1:-1]); btr = np.searchsorted(edges, s_tr); bte = np.searchsorted(edges, s_te)
    maj = np.full(bins, classes[counts.argmax()])
    for b in range(bins):
        m = btr == b
        if m.any(): maj[b] = np.bincount(ytr[m], minlength=classes.max()+1).argmax()
    return float((maj[bte] == yte).mean())

def circ(theta):
    return np.c_[np.cos(theta), np.sin(theta)]

def mi_bits(s, y, bins=64, circular=False):
    if circular:
        b = np.floor((s % (2*np.pi)) / (2*np.pi) * bins).astype(int)
    else:
        edges = np.quantile(s, np.linspace(0, 1, bins+1)[1:-1])
        b = np.searchsorted(edges, s)
    return mutual_info_score(y, b) / math.log(2)

# --- 64-D baselines
t0 = time.time()
base_knn = acc_knn(Xtr, Xte, k=10)
lr = LogisticRegression(max_iter=2000, C=10.0).fit(Xtr, ytr)
base_lr = float((lr.predict(Xte) == yte).mean())
cent = np.stack([Xtr[ytr == c].mean(0) for c in classes]); cent /= np.linalg.norm(cent, axis=1, keepdims=True)
base_cent = float((classes[np.argmax(Xte @ cent.T, axis=1)] == yte).mean())
pred64 = KNeighborsClassifier(n_neighbors=10).fit(Xtr, ytr).predict(Xte)
mi64 = mutual_info_score(yte, pred64) / math.log(2)
print(f'\n64-D baselines: kNN(10) {base_knn:.3f}, logistic {base_lr:.3f}, nearest-centroid {base_cent:.3f}; '
      f'I(pred64; y) = {mi64:.3f} bits of H(y) = {Hy:.3f}  ({time.time()-t0:.0f}s)')

# 64-D neighbourhoods for the overlap metric (test subset of 1500 points vs all)
rs = np.random.RandomState(SEED)
probe = rs.choice(n, 1500, replace=False)
nn64 = NearestNeighbors(n_neighbors=11, metric='cosine').fit(X)
_, N64 = nn64.kneighbors(X[probe]); N64 = N64[:, 1:]

def overlap(F, circular=False):
    """fraction of the 10 nearest 64-D neighbours recovered among the 10 nearest in the reading"""
    if circular:
        F = circ(F)
    F = F.reshape(len(F), -1)
    F = F + 1e-7 * np.random.RandomState(SEED).standard_normal(F.shape)
    nn = NearestNeighbors(n_neighbors=11, algorithm='brute').fit(F)
    _, Nr = nn.kneighbors(F[probe]); Nr = Nr[:, 1:]
    return float(np.mean([len(set(a) & set(b)) / 10 for a, b in zip(N64, Nr)]))

results = []
def report(name, s_all, circular=False):
    s_tr, s_te = s_all[itr], s_all[ite]
    a = acc_hist(s_tr, s_te, circular=circular)
    mi = mi_bits(s_te, yte, circular=circular)
    ov = overlap(s_all, circular)
    results.append((name, a, mi, ov))
    return a, mi, ov

# --- R1 released coordinates
best = max(((i, report(f'x_{i}', X[:, i])) for i in range(64)), key=lambda t: t[1][0])
print(f'\nR1 best released coordinate x_{best[0]}: acc {best[1][0]:.3f}, MI {best[1][1]:.3f} bits, 10-NN overlap {best[1][2]:.3f}')
accs = sorted([r[1] for r in results[-64:]])
print(f'   released-coordinate accuracies: median {np.median(accs):.3f}, min {accs[0]:.3f}, max {accs[-1]:.3f}')

# --- R2 released pair-plane phases
ph = [np.arctan2(X[:, 2*j+1], X[:, 2*j]) for j in range(32)]
res = [(j, report(f'phase_rel_{j}', ph[j], circular=True)) for j in range(32)]
bj = max(res, key=lambda t: t[1][0])
print(f'R2 best released pair-plane phase (plane {bj[0]}): acc {bj[1][0]:.3f}, MI {bj[1][1]:.3f} bits, overlap {bj[1][2]:.3f}; '
      f'median over 32 planes: acc {np.median([r[1][0] for r in res]):.3f}')

# --- R3 PCA-1 and the PCA pair-plane phases (paired eigenplanes, E2a frame)
pca = PCA(n_components=64, random_state=SEED).fit(Xtr)
Z = pca.transform(X)
ev = pca.explained_variance_ratio_
print(f'PCA: variance share PC1 {ev[0]:.3f}, PC1+2 {ev[:2].sum():.3f}, top-10 {ev[:10].sum():.3f}, top-32 {ev[:32].sum():.3f}')
a, mi, ov = report('PCA-1', Z[:, 0])
print(f'R3 PCA-1: acc {a:.3f}, MI {mi:.3f} bits, overlap {ov:.3f}')
pres = [(j, report(f'phase_pca_{j}', np.arctan2(Z[:, 2*j+1], Z[:, 2*j]), circular=True)) for j in range(32)]
bp = max(pres, key=lambda t: t[1][0])
print(f'   paired-eigenplane phases: best plane {bp[0]} acc {bp[1][0]:.3f}, MI {bp[1][1]:.3f}, overlap {bp[1][2]:.3f}; '
      f'plane 0 (PC1,PC2) acc {pres[0][1][0]:.3f}')

# --- R4 LDA-1 (supervised linear optimum in one dimension) and LDA-2 phase
lda = LinearDiscriminantAnalysis(n_components=2).fit(Xtr, ytr)
L = lda.transform(X)
a, mi, ov = report('LDA-1', L[:, 0])
print(f'R4 LDA-1: acc {a:.3f}, MI {mi:.3f} bits, overlap {ov:.3f}')
a2, mi2, ov2 = report('LDA-2 phase', np.arctan2(L[:, 1], L[:, 0]), circular=True)
print(f'   LDA (2-D) phase: acc {a2:.3f}, MI {mi2:.3f}; LDA-2 plane kNN acc {acc_knn(L[itr,:2], L[ite,:2]):.3f}')

# --- R5 spectral ring: dense Gaussian kernel of cosine distance on a 6000-point subsample,
#     Lanczos for the top eigenvectors, Nystrom extension in blocks (the graph stays connected)
t0 = time.time()
sub = np.random.RandomState(SEED).choice(n, 6000, replace=False)
Xs = X[sub]
Dd = 1.0 - Xs @ Xs.T
eps = np.median(np.sort(Dd, axis=1)[:, 20])
Wd = np.exp(-Dd / eps); np.fill_diagonal(Wd, 0)
degd = Wd.sum(1); Ls = Wd / np.sqrt(np.outer(degd, degd))
vals, vecs = eigsh(Ls, k=4, which='LA', tol=1e-6); o_ = np.argsort(-vals); vals = vals[o_]; vecs = vecs[:, o_]
psi = vecs[:, 1:3] / np.sqrt(degd)[:, None]
ext = np.zeros((n, 2))
for a0 in range(0, n, 2000):
    Wx = np.exp(-(1.0 - X[a0:a0+2000] @ Xs.T) / eps)
    ext[a0:a0+2000] = (Wx @ psi) / Wx.sum(1, keepdims=True)
sp_ang = np.arctan2(ext[:, 1], ext[:, 0]); sp_line = ext[:, 0]
a, mi, ov = report('spectral ring', sp_ang, circular=True)
a1, mi1, ov1 = report('Fiedler-1', sp_line)
print(f'R5 spectral ring (angle of the top two nontrivial diffusion eigenvectors, Nystrom-extended): acc {a:.3f}, MI {mi:.3f}, overlap {ov:.3f}; '
      f'Fiedler line: acc {a1:.3f}, MI {mi1:.3f}, overlap {ov1:.3f}; eigenvalues {vals[1]:.5f},{vals[2]:.5f},{vals[3]:.5f} (near-1: cluster indicators)  ({time.time()-t0:.0f}s)')

# --- R6 Hilbert index on quantised top-d PCA coordinates
def hilbert_index_2d(xq, yq, bits):
    # standard xy2d
    idx = np.zeros(len(xq), dtype=np.int64); x = xq.copy(); y = yq.copy()
    s = 1 << (bits - 1)
    while s > 0:
        rx = ((x & s) > 0).astype(np.int64); ry = ((y & s) > 0).astype(np.int64)
        idx += s * s * ((3 * rx) ^ ry)
        # rotate
        m = ry == 0
        flip = m & (rx == 1)
        x[flip] = s - 1 - x[flip]; y[flip] = s - 1 - y[flip]
        x[m], y[m] = y[m].copy(), x[m].copy()
        s >>= 1
    return idx
bits = 8
def q(v):
    lo, hi = np.quantile(v, [0.001, 0.999]); return np.clip(((v - lo) / (hi - lo) * (2**bits - 1)).astype(np.int64), 0, 2**bits - 1)
h2 = hilbert_index_2d(q(Z[:, 0]), q(Z[:, 1]), bits).astype(float)
a, mi, ov = report('Hilbert-2D(PC1,PC2)', h2)
print(f'R6 Hilbert index on PC1,PC2 ({bits} bits/axis): acc {a:.3f}, MI {mi:.3f}, overlap {ov:.3f}')

# --- R7 codebook ring: k-means K, then order the codes on a cycle by spectral ordering of centroid similarity
def codebook_ring(K):
    km = KMeans(n_clusters=K, n_init=4, random_state=SEED).fit(Xtr)
    C = km.cluster_centers_ / np.linalg.norm(km.cluster_centers_, axis=1, keepdims=True)
    code = km.predict(X)
    # purity readout: majority label per code (fit on train)
    maj = {}
    for c in range(K):
        m = code[itr] == c
        maj[c] = np.bincount(ytr[m]).argmax() if m.any() else classes[counts.argmax()]
    pred = np.array([maj[c] for c in code[ite]])
    acc = float((pred == yte).mean())
    # ring ordering of the codes: angle of the top two eigenvectors of the centroid affinity
    A = np.exp((C @ C.T - 1) / 0.25); np.fill_diagonal(A, 0)
    dg = A.sum(1); Ls = (A / np.sqrt(np.outer(dg, dg)))
    w_, v_ = np.linalg.eigh(Ls); v_ = v_[:, ::-1]
    ang = np.arctan2(v_[:, 2] / np.sqrt(dg), v_[:, 1] / np.sqrt(dg))
    ring = np.argsort(ang)                       # code order around the cycle
    pos = np.empty(K, dtype=int); pos[ring] = np.arange(K)
    adj = np.array([C[ring[i]] @ C[ring[(i+1) % K]] for i in range(K)])
    rand = (C @ C.T)[np.triu_indices(K, 1)]
    s_all = pos[code] * (2*np.pi / K)             # the ring register value of each pixel
    mi = mi_bits(s_all[ite], yte, bins=min(64, K), circular=True)
    ov = overlap(s_all, circular=True)
    # collision: fraction of pixels whose 64-D nearest neighbour lands in a different code
    nn1 = N64[:, 0]
    split = float(np.mean(code[probe] != code[nn1]))
    return acc, mi, ov, float(adj.mean()), float(np.median(rand)), split
print('R7 codebook ring (k-means codes ordered on a cycle):')
for K in [7, 20, 70, 355]:
    acc, mi, ov, adjc, randc, split = codebook_ring(K)
    results.append((f'codebook ring K={K}', acc, mi, ov))
    print(f'   K={K:4d}: purity acc {acc:.3f}, MI {mi:.3f} bits, overlap {ov:.3f}, ring-adjacent centroid cosine {adjc:.3f} '
          f'(random pair median {randc:.3f}), 1-NN split across codes {split:.3f}')

# --- the trivial upper bound: the reading IS the 64-D classifier's output (K = 11 symbols)
print(f'\nUpper bound for any 11-symbol reading = 64-D classifier accuracy {base_knn:.3f} (the label itself), overlap of that reading ~ 1/11 of neighbours by chance within class')

print('\nSUMMARY (acc / MI bits / 10-NN overlap):')
for r in sorted(results, key=lambda t: -t[1])[:14]:
    print(f'   {r[0]:24s} {r[1]:.3f}  {r[2]:.3f}  {r[3]:.3f}')
json.dump({'n': int(n), 'Hy': Hy, 'base_knn': base_knn, 'base_lr': base_lr, 'base_cent': base_cent, 'mi64': mi64,
           'results': results, 'pca_var': ev[:12].tolist()}, open('chart_readings.json', 'w'), indent=1)
