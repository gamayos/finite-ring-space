"""tower_encoding.py -- the residue encoding of an embedding: a tower of alphabets (residual
quantisation, K symbols per level, L levels) read as one residue r = sum_l c_l K^l of a ring of
order K^L.  Chart-grade [approx]; deterministic.

Tests on held-out pixels:
  injectivity at the collision radius: fraction of pixels whose decoded vector lies within
     theta_eff = 0.021 rad (1.2 deg) of the original (and within 2, 3 theta_eff);
  pairing recovery: correlation of decoded cosine with true cosine on random pairs, and the
     10-NN overlap of the decoded field with the 64-D field (both symmetric-distance);
  classification: kNN accuracy on decoded vectors against the 64-D baseline.
Compared with PCA truncation and with product quantisation at matched bit budgets.
"""
import numpy as np, math, sys, time, json
from sklearn.cluster import KMeans
from sklearn.decomposition import PCA
from sklearn.model_selection import train_test_split
from sklearn.neighbors import KNeighborsClassifier, NearestNeighbors

SEED = 13
THETA = 0.021
from design import merge_labels, load_census_02, NAMES   # D37-a (11 December 2026): ten classes, the census from its banked halves
d = np.load('sample_tiles.npz'); X = d['X']; y = merge_labels(d['y'])
X = X / np.linalg.norm(X, axis=1, keepdims=True); n = len(X)
itr, ite = train_test_split(np.arange(n), test_size=0.3, random_state=SEED, stratify=y)
Xtr, Xte, ytr, yte = X[itr], X[ite], y[itr], y[ite]
rs = np.random.RandomState(SEED)
probe = rs.choice(len(ite), 1500, replace=False)
nn64 = NearestNeighbors(n_neighbors=11, metric='cosine').fit(Xte)
_, N64 = nn64.kneighbors(Xte[probe]); N64 = N64[:, 1:]
pi_, pj_ = rs.choice(len(ite), 20000), rs.choice(len(ite), 20000)
true_cos = np.sum(Xte[pi_] * Xte[pj_], axis=1)
base_acc = float((KNeighborsClassifier(n_neighbors=10).fit(Xtr, ytr).predict(Xte) == yte).mean())
print(f'n={n}; 64-D kNN accuracy {base_acc:.3f}; theta_eff = {THETA} rad = {math.degrees(THETA):.2f} deg')

def evaluate(name, Dec, bits):
    """Dec: decoded unit vectors for the test split"""
    Dn = Dec / np.maximum(np.linalg.norm(Dec, axis=1, keepdims=True), 1e-12)
    ang = np.arccos(np.clip(np.sum(Dn * Xte, axis=1), -1, 1))
    f1, f2, f3 = float(np.mean(ang <= THETA)), float(np.mean(ang <= 2*THETA)), float(np.mean(ang <= 3*THETA))
    med = float(np.median(ang))
    dec_cos = np.sum(Dn[pi_] * Dn[pj_], axis=1)
    r = float(np.corrcoef(true_cos, dec_cos)[0, 1]); rmse = float(np.sqrt(np.mean((true_cos - dec_cos)**2)))
    nn = NearestNeighbors(n_neighbors=11, metric='cosine').fit(Dn)
    _, Nd = nn.kneighbors(Dn[probe]); Nd = Nd[:, 1:]
    ov = float(np.mean([len(set(a) & set(b)) / 10 for a, b in zip(N64, Nd)]))
    acc = float((KNeighborsClassifier(n_neighbors=10).fit(Xtr, ytr).predict(Dn) == yte).mean())
    print(f'{name:34s} {bits:5.1f} bits | within theta_eff {f1:.3f}, 2x {f2:.3f}, 3x {f3:.3f}, median {math.degrees(med):5.2f} deg | '
          f'cos corr {r:.4f} rmse {rmse:.4f} | 10-NN overlap {ov:.3f} | kNN acc {acc:.3f}')
    return dict(name=name, bits=bits, f1=f1, f2=f2, f3=f3, med_deg=math.degrees(med), r=r, rmse=rmse, ov=ov, acc=acc)

results = []
# --- residual quantisation tower
def rq_train(K, L):
    books = []; R = Xtr.copy()
    for l in range(L):
        km = KMeans(n_clusters=K, n_init=1, random_state=SEED + l, max_iter=50).fit(R)
        books.append(km.cluster_centers_); R = R - km.cluster_centers_[km.predict(R)]
    return books
def rq_encode(books, Z):
    R = Z.copy(); codes = []
    for C in books:
        c = np.argmin(((R[:, None, :] - C[None, :, :])**2).sum(-1), axis=1) if len(Z) < 4000 else \
            np.concatenate([np.argmin(((R[a:a+2000, None, :] - C[None, :, :])**2).sum(-1), axis=1) for a in range(0, len(Z), 2000)])
        codes.append(c); R = R - C[c]
    return np.stack(codes, 1)
def rq_decode(books, codes):
    return sum(C[codes[:, l]] for l, C in enumerate(books))

for K in [190, 300]:
    t0 = time.time()
    books = rq_train(K, 8)
    for L in [1, 2, 3, 4, 5, 6, 8]:
        codes = rq_encode(books[:L], Xte)
        results.append(evaluate(f'tower K={K} L={L}', rq_decode(books[:L], codes), L * math.log2(K)))
    print(f'   ({time.time()-t0:.0f}s)')

# --- PCA truncation at matched budgets (d coordinates x 8 bits)
pca = PCA(n_components=64, random_state=SEED).fit(Xtr)
for dcomp in [4, 5, 6, 8, 12, 16, 24, 32]:
    Zc = pca.transform(Xte); Zc[:, dcomp:] = 0
    results.append(evaluate(f'PCA-{dcomp} (8-bit coords)', pca.inverse_transform(Zc), 8 * dcomp))

# --- product quantisation: m sub-vectors of 64/m dims, 256 codes each
for m in [4, 8]:
    sub = 64 // m; Dec = np.zeros_like(Xte)
    for s in range(m):
        km = KMeans(n_clusters=256, n_init=1, random_state=SEED + s, max_iter=50).fit(Xtr[:, s*sub:(s+1)*sub])
        Dec[:, s*sub:(s+1)*sub] = km.cluster_centers_[km.predict(Xte[:, s*sub:(s+1)*sub])]
    results.append(evaluate(f'PQ m={m} x 256', Dec, 8 * m))

json.dump(results, open('tower_encoding.json', 'w'), indent=1)
