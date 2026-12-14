"""harmonic_test2.py -- phase locking with a permutation null (marginal concentration removed) and the
conditional test: is theta_k a function of theta_j?  Chart-grade [approx]."""
import numpy as np, math, itertools
from sklearn.decomposition import PCA
from design import merge_labels, load_census_02, NAMES   # D37-a (11 December 2026): ten classes, the census from its banked halves
d = np.load('sample_tiles.npz'); X = d['X'] / np.linalg.norm(d['X'], axis=1, keepdims=True); y = merge_labels(d['y'])
c = load_census_02(); Xc = c['X'] / np.linalg.norm(c['X'], axis=1, keepdims=True)
names = NAMES
pca = PCA(64, random_state=13).fit(X)
def phases(Z): return np.stack([np.arctan2(Z[:, 2*j+1], Z[:, 2*j]) for j in range(Z.shape[1]//2)], 1)
def amps(Z): return np.stack([np.hypot(Z[:, 2*j+1], Z[:, 2*j]) for j in range(Z.shape[1]//2)], 1)
rs = np.random.RandomState(13)
def test(TH, A, label, maxm=3, nplanes=8):
    rows = []
    for j, k in itertools.combinations(range(nplanes), 2):
        perm = rs.permutation(len(TH))
        for a in range(1, maxm+1):
            for b in range(-maxm, maxm+1):
                if b == 0: continue
                R = abs(np.mean(np.exp(1j*(a*TH[:, j] - b*TH[:, k]))))
                Rp = abs(np.mean(np.exp(1j*(a*TH[:, j] - b*TH[perm, k]))))
                rows.append((R - Rp, R, Rp, j, k, a, b))
    rows.sort(reverse=True)
    # conditional test for the top relation: bin theta_j, resultant of (b*theta_k - a*theta_j) within bins, weighted
    ex, R, Rp, j, k, a, b = rows[0]
    bins = np.floor((TH[:, j] % (2*np.pi)) / (2*np.pi) * 12).astype(int)
    cond = [abs(np.mean(np.exp(1j*(a*TH[bins == q, j] - b*TH[bins == q, k])))) for q in range(12) if (bins == q).sum() > 30]
    # amplitude share of the two planes
    print(f'{label}: n={len(TH)}; top excess locking ({j},{k}; a={a}, b={b}): R={R:.3f}, permutation null={Rp:.3f}, excess={ex:.3f}; '
          f'conditional resultant across 12 bins of theta_{j}: median {np.median(cond):.3f}, min {np.min(cond):.3f}; '
          f'mean amplitude of planes {j},{k}: {A[:, j].mean():.3f}, {A[:, k].mean():.3f}; '
          f'tests with excess > 0.2: {sum(1 for r in rows if r[0] > 0.2)} of {len(rows)}')
Z = pca.transform(X); Zc = pca.transform(Xc)
test(phases(Z[:, :16]), amps(Z[:, :16]), 'tiles pooled, top 8 eigenplanes')
test(phases(Zc[:, :16]), amps(Zc[:, :16]), 'Americas census pooled, top 8 eigenplanes')
for cls in (40, 10, 60, 80):
    m = y == cls; test(phases(Z[m, :16]), amps(Z[m, :16]), f'tiles, {names[cls]} only')
# control: one-residue field with amplitude noise
th = rs.uniform(0, 2*np.pi, 5000); TH = np.stack([((j+1)*th + 0.3*rs.standard_normal(5000)) % (2*np.pi) for j in range(8)], 1)
test(TH, np.ones_like(TH), 'control: one-residue field, 8 harmonics, phase noise 0.3 rad')
