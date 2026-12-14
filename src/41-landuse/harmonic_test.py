"""harmonic_test.py -- is the embedding a reading of ONE ring residue?  The strongest one-dimensional
mapping the paper's own pairing encoding allows: the 32 plane phases are integer multiples of a single
angle, theta_j = m_j * theta + c_j (a Fourier reading of one ring position), in which case the pairing
Re sum z_j conj(w_j) = sum r_j s_j cos(m_j (theta - theta')) is a function of the ring difference.
Test: phase locking between planes -- the mean resultant of a*theta_j - b*theta_k over pixels, for
small integers a, b.  Under independent phases the resultant is ~ 1/sqrt(n); under a one-residue
reading some (a, b) gives a resultant near 1.  Frames tested: released pairs, paired eigenplanes
(the E2a frame), and the same within one land-cover class.  Chart-grade [approx]."""
import numpy as np, math, itertools
from sklearn.decomposition import PCA
from design import merge_labels, load_census_02, NAMES   # D37-a (11 December 2026): ten classes, the census from its banked halves
d = np.load('sample_tiles.npz'); X = d['X'] / np.linalg.norm(d['X'], axis=1, keepdims=True); y = merge_labels(d['y']); n = len(X)
c = load_census_02(); Xc = c['X'] / np.linalg.norm(c['X'], axis=1, keepdims=True)
names = NAMES

def phases(Z):
    return np.stack([np.arctan2(Z[:, 2*j+1], Z[:, 2*j]) for j in range(Z.shape[1]//2)], 1)

def locking(TH, label, maxm=4):
    m = TH.shape[1]; best = []
    for j, k in itertools.combinations(range(m), 2):
        for a in range(1, maxm+1):
            for b in range(-maxm, maxm+1):
                if b == 0: continue
                R = abs(np.mean(np.exp(1j*(a*TH[:, j] - b*TH[:, k]))))
                best.append((R, j, k, a, b))
    best.sort(reverse=True)
    null = 1/math.sqrt(len(TH))
    print(f'{label}: n={len(TH)}, planes={m}, pairs x (a,b) tested={len(best)}; null resultant ~ {null:.4f}; '
          f'top: ' + ', '.join(f'({j},{k};{a},{b}) R={R:.3f}' for R, j, k, a, b in best[:4]) +
          f'; median R={np.median([t[0] for t in best]):.4f}; fraction of tests with R>0.3: {np.mean([t[0]>0.3 for t in best]):.4f}')
    return best

# amplitude-weighted view: planes with tiny amplitude have noisy phases; restrict to the top planes by variance
pca = PCA(64, random_state=13).fit(X); Z = pca.transform(X); Zc = pca.transform(Xc)
print('paired-eigenplane frame (top 16 planes = 32 PCs, 82.5% of variance):')
locking(phases(Z[:, :32]), 'tiles, pooled')
locking(phases(Zc[:, :32]), 'Americas census, pooled')
for cls in (40, 10, 60, 80):
    m = y == cls
    locking(phases(Z[m, :32]), f'tiles, class {names[cls]} only')
print('released-basis pairs (32 planes):')
locking(phases(X), 'tiles, pooled, released pairs')
# the paper's own positive case as a control: along a latitude ring the phase winds with longitude.
# Here: a synthetic control -- a one-residue field theta_j = j*theta gives R = 1 at (j,k;k,j):
th = np.random.RandomState(13).uniform(0, 2*np.pi, 5000)
TH = np.stack([((j+1)*th) % (2*np.pi) for j in range(6)], 1)
locking(TH, 'control: synthetic one-residue field, 6 harmonics')
