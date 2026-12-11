"""plane_support.py -- diagnostic for T11 (report-only): a support-weighted variant of R1 -- the eigenplane of the class's
k-means centroids (K = 64, seed 13, equal weights) instead of the eigenplane of the nodes -- tested for stability under
the same splits as plane_stability.py, and for its climate reading (Spearman of ring phase against |lat| on the
population it is fitted on and on the held-out population).  Not the rule of record."""
import numpy as np, sys
from sklearn.decomposition import PCA
from sklearn.cluster import KMeans
from scipy.linalg import subspace_angles
from scipy.stats import spearmanr
from class_frames import continent

d = np.load(sys.argv[1] if len(sys.argv) > 1 else 'nodes_dev_labelled.npz', allow_pickle=True)
X = d['X'] / np.linalg.norm(d['X'], axis=1, keepdims=True); y = d['y'].astype(int); lon = d['lon']; lat = d['lat']
cont = continent(lon, lat); names = {10:'tree',30:'grass',40:'crop',60:'bare',80:'water',20:'shrub'}
K = int(sys.argv[2]) if len(sys.argv) > 2 else 64
rs = np.random.RandomState(13)
def plane_nodes(m):
    R = X[m] - X[m].mean(0); return PCA(8, random_state=13).fit(R), X[m].mean(0)
def plane_support(m):
    sub = np.flatnonzero(m); sub = rs.choice(sub, min(len(sub), 20000), replace=False)
    C = KMeans(n_clusters=K, n_init=1, random_state=13).fit(X[sub]).cluster_centers_
    mu = C.mean(0); return PCA(min(8, K - 1), random_state=13).fit(C - mu), mu
def ang(a, b): return np.degrees(subspace_angles(a[0].components_[:2].T, b[0].components_[:2].T)).round(0).astype(int).tolist()
def phase_lat(pl, m):
    Z = (X[m] - pl[1]) @ pl[0].components_[:2].T; th = np.arctan2(Z[:, 1], Z[:, 0])
    # circular-linear: best of cos/sin shifts, Spearman of unwrapped phase from the largest gap
    h = np.histogram(th, bins=36, range=(-np.pi, np.pi))[0]; o = (np.argmin(h) + 0.5) * 2*np.pi/36 - np.pi
    u = (th - o) % (2*np.pi); return abs(spearmanr(u, np.abs(lat[m]))[0])
print(f'K = {K}. angles: NA W/E | NA N/S | all-NA vs all | all-SA vs all || phase~|lat| Spearman: pooled-fit on NA, on SA; NA-fit on SA; SA-fit on NA')
for cls in (10, 20, 30, 40, 60, 80):
    c = y == cls; na = c & (cont == 'North America'); sa = c & (cont == 'South America')
    for label, fit in (('nodes  ', plane_nodes), ('support', plane_support)):
        w = ang(fit(na & (lon < np.median(lon[na]))), fit(na & (lon >= np.median(lon[na]))))
        n = ang(fit(na & (lat < np.median(lat[na]))), fit(na & (lat >= np.median(lat[na]))))
        pall = fit(c); pna = fit(na); psa = fit(sa)
        e1 = ang(fit(c & ~(cont == 'North America')), pall); e2 = ang(fit(c & ~(cont == 'South America')), pall)
        print(f'{names[cls]:6s} {label} | {w} | {n} | {e1} | {e2} || {phase_lat(pall, na):.2f} {phase_lat(pall, sa):.2f} ; {phase_lat(pna, sa):.2f} ; {phase_lat(psa, na):.2f}')
