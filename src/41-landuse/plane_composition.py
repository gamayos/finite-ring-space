"""plane_composition.py -- diagnostic for T11 (report-only): is the rotation of the class ring plane between populations
a matter of regime composition?  (a) spatially interleaved halves of North America (2-degree checkerboard parity;
5-degree longitude stripes) that share the regime composition, against the contiguous halves; (b) North America
re-weighted to South America's |latitude| distribution (weighted PCA, 5-degree bins): angle to the South American plane
before and after re-weighting."""
import numpy as np, sys
from sklearn.decomposition import PCA
from scipy.linalg import subspace_angles
from class_frames import continent

d = np.load(sys.argv[1] if len(sys.argv) > 1 else 'nodes_dev_labelled.npz', allow_pickle=True)
X = d['X'] / np.linalg.norm(d['X'], axis=1, keepdims=True); y = d['y'].astype(int); lon = d['lon']; lat = d['lat']
cont = continent(lon, lat); names = {10:'tree',30:'grass',40:'crop',60:'bare',80:'water',20:'shrub'}
def plane(m, w=None):
    Xm = X[m]; w = np.ones(len(Xm)) if w is None else w; w = w / w.sum()
    mu = (w[:, None] * Xm).sum(0); R = (Xm - mu) * np.sqrt(w)[:, None] * np.sqrt(len(Xm))
    return PCA(8, random_state=13).fit(R)
def ang(a, b): return np.degrees(subspace_angles(a.components_[:2].T, b.components_[:2].T)).round(0).astype(int).tolist()
print('class  | NA checkerboard 2deg | NA lon stripes 5deg | NA N/S (contiguous) | NA vs SA | NA reweighted to SA |lat| vs SA | SA reweighted to NA |lat| vs NA | shared |lat| range')
for cls in (10, 20, 30, 40, 60, 80):
    c = y == cls; na = c & (cont == 'North America'); sa = c & (cont == 'South America')
    cb = ((np.floor(lon / 2) + np.floor(lat / 2)) % 2 == 0); st = (np.floor(lon / 5) % 2 == 0)
    a1 = ang(plane(na & cb), plane(na & ~cb)); a2 = ang(plane(na & st), plane(na & ~st))
    a3 = ang(plane(na & (lat < np.median(lat[na]))), plane(na & (lat >= np.median(lat[na]))))
    pna, psa = plane(na), plane(sa); a4 = ang(pna, psa)
    bins = np.arange(0, 95, 5); hna = np.histogram(np.abs(lat[na]), bins)[0] / na.sum(); hsa = np.histogram(np.abs(lat[sa]), bins)[0] / sa.sum()
    ratio = np.where(hna > 0, hsa / np.maximum(hna, 1e-9), 0); w = ratio[np.clip(np.digitize(np.abs(lat[na]), bins) - 1, 0, len(bins) - 2)]
    a5 = ang(plane(na, w), psa)
    ratio2 = np.where(hsa > 0, hna / np.maximum(hsa, 1e-9), 0); w2 = ratio2[np.clip(np.digitize(np.abs(lat[sa]), bins) - 1, 0, len(bins) - 2)]
    a6 = ang(plane(sa, w2), pna)
    shared = (hna > 0.01) & (hsa > 0.01); rng = f'{bins[:-1][shared].min()}-{bins[1:][shared].max()}' if shared.any() else '-'
    print(f'{names[cls]:6s} | {a1} | {a2} | {a3} | {a4} | {a5} | {a6} | {rng}')
