"""coverage.py -- diagnostic for T11 (report-only): training-pool coverage of the held-out nodes, per class, for the
continental folds (protocol S1 on the development data) and the interleaved folds (loco_emulation.py): the median
cosine to the nearest training node, and the fraction of held-out nodes whose nearest training node lies within the
class's own 10-NN radius (median 10th-neighbour cosine inside the training pool).  Coverage is a label-free
statistic of a fold, computable before any metric."""
import numpy as np, sys
from sklearn.neighbors import NearestNeighbors
from class_frames import continent, names

d = np.load(sys.argv[1] if len(sys.argv) > 1 else 'nodes_dev_labelled.npz', allow_pickle=True)
X = (d['X'] / np.linalg.norm(d['X'], axis=1, keepdims=True)).astype(np.float32); y = d['y'].astype(int); lon = d['lon']; lat = d['lat']
cont = continent(lon, lat); inter = ((np.floor(lon / 2) + np.floor(lat / 2)) % 6).astype(int)
rs = np.random.RandomState(13)
def cov(mtr, mte):
    itr = np.flatnonzero(mtr); ite = np.flatnonzero(mte)
    if len(itr) > 30000: itr = rs.choice(itr, 30000, replace=False)
    if len(ite) > 10000: ite = rs.choice(ite, 10000, replace=False)
    nn = NearestNeighbors(n_neighbors=11, metric='cosine').fit(X[itr])
    d_in = nn.kneighbors(X[itr[:5000]])[0][:, 10]; r10 = np.median(d_in)
    d_te = nn.kneighbors(X[ite], n_neighbors=1)[0][:, 0]
    return 1 - np.median(d_te), (d_te <= r10).mean(), 1 - r10
print('class    | fold                | n_te  | median nearest cos | frac within 10-NN radius | 10-NN radius cos')
for cls in (10, 30, 60, 80, 40, 20):
    rows = []
    for f in ('North America', 'South America', 'Asia'):
        mte = (cont == f) & (y == cls); mtr = (cont != f) & (cont != 'Antarctica') & (y == cls)
        if mte.sum() >= 400: rows.append((f, mte.sum(), *cov(mtr, mte)))
    for f in (0, 3):
        mte = (inter == f) & (y == cls); mtr = (inter != f) & (y == cls)
        if mte.sum() >= 400: rows.append((f'interleaved {f}', mte.sum(), *cov(mtr, mte)))
    for r in rows: print(f'{names[cls]:8s} | {str(r[0]):19s} | {r[1]:5d} | {r[2]:.4f} | {r[3]:.2f} | {r[4]:.4f}')
