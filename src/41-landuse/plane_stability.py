"""plane_stability.py -- diagnostic for T11 (report-only): sampling stability against population dependence of the class
ring plane (R1-R2).  For the large classes: principal angles between top eigenplanes fitted on (a) two random halves of
North America, (b) the western and eastern halves of North America, (c) the northern and southern halves of North
America, (d) two random halves of South America, (e) all nodes minus North America against all nodes, (f) all minus
South America against all; and the residual eigenvalue spectrum (fractions of the top six components, pooled)."""
import numpy as np, sys
from sklearn.decomposition import PCA
from scipy.linalg import subspace_angles
from class_frames import continent

d = np.load(sys.argv[1] if len(sys.argv) > 1 else 'nodes_dev_labelled.npz', allow_pickle=True)
X = d['X'] / np.linalg.norm(d['X'], axis=1, keepdims=True); y = d['y'].astype(int); lon = d['lon']; lat = d['lat']
cont = continent(lon, lat); names = {10:'tree',30:'grass',40:'crop',60:'bare',80:'water',20:'shrub'}
rs = np.random.RandomState(13)
def plane(m):
    R = X[m] - X[m].mean(0); return PCA(8, random_state=13).fit(R)
def ang(a, b): return np.degrees(subspace_angles(a.components_[:2].T, b.components_[:2].T)).round(0).astype(int).tolist()
print('class   | NA halves | NA W/E | NA N/S | SA halves | all-NA vs all | all-SA vs all | pooled spectrum (top 6)')
for cls in (10, 20, 30, 40, 60, 80):
    c = y == cls; na = c & (cont == 'North America'); sa = c & (cont == 'South America')
    h = rs.rand(len(y)) < 0.5
    a = ang(plane(na & h), plane(na & ~h))
    w = ang(plane(na & (lon < np.median(lon[na]))), plane(na & (lon >= np.median(lon[na]))))
    n = ang(plane(na & (lat < np.median(lat[na]))), plane(na & (lat >= np.median(lat[na]))))
    s = ang(plane(sa & h), plane(sa & ~h))
    pall = plane(c); e1 = ang(plane(c & ~(cont == 'North America')), pall); e2 = ang(plane(c & ~(cont == 'South America')), pall)
    spec = pall.explained_variance_ratio_[:6].round(3).tolist()
    print(f'{names[cls]:7s} | {a} | {w} | {n} | {s} | {e1} | {e2} | {spec}')
