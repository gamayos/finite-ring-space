"""plane_dependence.py -- diagnostic for T11 (report-only, no threshold): is the class ring's plane a property of the
class or of the population it is fitted on?  For each class with >= 400 nodes on both American continents and on the
Old-World tiles: the top eigenplane per population and pooled; principal angles between them; the ring excess per
population; the held-out variance each plane captures; and the M1 coherence (sector -> median |lat|, NA against SA)
under three frames: fitted on NA only, on SA only, and pooled (seen).  Chart-grade [approx]; seed 13."""
import numpy as np, sys, json
from class_frames import continent, fit_frame, encode, m1, B2, MIN_SECTOR
from scipy.linalg import subspace_angles

d = np.load(sys.argv[1] if len(sys.argv) > 1 else 'nodes_dev_labelled.npz', allow_pickle=True)
X = d['X'] / np.linalg.norm(d['X'], axis=1, keepdims=True); y = d['y'].astype(int); lon = d['lon']; lat = d['lat']
cont = continent(lon, lat); pop = np.where(cont == 'North America', 'NA', np.where(cont == 'South America', 'SA', 'OW'))
names = {10:'tree',20:'shrub',30:'grass',40:'crop',50:'built',60:'bare',70:'snow',80:'water',90:'wetland',95:'mangrove',100:'moss'}
rs = np.random.RandomState(13); out = {}
print('class    n NA/SA/OW | excess NA/SA/OW/pool | angles NA-SA  NA-pool  SA-pool  NA-OW  SA-OW | var captured on SA: NA-plane/SA-plane ; on NA: SA-plane/NA-plane | M1 NA<->SA r,|d|: frameNA frameSA framePool')
for cls in sorted(np.unique(y)):
    n = {p: int(((y == cls) & (pop == p)).sum()) for p in ('NA', 'SA', 'OW')}
    if min(n['NA'], n['SA']) < 400: continue
    fr = {}
    for p in ('NA', 'SA', 'OW'):
        if n[p] >= 400: fr[p] = fit_frame(X[(y == cls) & (pop == p)], rs)
    fr['pool'] = fit_frame(X[y == cls], rs)
    ex = {k: round(v['ladder'][0][2] - v['ladder'][0][3], 2) for k, v in fr.items()}
    ang = lambda a, b: np.degrees(subspace_angles(fr[a]['comp'][:2].T, fr[b]['comp'][:2].T)).round(0).tolist() if a in fr and b in fr else '-'
    def captured(plane_from, on):
        R = X[(y == cls) & (pop == on)] - fr[plane_from]['mu']; Z = R @ fr[plane_from]['comp'][:2].T
        return float((Z**2).sum() / (R**2).sum())
    cap = (captured('NA', 'SA'), captured('SA', 'SA'), captured('SA', 'NA'), captured('NA', 'NA'))
    m1s = {}
    for f in ('NA', 'SA', 'pool'):
        a = (y == cls) & (pop == 'NA'); b = (y == cls) & (pop == 'SA')
        La, _, _, _ = encode(fr[f], X[a]); Lb, _, _, _ = encode(fr[f], X[b])
        r = m1(La, lat[a], Lb, lat[b], rs, nboot=0, nperm=200); m1s[f] = (r.get('sectors'), round(r.get('r', float('nan')), 2), round(r.get('dlat', float('nan')), 1))
    out[int(cls)] = dict(n=n, excess=ex, ang_NA_SA=ang('NA','SA'), ang_NA_pool=ang('NA','pool'), ang_SA_pool=ang('SA','pool'), ang_NA_OW=ang('NA','OW'), ang_SA_OW=ang('SA','OW'), captured=cap, m1=m1s)
    print(f"{names[cls]:8s} {n['NA']:6d}/{n['SA']:6d}/{n['OW']:5d} | {ex.get('NA','-')}/{ex.get('SA','-')}/{ex.get('OW','-')}/{ex['pool']} | {ang('NA','SA')} {ang('NA','pool')} {ang('SA','pool')} {ang('NA','OW')} {ang('SA','OW')} | {cap[0]:.2f}/{cap[1]:.2f} ; {cap[2]:.2f}/{cap[3]:.2f} | {m1s['NA']} {m1s['SA']} {m1s['pool']}")
json.dump(out, open('plane_dependence.json', 'w'), indent=1, default=str)
