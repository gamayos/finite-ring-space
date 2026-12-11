"""loco_emulation.py -- diagnostic for T11 (report-only): the same M1/M2 machinery as class_frames.py on six spatially
interleaved folds (2-degree cells, (floor(lon/2) + floor(lat/2)) mod 6) instead of the continental folds.  Each fold's
training pool then spans every biome of the development data, which is what the global census's continental folds
will do and the rehearsal's cannot.  Not a protocol result: the folds are not the protocol's folds."""
import numpy as np, sys, json
from class_frames import continent, fit_frame, encode, m1, m2, names, MIN_TRAIN, THRESH_CLASSES

d = np.load(sys.argv[1] if len(sys.argv) > 1 else 'nodes_dev_labelled.npz', allow_pickle=True)
X = d['X'] / np.linalg.norm(d['X'], axis=1, keepdims=True); y = d['y'].astype(int); lon = d['lon']; lat = d['lat']
blocks = (np.floor(lon / 2).astype(int) * 1000 + np.floor(lat / 2).astype(int))
fold = ((np.floor(lon / 2) + np.floor(lat / 2)) % 6).astype(int)
rs = np.random.RandomState(13); res = {}
print('interleaved folds, nodes per fold:', np.bincount(fold).tolist())
print('class    fold  n_tr   n_te  ring excess | M1 sectors r     |dlat| perm% | M2 agree null')
for cls in (10, 30, 60, 80, 40, 20):
    res[int(cls)] = []
    for f in range(6):
        mtr = (fold != f) & (y == cls); mte = (fold == f) & (y == cls)
        if mtr.sum() < MIN_TRAIN or mte.sum() < MIN_TRAIN: continue
        fr = fit_frame(X[mtr], rs); L2tr, _, _, _ = encode(fr, X[mtr]); L2te, _, _, _ = encode(fr, X[mte])
        r1 = m1(L2tr, lat[mtr], L2te, lat[mte], rs, nboot=0, nperm=300, blocks_te=None); r2 = m2(fr, X[mte], rs)
        ex = fr['ladder'][0][2] - fr['ladder'][0][3]
        flag = (' PASS' if (r1['r'] >= 0.8 and r1['dlat'] <= 10) else ' FAIL') if (cls in THRESH_CLASSES and r1.get('sectors', 0) >= 4) else ''
        print(f"{names[cls]:8s} {f}  {mtr.sum():6d} {mte.sum():6d}  {str(fr['ring'])[0]}  {ex:5.2f} | {r1.get('sectors',0):3d} {r1.get('r', float('nan')):5.2f} {r1.get('dlat', float('nan')):5.1f} {100*r1.get('perm_pct', float('nan')):5.1f} | {r2['agree']:5.2f} {r2['null']:5.2f}{flag}", flush=True)
        res[int(cls)].append(dict(fold=f, n_tr=int(mtr.sum()), n_te=int(mte.sum()), ring=fr['ring'], excess=float(ex), M1=r1, M2=r2))
json.dump(res, open('loco_emulation.json', 'w'), indent=1, default=str)
