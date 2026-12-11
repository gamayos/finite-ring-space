"""coverage_global.py -- M15 of the validation protocol (deviation D-7, decision D10-a of 1 December 2026): the training pool's
coverage of every held-out class population, per WorldCover class and held-out continent, on the global census census_03.npz
(the protocol's continental folds S1). The first check of T07's execution report. Per cell: the median cosine from a held-out
node to its nearest training node of the class, the fraction of held-out nodes within the class's training 10-NN radius (the
median 10th-neighbour cosine inside the training pool), and the support verdict (fraction >= 0.10: in support; below: out of
support, counted as neither pass nor failure of M1-M2). The continent rule is class_frames.continent (deviation D-1), copied here
so that the script runs with numpy alone. At most 30,000 training and 10,000 held-out nodes per cell, seed 13 (coverage.py).
Usage: python3 coverage_global.py [census_03.npz] [--out coverage_global.json].  Chart-grade [approx]; deterministic."""
import numpy as np, json, sys, argparse

names = {10: 'tree', 20: 'shrub', 30: 'grass', 40: 'crop', 50: 'built', 60: 'bare', 70: 'snow', 80: 'water', 90: 'wetland', 95: 'mangrove', 100: 'moss'}
CONTINENTS = ('North America', 'South America', 'Europe', 'Africa', 'Asia', 'Oceania')

def continent(lon, lat):
    lon = np.asarray(lon); lat = np.asarray(lat); c = np.full(len(lon), 'Asia', dtype=object)
    na = (lon < -30) & ((lat > 15) | ((lat > 7) & (lon < -77))) | ((lon > -75) & (lon < -10) & (lat > 58))
    sa = (lon < -30) & ~na & (lat > -60)
    eu = ((lon >= -25) & (lon < 40) & (lat > 35.5)) | ((lon >= 40) & (lon < 60) & (lat > 42))
    eu &= ~((lon > 26) & (lat < 42) & (lon < 45)); eu &= ~((lon >= 7) & (lon < 12) & (lat < 37.5))
    af = ((lon >= -18) & (lon < 35) & (lat <= 35.5) & (lat > -36)) | ((lon >= 7) & (lon < 12) & (lat < 37.5) & (lat > 30)) | ((lon >= 35) & (lon < 52) & (lat < 15) & (lat > -36))
    oc = ((lon > 110) & (lat < -10)) | ((lon > 130) & (lat < 0)) | ((lon < -168) & (lat < 0))
    c[af] = 'Africa'; c[eu] = 'Europe'; c[oc] = 'Oceania'; c[na] = 'North America'; c[sa] = 'South America'; c[lat < -60] = 'Antarctica'
    return c

def nearest_cos(Q, P, block=2000):
    """max cosine from each row of Q to the rows of P (unit vectors)."""
    out = np.empty(len(Q), np.float32)
    for s in range(0, len(Q), block): out[s:s + block] = (Q[s:s + block] @ P.T).max(1)
    return out

def tenth_cos(P, m=5000, block=1000):
    """the 10th-neighbour cosine inside P for m of its rows (the point itself excluded)."""
    Q = P[:m]; out = np.empty(len(Q), np.float32)
    for s in range(0, len(Q), block):
        D = Q[s:s + block] @ P.T; r = np.arange(D.shape[0]) + s; D[np.arange(D.shape[0]), r] = -2.0
        out[s:s + block] = -np.partition(-D, 9, axis=1)[:, 9]
    return out

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('path', nargs='?', default='census_03.npz'); ap.add_argument('--out', default='coverage_global.json')
    ap.add_argument('--classes', default='10,20,30,40,50,60,80,90', help='WorldCover classes to run in this invocation; results merge into --out'); a = ap.parse_args()
    import os
    res = json.load(open(a.out)) if os.path.exists(a.out) else {}
    d = np.load(a.path); X = d['X'].astype(np.float32); X /= np.linalg.norm(X, axis=1, keepdims=True); y = d['label'].astype(int)
    cont = continent(d['lon'], d['lat']); rs = np.random.RandomState(13)
    print('class    | held-out continent | n_tr   | n_te  | median nearest cos | frac within 10-NN radius | 10-NN radius cos | support')
    for cls in [int(v) for v in a.classes.split(',')]:
        for f in CONTINENTS:
            mte = (cont == f) & (y == cls); mtr = (cont != f) & (cont != 'Antarctica') & (y == cls)
            if mte.sum() < 400 or mtr.sum() < 400: continue
            itr = np.flatnonzero(mtr); ite = np.flatnonzero(mte)
            if len(itr) > 30000: itr = rs.choice(itr, 30000, replace=False)
            if len(ite) > 10000: ite = rs.choice(ite, 10000, replace=False)
            P = X[itr]; r10 = float(np.median(tenth_cos(P))); near = nearest_cos(X[ite], P)
            med = float(np.median(near)); frac = float((near >= r10).mean()); sup = 'in' if frac >= 0.10 else 'OUT'
            res[f'{names[cls]}|{f}'] = dict(n_tr=int(mtr.sum()), n_te=int(mte.sum()), median_nearest_cos=med, frac_within_10nn=frac, r10_cos=r10, support=sup)
            json.dump(res, open(a.out, 'w'), indent=1)
            print(f'{names[cls]:8s} | {f:18s} | {mtr.sum():6d} | {mte.sum():5d} | {med:.4f} | {frac:.2f} | {r10:.4f} | {sup}', flush=True)
    json.dump(res, open(a.out, 'w'), indent=1)
    print(f'{a.out}: {len(res)} cells; out of support: {sum(1 for v in res.values() if v["support"] == "OUT")}')

if __name__ == '__main__':
    main()
