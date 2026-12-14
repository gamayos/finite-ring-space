"""radix_eval.py -- evaluation of the author's proposal of 11 December 2026, 16:49: a decimal register (ten classes at the top, ten
sectors at every ring level, a ten-symbol tail) against the register of record (eleven classes, twelve sectors, a 32-symbol tail).
On the census nodes with the frames of record (sectors re-cut at B sectors from the same origin; the fallback codebooks and the tail
refitted at K symbols), 70/30 random split (seed 13):
  (a) states occupied; (b) reconstruction rmse of the 64-D vector from the prefix at each level (cell means on the training split,
  evaluated on the test split; an unseen cell falls back to its shorter prefix); (c) the share of a test node's ten 64-D nearest
  neighbours (among test nodes) sharing its prefix; (d) the climate regime from (class, L2), leave-one-continent-out under the fold
  frames, in-support cells (the F2 statistic of T28), at B = 10 and 12.
Chart-grade [approx]. Usage: python3 radix_eval.py (paths as in t28_applications.py)."""
import json, time, sys
import numpy as np
from sklearn.cluster import KMeans
from sklearn.neighbors import NearestNeighbors
import t30_external as T
from t30_external import NAMES, CONTS, record_frames, fold_frames, continent, key, SEED, MIN
from t28_applications import GROUP, grid_key

t0 = time.time(); rs = np.random.RandomState(SEED)
N = np.load('../t11/nodes_global.npz'); X = N['X'].astype(np.float32); y = N['y']; lon = N['lon']; lat = N['lat']; n = len(y)
E = np.load('../t30/external_table.npz'); ekey = key(E['lon'], E['lat']); order = np.argsort(ekey); pos = np.searchsorted(ekey[order], key(lon, lat)); ix = order[np.clip(pos, 0, len(order)-1)]
kop = E['koppen'][ix].astype(int)
Rg = np.load('../t30/register_global.npz'); rkey = grid_key(Rg['lon'], Rg['lat']); ro = np.argsort(rkey); rp = np.searchsorted(rkey[ro], grid_key(lon, lat)); rix = ro[np.clip(rp, 0, len(ro)-1)]; has = rkey[rix] == grid_key(lon, lat)
Drec = np.full((n, 4), -1, int); Drec[has] = Rg['digits'][rix[has]]
cont = continent(lon, lat); support = {k: v['support'] for k, v in json.load(open('../t13/t13_global/t13_results.json'))['cells'].items()}
print(f'nodes {n}, with a register of record {has.sum()} (the {(~has).sum()} without: label 95, mangroves, no frame)  [{time.time()-t0:.0f} s]', flush=True)
CLS = sorted(NAMES)

def digits_at(B, K):
    """the register at B sectors per ring level and a K-symbol tail, from the frames of record; class index as in the record."""
    T.B2 = B; T.B3 = B
    rec = record_frames('../t30/sector_frames_global.npz')
    D = np.full((n, 4), -1, int)
    for cls in CLS:
        fr = rec.get(cls); m = y == cls
        if fr is None or m.sum() < MIN: continue
        fr.km2 = None; fr.km3 = None; fr.fit_fallbacks(X[m], np.random.RandomState(SEED))
        L2, L3, _ = fr.encode(X[m])
        R = X[m] - fr.mu; Z = R @ fr.comp.T; R2 = R - Z @ fr.comp; Z2 = R2 @ fr.comp2.T; R3 = R2 - Z2 @ fr.comp2
        sub = rs.choice(len(R3), min(len(R3), 8000), replace=False)
        km = KMeans(K, n_init=2, random_state=SEED).fit(R3[sub]); t = km.predict(R3)
        D[m] = np.stack([np.full(m.sum(), CLS.index(cls)), L2, L3, t], 1)
    return D

def evaluate(D, name, radix):
    ok = D[:, 0] >= 0; idx = np.flatnonzero(ok); m = len(idx)
    perm = rs.permutation(m); tr = idx[perm[: int(0.7 * m)]]; te = idx[perm[int(0.7 * m):]]
    out = dict(radix=radix, nodes=int(m), states=int(len(np.unique((D[idx] * np.array([radix[1]*radix[2]*radix[3], radix[2]*radix[3], radix[3], 1])).sum(1)))),
               capacity=int(np.prod(radix)), bits=round(float(np.log2(np.prod(radix))), 2), levels=[])
    Xte = X[te]; Xn = Xte / np.linalg.norm(Xte, axis=1, keepdims=True); probe = rs.choice(len(te), 4000, replace=False)
    NB = NearestNeighbors(n_neighbors=11, metric='cosine', algorithm='brute').fit(Xn).kneighbors(Xn[probe])[1][:, 1:]
    pred = np.tile(X[tr].mean(0), (len(te), 1));
    for lev in range(1, 5):
        mult = np.array([int(np.prod(radix[j+1:lev])) for j in range(lev)], dtype=np.int64)
        pid_tr = (D[tr, :lev] * mult).sum(1); pid_te = (D[te, :lev] * mult).sum(1)
        u, inv = np.unique(pid_tr, return_inverse=True); S = np.zeros((len(u), 64), np.float64); np.add.at(S, inv, X[tr]); C = S / np.bincount(inv)[:, None]
        p = np.searchsorted(u, pid_te); p = np.clip(p, 0, len(u)-1); seen = u[p] == pid_te
        pred = np.where(seen[:, None], C[p], pred)          # an unseen cell keeps the shorter prefix's mean
        rmse = float(np.sqrt(((pred - Xte) ** 2).sum(1).mean()))
        rec10 = float((pid_te[NB] == pid_te[probe][:, None]).mean())
        out['levels'].append(dict(level=lev, bits=round(float(np.log2(np.prod(radix[:lev]))), 2), prefixes=int(len(u)), rmse=round(rmse, 4), neighbours_in_prefix=round(rec10, 3), unseen_share=round(float((~seen).mean()), 4)))
        print(f'  {name:28s} level {lev} ({np.log2(np.prod(radix[:lev])):4.1f} bits, {len(u):6d} prefixes): rmse {rmse:.4f}  neighbours in prefix {rec10:.3f}  unseen {(~seen).mean():.4f}', flush=True)
    print(f'  {name:28s} states occupied {out["states"]} of {out["capacity"]}  [{time.time()-t0:.0f} s]', flush=True)
    return out

def regime(B):
    """the F2 statistic at B sectors: leave-one-continent-out, the sector -> Koeppen group table on the training continents."""
    T.B2 = B; T.B3 = B
    folds = {c: fold_frames(f'../t11/t11_global/frames_{c.replace(" ", "_")}.npz') for c in CONTS}
    okk = (kop > 0) & (GROUP[np.clip(kop, 0, 30)] >= 0); res = {}
    for cls in CLS:
        name = NAMES[cls]
        for c in CONTS:
            fr = folds[c].get(cls)
            if fr is None or support.get(f'{name}|{c}') != 'in': continue
            te = (y == cls) & (cont == c) & okk; trm = (y == cls) & (cont != c) & (cont != 'Antarctica') & okk
            if te.sum() < MIN or trm.sum() < 400: continue
            fr.km2 = None; fr.km3 = None; fr.fit_fallbacks(X[trm], np.random.RandomState(SEED))
            L2tr = fr.encode(X[trm])[0]; L2te = fr.encode(X[te])[0]; gtr = GROUP[kop[trm]]; gte = GROUP[kop[te]]
            base = np.bincount(gtr, minlength=5).argmax(); table = np.full(B, base)
            for s in range(B):
                mm = L2tr == s
                if mm.sum() >= MIN: table[s] = np.bincount(gtr[mm], minlength=5).argmax()
            res[f'{name}|{c}'] = dict(n=int(te.sum()), acc=round(float((table[L2te] == gte).mean()), 3), acc_class=round(float((gte == base).mean()), 3))
    return res

if __name__ == '__main__':
    results = {}
    for B, K, name in ((12, 32, 'record (11, 12, 12, 32)'), (10, 10, 'decimal (10, 10, 10, 10)'), (10, 32, 'decimal rings, 32 tail')):
        D = digits_at(B, K); results[name] = evaluate(D, name, (len(CLS), B, B, K))
    print('\nclimate regime from (class, L2), in-support cells, leave-one-continent-out:', flush=True)
    r12 = regime(12); r10 = regime(10)
    better = sum(r10[k]['acc'] > r12[k]['acc'] for k in r12); same = sum(r10[k]['acc'] == r12[k]['acc'] for k in r12)
    w = np.array([r12[k]['n'] for k in r12]); a12 = np.average([r12[k]['acc'] for k in r12], weights=w); a10 = np.average([r10[k]['acc'] for k in r12], weights=w)
    for k in r12: print(f'  {k:24s} n={r12[k]["n"]:6d}  B=12 {r12[k]["acc"]:.3f}  B=10 {r10[k]["acc"]:.3f}  class-only {r12[k]["acc_class"]:.3f}')
    print(f'  {len(r12)} cells: B=10 better in {better}, equal in {same}; node-weighted accuracy B=12 {a12:.3f}, B=10 {a10:.3f}')
    results['regime'] = dict(cells=len(r12), b10_better=int(better), equal=int(same), acc12=round(float(a12), 4), acc10=round(float(a10), 4), per_cell={k: dict(b12=r12[k]['acc'], b10=r10[k]['acc'], n=r12[k]['n']) for k in r12})
    json.dump(results, open('radix_eval.json', 'w'), indent=1); print(f'written radix_eval.json  [{time.time()-t0:.0f} s]')
