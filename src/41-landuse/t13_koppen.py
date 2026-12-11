"""t13_koppen.py -- T13 of the 41-landuse blueprint: the meaning of the second layer, metric M3 of the frozen protocol (E4).
Per WorldCover class and held-out continent (the leave-one-continent-out folds of T11, S1), the sector of every held-out node under
the training-fold frame (frames_<continent>.npz of T11: the phase sector where the fold declares the class level a ring, the
k-means fallback index otherwise, refitted here with seed 13 on the training nodes since T11 stored no centres), against the
Koeppen-Geiger class of the node (Beck et al. 2018, 1 km, 30 classes; external_offline.npz of T29):
  M3 = I(sector; Koeppen) / H(Koeppen | class) on the held-out nodes; pass >= 0.6 for tree, grass, crop, bare;
  every populated sector (>= 40 nodes) has a dominant Koeppen group (A, B, C, D, E) with share >= 0.5;
  null: the sectors permuted within the class (1,000 draws), the 99th percentile reported;
  baseline: k-means with twelve clusters on the same training nodes, parity = the ring reaches 0.9 of the baseline;
  adjacency (ring cells only): sector pairs whose dominant groups are climatically adjacent (A-C, C-D, D-E, B-C) sit at a
  smaller sector distance than non-adjacent pairs (one-sided Mann-Whitney, p < 0.01); distance cyclic on a circle, interval on an arc.
Out-of-support cells (M15 < 0.10, coverage_global.json) are reported and count as neither pass nor failure (deviation D-7).
The headline per class is the pooled leave-one-out statistic over the within-support continents (every node read by the frame that
did not see its continent); the per-continent cells are the detail.  Also, for decision D5, the sector -> Koeppen-group table on the
census frame of record (sector_frames_global.npz of T12), report-only.  Chart-grade [approx]; seed 13; deterministic.
Usage: python3 t13_koppen.py <nodes_global.npz> <external_offline.npz> <t11 frames dir> <t11_results.json> <coverage_global.json> <sector_frames_global.npz> [outdir]"""
import numpy as np, json, sys, os, time
from scipy.stats import mannwhitneyu
from sklearn.cluster import KMeans
from class_frames import continent, names, MIN_TRAIN, MIN_SECTOR, SEED, B2

CONTS = ['Africa', 'Asia', 'Europe', 'North America', 'Oceania', 'South America']
THRESH = (10, 30, 40, 60); GROUP = np.array([-1] + [0]*3 + [1]*4 + [2]*9 + [3]*12 + [4]*2)   # Koeppen class 1-30 -> group A B C D E
GNAME = 'ABCDE'; ADJ = {(0, 2), (2, 3), (3, 4), (1, 2)}

def grid_key(lon, lat): return np.round((lon - 0.1) / 0.2).astype(np.int64) * 100000 + np.round((lat - 0.1) / 0.2).astype(np.int64)

def entropy(c):
    p = c[c > 0] / c.sum(); return float(-(p * np.log2(p)).sum())

def mi_ratio(sec, kop):
    """I(sector; Koeppen) / H(Koeppen) on the given nodes, by the joint contingency table."""
    s = np.unique(sec, return_inverse=True)[1]; k = np.unique(kop, return_inverse=True)[1]
    J = np.zeros((s.max() + 1, k.max() + 1)); np.add.at(J, (s, k), 1)
    Hs = entropy(J.sum(1)); Hk = entropy(J.sum(0)); Hj = entropy(J.ravel())
    return (Hs + Hk - Hj) / Hk if Hk > 0 else float('nan'), Hk

def dominance(sec, kop, B=B2):
    out = []
    for j in range(B):
        m = sec == j
        if m.sum() >= MIN_SECTOR:
            g = GROUP[kop[m]]; cnt = np.bincount(g, minlength=5); out.append((j, int(m.sum()), int(cnt.argmax()), float(cnt.max() / cnt.sum())))
    return out

def adjacency(dom, arc, B=B2):
    d_adj, d_non = [], []
    for a in range(len(dom)):
        for b in range(a + 1, len(dom)):
            (i, _, gi, _), (j, _, gj, _) = dom[a], dom[b]
            if gi == gj: continue
            d = abs(i - j); d = d if arc else min(d, B - d)
            (d_adj if (min(gi, gj), max(gi, gj)) in ADJ else d_non).append(d)
    if len(d_adj) >= 3 and len(d_non) >= 3:
        return dict(n_adj=len(d_adj), n_non=len(d_non), mean_adj=float(np.mean(d_adj)), mean_non=float(np.mean(d_non)), p=float(mannwhitneyu(d_adj, d_non, alternative='less').pvalue))
    return dict(n_adj=len(d_adj), n_non=len(d_non), p=None)

def sectors_from_frame(fr, X, ring, km):
    R = X - fr['mu']
    if ring:
        Z = R @ fr['comp'].T; th = np.arctan2(Z[:, 1], Z[:, 0]); return np.floor(((th - fr['origin']) % (2*np.pi)) / (2*np.pi) * B2).astype(int)
    return km.predict(R)

def run(nodes_path, ext_path, frames_dir, t11_json, cov_json, design_npz, outdir='t13_global'):
    t0 = time.time(); os.makedirs(outdir, exist_ok=True); rs = np.random.RandomState(SEED)
    d = np.load(nodes_path, allow_pickle=True); X = (d['X'] / np.linalg.norm(d['X'], axis=1, keepdims=True)).astype(np.float32); y = d['y'].astype(int); lon = d['lon']; lat = d['lat']
    e = np.load(ext_path); kmap = dict(zip(grid_key(e['lon'], e['lat']).tolist(), e['koppen'].astype(int).tolist()))
    kop = np.array([kmap.get(k, -1) for k in grid_key(lon, lat).tolist()]); ok = kop > 0
    cont = continent(lon, lat); t11 = json.load(open(t11_json)); cov = json.load(open(cov_json))
    print(f'nodes {len(X)}; with a Koeppen class {int(ok.sum())}; Koeppen group shares ' + ', '.join(f'{GNAME[g]} {(GROUP[kop[ok]] == g).mean():.3f}' for g in range(5)))
    res = {'cells': {}, 'pooled': {}, 'design': {}}
    # --- the fold cells
    print('\nclass     held-out        n_te   ring | M3 ratio  null99  baseline  parity | sectors dominant>=0.5 | adjacency p | support | verdict')
    pooled = {}
    for cls in np.unique(y):
        if names[cls] == 'mangrove': continue
        for c in CONTS:
            key = f'{names[cls]}|{c}'
            if key not in cov: continue
            fpath = os.path.join(frames_dir, f'frames_{c.replace(" ", "_")}.npz'); F = np.load(fpath, allow_pickle=True)
            if f'mu_{cls}' not in F.files: continue
            fr = dict(mu=F[f'mu_{cls}'], comp=F[f'comp_{cls}'], origin=float(F[f'meta_{cls}'][2])); ring = bool(F[f'meta_{cls}'][0]); arc = bool(F[f'meta_{cls}'][1])
            mtr = (cont != c) & (y == cls); mte = (cont == c) & (y == cls) & ok
            if mte.sum() < 100: continue
            sub = rs.choice(np.flatnonzero(mtr), min(8000, int(mtr.sum())), replace=False)
            km = KMeans(n_clusters=B2, n_init=2, random_state=SEED).fit(X[sub] - fr['mu'])
            sec = sectors_from_frame(fr, X[mte], ring, km); base = km.predict(X[mte] - fr['mu']); kk = kop[mte]
            ratio, Hk = mi_ratio(sec, kk); bratio, _ = mi_ratio(base, kk)
            null = np.array([mi_ratio(rs.permutation(sec), kk)[0] for _ in range(1000)]); n99 = float(np.percentile(null, 99))
            dom = dominance(sec, kk); n_dom = sum(1 for _, _, _, s in dom if s >= 0.5); adj = adjacency(dom, arc) if ring else dict(p=None, n_adj=0, n_non=0)
            sup = cov[key]['support']; parity = (ratio >= 0.9 * bratio) if ring else None
            if cls in THRESH and sup == 'in':
                verdict = 'PASS' if (ratio >= 0.6 and n_dom == len(dom) and len(dom) > 0) else 'FAIL'
            elif sup != 'in': verdict = 'out of support'
            else: verdict = 'reported'
            res['cells'][key] = dict(n_test=int(mte.sum()), ring=ring, arc=arc, ratio=float(ratio), H_koppen=Hk, null99=n99, baseline=float(bratio), parity=parity, sectors=len(dom), dominant=n_dom,
                                     dominance=[(j, n, GNAME[g], round(s, 3)) for j, n, g, s in dom], adjacency=adj, support=sup, verdict=verdict)
            pooled.setdefault(cls, []).append((sec, kk, base, sup))
            ap = f"{adj['p']:.3f}" if adj.get('p') is not None else '  -  '
            print(f"{names[cls]:9s} {c:14s} {int(mte.sum()):6d}  {str(ring)[0]}    | {ratio:.3f}    {n99:.3f}   {bratio:.3f}    {'-' if parity is None else str(parity)[0]:>3s}   | {len(dom):2d}      {n_dom:2d}           | {ap}       | {sup:3s}     | {verdict}", flush=True)
    # --- pooled leave-one-out per class, within support
    print('\nclass     | pooled within support: n  ratio  null99 baseline | all continents: n  ratio | verdict')
    for cls, parts in pooled.items():
        ins = [p for p in parts if p[3] == 'in']
        out = {}
        for tag, ps in (('in', ins), ('all', parts)):
            if not ps: continue
            sec = np.concatenate([p[0] + 100 * i for i, p in enumerate(ps)]); kk = np.concatenate([p[1] for p in ps]); base = np.concatenate([p[2] + 100 * i for i, p in enumerate(ps)])
            r, Hk = mi_ratio(sec, kk); br, _ = mi_ratio(base, kk)
            null = np.array([mi_ratio(rs.permutation(sec), kk)[0] for _ in range(300)]) if tag == 'in' else None
            out[tag] = dict(n=int(len(kk)), ratio=float(r), baseline=float(br), null99=float(np.percentile(null, 99)) if null is not None else None, continents=len(ps))
        v = ''
        if cls in THRESH:
            cells = [res['cells'][f'{names[cls]}|{c}'] for c in CONTS if f'{names[cls]}|{c}' in res['cells'] and res['cells'][f'{names[cls]}|{c}']['support'] == 'in']
            v = 'PASS' if ('in' in out and out['in']['ratio'] >= 0.6 and all(cc['dominant'] == cc['sectors'] for cc in cells)) else 'FAIL'
        res['pooled'][int(cls)] = dict(out, verdict=v)
        i_ = out.get('in'); a_ = out.get('all')
        print(f"{names[cls]:9s} | {i_['n'] if i_ else 0:7d}  {i_['ratio'] if i_ else float('nan'):.3f}  {i_['null99'] if i_ else float('nan'):.3f}  {i_['baseline'] if i_ else float('nan'):.3f}   | {a_['n']:7d}  {a_['ratio']:.3f} | {v}", flush=True)
    # --- the design frame: sector -> Koeppen group table (for D5)
    D = np.load(design_npz); print('\ndesign frame (census frame of record): sector -> dominant Koeppen group and share, per class')
    for cls in np.unique(y):
        if f'mu_{cls}' not in D.files: continue
        meta = D[f'meta_{cls}']; ring = bool(meta[0]); arc = bool(meta[1]); m = (y == cls) & ok
        fr = dict(mu=D[f'mu_{cls}'], comp=D[f'comp_{cls}'], origin=float(meta[2]))
        if ring: sec = sectors_from_frame(fr, X[m], True, None)
        else:
            C = D[f'km2_{cls}']; R = X[m] - fr['mu']; sec = np.argmin(((R[:, None, :] - C[None, :, :])**2).sum(-1), axis=1) if len(C) else np.zeros(int(m.sum()), int)
        dom = dominance(sec, kop[m]); ratio, _ = mi_ratio(sec, kop[m])
        # full group composition per sector
        comp = []
        for j in range(B2):
            mm = sec == j; cnt = np.bincount(GROUP[kop[m][mm]], minlength=5) if mm.sum() else np.zeros(5, int); comp.append(cnt.tolist())
        res['design'][int(cls)] = dict(ring=ring, arc=arc, ratio=float(ratio), dominance=[(j, n, GNAME[g], round(s, 3)) for j, n, g, s in dom], composition=comp)
        print(f"{names[cls]:9s} {'ring' if ring else 'unordered':9s} {'arc' if arc else 'circle':6s} ratio {ratio:.3f} | " + ' '.join(f'{j}:{GNAME[g]}{s:.2f}' for j, n, g, s in dom))
    json.dump(res, open(os.path.join(outdir, 't13_results.json'), 'w'), indent=1, default=str)
    print(f'[{time.time()-t0:.0f} s] written {outdir}/t13_results.json')

if __name__ == '__main__':
    a = sys.argv[1:]; run(*a[:6], a[6] if len(a) > 6 else 't13_global')
