#!/usr/bin/env python3
"""register_external.py -- T37-C3 of the 41-landuse blueprint (12 December 2026; protocol deviation D-10): the external checks of the
register's levels (M4-M8, M14's k-means tree) and the rungs of the ladder against every external layer.
Populations: S1, each held-out continent under its fold's tower (register_folds.py); S2, the test regions under the frames of record
(register_fit.py; held out from their fit). The baseline (M14): a label-free k-means tree with the register's branching (sixteen cells
at depth 1, sixteen within each cell below; a cell under 400 nodes takes the level's shared k-means), fitted on the same training nodes.
  M4  within Europe (the S1 Europe fold; the Poland box under the record): NMI(prefix at depth d; CORINE level k), d = 2, 3, 4 and
      k = 1, 2, 3, against the tree at equal branching; pass: parity (0.9) at every (d, k); adjacency on the ring L2 prefixes among the
      nodes WorldCover calls tree (CORINE 3.1.x) and crop (2.x.x): level-3 classes sharing a level-2 parent at smaller sector distance.
  M5  the nodes WorldCover calls crop in the Central Valley box (S2) and in the conterminous US (in sample): AMI and majority purity of
      the prefix at depth 2, 3, 4 against the CDL crop groups (t30_external's table), parity with the tree; adjacency: crops of one
      group at smaller sector distance within a ring prefix. LUCAS: 48 matches within 100 m, as before (T17).
  M6  canopy height (GLAD 2020) on the nodes WorldCover calls tree: R^2 of the prefix means at depth 2, 3, 4, per held-out continent and
      on the Mato Grosso box; the tree beside. M7 water seasonality (JRC, permanent >= 10 months) on the water nodes: AUC of the per-cell
      permanence rate. M8 GHSL residential / non-residential and height classes on the built nodes: AMI. All report-only.
  The rungs: leave-one-continent-out majority prediction of every external layer (Koeppen groups and classes, the RESOLVE biome and
      ecoregion, WorldCover, Dynamic World, CORINE levels 1 and 3, the CDL groups, the canopy-height classes) from the prefix at depth
      1-4, the table fitted on the training continents' nodes under the fold's tower; held-out accuracy against the held-out majority.
Usage: python3 register_external.py <nodes_global.npz> <external_table.npz> <external_resolve.npz> <folds dir> <register_nodes.npz> <register_frames stem> <outdir>
[APPROX] (float32, seed 13); deterministic."""
import sys, os, json, time, numpy as np
from sklearn.cluster import KMeans
from sklearn.metrics import normalized_mutual_info_score as NMI, adjusted_mutual_info_score as AMI, roc_auc_score
from scipy.stats import mannwhitneyu
from register import load_model, encode, prefix_ids, prefix_of, unit, B1, B, HEMI
from class_frames import continent, SEED, MIN_TRAIN, MIN_SECTOR
from sectors import in_regions, REGIONS
from t30_external import CORINE, CDL, GROUPS, purity, r2_means
CONTINENTS = ('North America', 'South America', 'Europe', 'Africa', 'Asia', 'Oceania'); PARITY = 0.9
t0 = time.time()
def log(*a): print(f'[{time.time()-t0:6.0f} s]', *a, flush=True)
def nidx(lon, lat): return np.round((np.asarray(lon) - 0.1) / 0.2).astype(np.int64) * 100000 + np.round((np.asarray(lat) - 0.1) / 0.2).astype(np.int64)

class KTree:
    """the label-free k-means tree with the register's branching: 16 cells at depth 1 (the hemisphere and biome states), 16 within each
    cell below; a cell with fewer than 400 training nodes takes the level's shared k-means; codes per depth as prefix ids."""
    def __init__(self, Xtr, rs, depth=4):
        self.depth = depth; self.models = {}; self.shared = {}; n = len(Xtr); ids = np.zeros(n, np.int64)
        for level in range(1, depth + 1):
            new = np.zeros(n, np.int64); small = np.zeros(n, bool)
            for c in np.unique(ids):
                m = ids == c
                if m.sum() >= MIN_TRAIN:
                    sub = np.flatnonzero(m); sub = rs.choice(sub, min(len(sub), 8000), replace=False)
                    km = KMeans(n_clusters=16, n_init=2, random_state=SEED).fit(Xtr[sub]); self.models[(level, int(c))] = km.cluster_centers_.astype(np.float32)
                    new[m] = ids[m] * 16 + self.predict_one(self.models[(level, int(c))], Xtr[m])
                else: small |= m
            if small.any():
                sub = np.flatnonzero(small); sub = rs.choice(sub, min(len(sub), 20000), replace=False)
                self.shared[level] = KMeans(n_clusters=16, n_init=2, random_state=SEED).fit(Xtr[sub]).cluster_centers_.astype(np.float32)
                new[small] = ids[small] * 16 + self.predict_one(self.shared[level], Xtr[small])
            ids = new
    @staticmethod
    def predict_one(C, A):
        out = np.empty(len(A), int)
        for a in range(0, len(A), 20000): out[a:a + 20000] = (((A[a:a + 20000, None, :] - C[None]) ** 2).sum(-1)).argmin(1)
        return out
    def codes(self, A):
        """the code at every depth (n x depth), as prefix ids."""
        n = len(A); ids = np.zeros(n, np.int64); out = np.zeros((n, self.depth), np.int64)
        for level in range(1, self.depth + 1):
            new = np.zeros(n, np.int64); done = np.zeros(n, bool)
            for c in np.unique(ids):
                C = self.models.get((level, int(c)))
                if C is None: continue
                m = ids == c; new[m] = ids[m] * 16 + self.predict_one(C, A[m]); done |= m
            if (~done).any():
                C = self.shared.get(level); new[~done] = ids[~done] * 16 + (self.predict_one(C, A[~done]) if C is not None else 0)
            ids = new; out[:, level - 1] = ids
        return out

def adjacency_by_parent(digit, lab, parent_of, arc, nsec, min_n=MIN_SECTOR):
    """classes (>= min_n nodes) placed at the circular mean of their sector index; pairs sharing a parent against pairs with different
    parents, the distance in sectors; one-sided Mann-Whitney (same-parent smaller)."""
    cls = [c for c in np.unique(lab) if (lab == c).sum() >= min_n]
    pos = {c: np.angle(np.mean(np.exp(2j * np.pi * digit[lab == c] / nsec))) % (2 * np.pi) for c in cls}
    same, diff = [], []
    for i, a in enumerate(cls):
        for b in cls[i + 1:]:
            d = abs(pos[a] - pos[b]); d = (d if arc else min(d, 2 * np.pi - d)) / (2 * np.pi) * nsec
            (same if parent_of(a) == parent_of(b) else diff).append(d)
    out = dict(classes=[int(c) for c in cls], n_same=len(same), n_diff=len(diff), mean_same=float(np.mean(same)) if same else None, mean_diff=float(np.mean(diff)) if diff else None)
    if len(same) >= 2 and len(diff) >= 2: out['p'] = float(mannwhitneyu(same, diff, alternative='less').pvalue)
    return out

def main():
    nodes, ext_path, res_path, folds, reg_path, frames_stem, outdir = sys.argv[1:8]; os.makedirs(outdir, exist_ok=True); rs = np.random.RandomState(SEED)
    d = np.load(nodes); X = unit(d['X'].astype(np.float32)); y = np.where(d['y'] == 95, 90, d['y']).astype(int); lon = d['lon']; lat = d['lat']; n = len(X)
    held, _ = in_regions(lon, lat); pool = ~held; cont = continent(lon, lat)
    E = np.load(ext_path); pos = {int(v): i for i, v in enumerate(nidx(E['lon'], E['lat']))}; ie = np.array([pos.get(int(v), -1) for v in nidx(lon, lat)]); has = ie >= 0
    def col(name, default=-1, dtype=int):
        out = np.full(n, default, dtype); out[has] = E[name][ie[has]]; return out
    kop = col('koppen'); cor = col('corine'); cdl = col('cdl'); gsw = col('gsw'); ghsl = col('ghsl'); height = col('height', -1.0, float); dw = col('dw2023'); cv18 = col('cv18')
    Rb = np.load(res_path); bio = np.full(n, -1); bio[has] = Rb['biome'][ie[has]]; eco = np.full(n, -1); eco[has] = Rb['ecoregion'][ie[has]]
    kop5 = np.where(kop < 1, -1, np.where(kop <= 3, 0, np.where(kop <= 7, 1, np.where(kop <= 16, 2, np.where(kop <= 28, 3, 4)))))
    hcls = np.where(height < 0, -1, np.digitize(height, [1, 5, 10, 20, 30])); cdlg = np.array([GROUPS.index(CDL[int(c)]) if c >= 0 and int(c) in CDL else -1 for c in cdl])
    cor1 = np.where(cor < 0, -1, cor // 100); cor2 = np.where(cor < 0, -1, cor // 10)
    layers = {'koppen_group': kop5, 'koppen_class': kop, 'resolve_biome': bio, 'resolve_ecoregion': eco, 'worldcover': y, 'dynamic_world': dw, 'corine_L1': cor1, 'corine_L3': cor, 'cdl_group': cdlg, 'height_class': hcls}
    rec = np.load(reg_path); dg_rec = rec['digits'].astype(int); h_rec = rec['hemi'].astype(int); model_rec = load_model(frames_stem)
    pre_rec = {k: prefix_ids(h_rec, dg_rec, k) for k in range(1, 5)}
    log(f'nodes {n}; layers at: ' + ', '.join(f'{k} {np.sum(v >= 0)}' for k, v in layers.items()))
    res = {}
    # ------------------------------------------------------------ the tree on the pool (the baseline of the S2 and in-sample readings)
    tree_pool = KTree(X[pool], rs); codes_pool = tree_pool.codes(X); log('k-means tree on the pool fitted')
    # ------------------------------------------------------------ S1: per fold, the rungs, M4 (Europe), M6-M8 on held-out continents
    rungs = {}; m6 = {}; m7 = {}; m8 = {}
    for f in CONTINENTS:
        tag = f.replace(' ', '_'); fp = os.path.join(folds, f'fold_{tag}'); model = load_model(fp + '_frames'); F = np.load(fp + '.npz'); ite = F['idx']; dg_te = F['digits'].astype(int); h_te = F['hemi'].astype(int)
        tr = pool & (cont != f) & (cont != 'Antarctica'); itr = np.flatnonzero(tr); h_tr, dg_tr, _ = encode(model, X[itr])
        pre_tr = {k: prefix_ids(h_tr, dg_tr, k) for k in range(1, 5)}; pre_te = {k: prefix_ids(h_te, dg_te, k) for k in range(1, 5)}
        tree = KTree(X[itr], rs); ct_tr = tree.codes(X[itr]); ct_te = tree.codes(X[ite])
        log(f'fold {f}: encoded and the tree fitted')
        for name, lay in layers.items():
            ltr = lay[itr]; lte = lay[ite]; oktr = ltr >= 0; okte = lte >= 0
            if okte.sum() < MIN_TRAIN or oktr.sum() < MIN_TRAIN: continue
            vals, cnt = np.unique(lte[okte], return_counts=True); chance = float(cnt.max() / cnt.sum()); row = dict(n=int(okte.sum()), chance=chance, register={}, tree={})
            for k in range(1, 5):
                for which, (ptr, pte) in (('register', (pre_tr[k], pre_te[k])), ('tree', (ct_tr[:, k - 1], ct_te[:, k - 1]))):
                    table = {}
                    for c in np.unique(ptr[oktr]):
                        m = oktr & (ptr == c); u, cc = np.unique(ltr[m], return_counts=True); table[int(c)] = int(u[cc.argmax()])
                    utr, ctr = np.unique(ltr[oktr], return_counts=True); fallback = int(utr[ctr.argmax()])
                    pred = np.array([table.get(int(c), fallback) for c in pte[okte]])
                    row[which][f'depth_{k}'] = dict(accuracy=float(np.mean(pred == lte[okte])), ami=float(AMI(lte[okte], pte[okte])))
            rungs[f'{f}|{name}'] = row
        # M4 on the Europe fold
        if f == 'Europe':
            ok = cor[ite] >= 0; m4 = dict(n=int(ok.sum()), cells={})
            for k, lab in ((1, cor1), (2, cor2), (3, cor)):
                for dd in (2, 3, 4):
                    a = float(NMI(lab[ite][ok], pre_te[dd][ok])); b = float(NMI(lab[ite][ok], ct_te[ok, dd - 1])); m4['cells'][f'd{dd}|L{k}'] = dict(register=a, tree=b, parity=bool(a >= PARITY * b))
            m4['pass_parity'] = bool(all(v['parity'] for v in m4['cells'].values()))
            adj = {}
            for cls, prefix_test in ((10, lambda c: c // 10 == 31), (40, lambda c: c // 100 == 2)):
                mm = ok & (y[ite] == cls); labs = cor[ite][mm]; keep = np.array([prefix_test(c) for c in labs]); digit = dg_te[mm, 1]; ids1 = pre_te[1][mm]; rows = []
                for c, fr in [(c, fr) for (l, c), fr in model['frames'].items() if l == 2 and fr['ring']]:
                    sel = (ids1 == c) & keep
                    if sel.sum() >= 2 * MIN_SECTOR: rows.append(dict(prefix=int(c), n=int(sel.sum()), **adjacency_by_parent(digit[sel], labs[sel], lambda v: v // 10, fr['arc'], B)))
                adj[{10: 'tree 3.1.x', 40: 'crop 2.x.x'}[cls]] = rows
            m4['adjacency_S1'] = adj; res['M4_S1_Europe'] = m4
            log(f"M4 (Europe fold): parity {m4['pass_parity']}; " + ' '.join(f"{k} {v['register']:.3f}/{v['tree']:.3f}" for k, v in m4['cells'].items()))
        # M6-M8 on the held-out continent
        for name, (cls, lay, store, kind) in {'M6': (10, height, m6, 'r2'), 'M7': (80, gsw, m7, 'auc'), 'M8': (50, ghsl, m8, 'ami')}.items():
            mm = (y[ite] == cls) & (lay[ite] >= (1 if name == 'M8' else 0))
            if mm.sum() < MIN_TRAIN: continue
            row = dict(n=int(mm.sum()))
            for dd in (2, 3, 4):
                for which, code in (('register', pre_te[dd][mm]), ('tree', ct_te[mm, dd - 1])):
                    if kind == 'r2': row[f'{which}_d{dd}'] = r2_means(code, lay[ite][mm])
                    elif kind == 'auc':
                        perm = (lay[ite][mm] >= 10).astype(int); rate = {c: perm[code == c].mean() for c in np.unique(code)}; score = np.array([rate[c] for c in code])
                        row[f'{which}_d{dd}'] = float(roc_auc_score(perm, score)) if 0 < perm.mean() < 1 else None
                    else:
                        g = lay[ite][mm]; row[f'{which}_d{dd}'] = dict(res_vs_nonres=float(AMI((g >= 21).astype(int), code)), height_class=float(AMI(g % 10, code)))
            store[f] = row
    res['rungs'] = rungs; res['M6'] = m6; res['M7'] = m7; res['M8'] = m8
    # ------------------------------------------------------------ S2 and in sample under the record
    reg = {}
    for name, (x0, x1, y0, y1) in REGIONS.items(): reg[name] = (lon >= x0) & (lon <= x1) & (lat >= y0) & (lat <= y1)
    # M4 S2: the Poland box
    ok = reg['Poland'] & (cor >= 0); m4 = dict(n=int(ok.sum()), cells={})
    for k, lab in ((1, cor1), (2, cor2), (3, cor)):
        for dd in (2, 3, 4):
            a = float(NMI(lab[ok], pre_rec[dd][ok])); b = float(NMI(lab[ok], codes_pool[ok, dd - 1])); m4['cells'][f'd{dd}|L{k}'] = dict(register=a, tree=b, parity=bool(a >= PARITY * b))
    m4['pass_parity'] = bool(all(v['parity'] for v in m4['cells'].values())); res['M4_S2_Poland'] = m4
    # M5: the Central Valley box and the conterminous US in sample
    m5 = {}
    for name, mask in (('S2 Central Valley', reg['Central Valley'] & (cv18 == 1)), ('in sample US', cdl >= 0)):
        mm = mask & (y == 40) & (cdlg >= 0)
        if mm.sum() < MIN_SECTOR: m5[name] = dict(n=int(mm.sum())); continue
        row = dict(n=int(mm.sum()))
        for dd in (2, 3, 4):
            a, b = pre_rec[dd][mm], codes_pool[mm, dd - 1]
            row[f'd{dd}'] = dict(register_ami=float(AMI(cdlg[mm], a)), tree_ami=float(AMI(cdlg[mm], b)), register_purity=float(purity(a, cdlg[mm])), tree_purity=float(purity(b, cdlg[mm])),
                                 null99=float(np.percentile([AMI(cdlg[mm], rs.permutation(a)) for _ in range(200)], 99)), parity=bool(AMI(cdlg[mm], a) >= PARITY * AMI(cdlg[mm], b)))
        adj = []
        for c, fr in [(c, fr) for (l, c), fr in model_rec['frames'].items() if l == 2 and fr['ring']]:
            sel = mm & (pre_rec[1] == c)
            if sel.sum() >= 2 * MIN_SECTOR: adj.append(dict(prefix=int(c), n=int(sel.sum()), **adjacency_by_parent(dg_rec[sel, 1], cdl[sel], lambda v: CDL.get(int(v)), fr['arc'], B)))
        row['adjacency'] = adj; m5[name] = row
    res['M5'] = m5
    # M6 on Mato Grosso under the record
    mm = reg['Mato Grosso'] & (y == 10) & (height >= 0)
    if mm.sum() >= MIN_SECTOR: res['M6']['S2 Mato Grosso'] = dict(n=int(mm.sum()), **{f'{w}_d{dd}': r2_means(code, height[mm]) for dd in (2, 3, 4) for w, code in (('register', pre_rec[dd][mm]), ('tree', codes_pool[mm, dd - 1]))})
    json.dump(res, open(os.path.join(outdir, 'register_external.json'), 'w'), indent=1)
    for name in layers:
        rows = [v for k, v in rungs.items() if k.endswith('|' + name)]
        if rows: print(f"rung {name:18s} " + ' '.join(f"d{k}: {np.mean([r['register'][f'depth_{k}']['accuracy'] for r in rows]):.2f}/{np.mean([r['tree'][f'depth_{k}']['accuracy'] for r in rows]):.2f}" for k in range(1, 5)) + f"  chance {np.mean([r['chance'] for r in rows]):.2f}  (mean over {len(rows)} held-out continents; register/tree)")
    print(f"M4 Poland: parity {res['M4_S2_Poland']['pass_parity']}; " + ' '.join(f"{k} {v['register']:.3f}/{v['tree']:.3f}" for k, v in res['M4_S2_Poland']['cells'].items()))
    for k, v in m5.items(): print(f"M5 {k}: n {v['n']} " + ' '.join(f"{dd}: AMI {v[dd]['register_ami']:.3f}/{v[dd]['tree_ami']:.3f} purity {v[dd]['register_purity']:.2f}/{v[dd]['tree_purity']:.2f}" for dd in ('d2', 'd3', 'd4') if dd in v))
    log('done')

if __name__ == '__main__':
    main()
