#!/usr/bin/env python3
"""register32_metrics.py -- T36: the rungs of the ladder read from the saved register (register32.npz of register32.py): per prefix
depth the occupancy, the decoded field (cosine rmse on 50,000 held-out pairs, the 10-nearest-neighbour overlap), the purity and
adjusted mutual information against the external layers (Koeppen-Geiger groups and classes, WorldCover, Dynamic World, CORINE levels 1
and 3, the CDL crop groups and crops, GLAD canopy-height classes, GHS-BUILT classes), and the identity of the node across 2022-2024.
Usage: python3 register32_metrics.py <outdir of register32.py> <nodes_global.npz> <external_table.npz>"""
import sys, os, json, time, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/..')
from sklearn.neighbors import NearestNeighbors
from sklearn.metrics import adjusted_mutual_info_score as ami_score
from t30_external import CDL as CDL_NAME, GROUPS as CDL_GROUPS
SEED = 13; DEPTH = 7; B1 = 8; t0 = time.time()
def log(*a): print(f'[{time.time()-t0:6.0f} s]', *a, flush=True)
def nidx(lon, lat): return np.round((np.asarray(lon) - 0.1) / 0.2).astype(np.int64) * 100000 + np.round((np.asarray(lat) - 0.1) / 0.2).astype(np.int64)
def unit(A): return A / np.maximum(np.linalg.norm(A, axis=1, keepdims=True), 1e-12)
outdir, nodes, ext_path = sys.argv[1:4]; rs = np.random.RandomState(SEED)
R = np.load(os.path.join(outdir, 'register32.npz')); REG, H, D23, lon, lat, y, REG22, REG24, ok3, te = R['reg'], R['hemi'], R['digits'], R['lon'], R['lat'], R['y'], R['reg2022'], R['reg2024'], R['ok3'], R['test']
tr = ~te; itr = np.flatnonzero(tr); ite = np.flatnonzero(te); n = len(REG)
d = np.load(nodes); X = unit(d['X'].astype(np.float32)); assert np.array_equal(d['y'], y)
def nib(reg, k): return ((reg.astype(np.int64) >> (4 * (DEPTH - k))) & 15)        # nibble k = 1..7 (0 is the top nibble: hemisphere + climate)
def prefix_from_reg(reg, depth):
    ids = (reg.astype(np.int64) >> 31) & 1
    if depth >= 1: ids = ids * 16 + ((reg.astype(np.int64) >> 28) & 7)
    for k in range(1, depth): ids = ids * 16 + nib(reg, k)
    return ids
E = np.load(ext_path); pos = {int(v): i for i, v in enumerate(nidx(E['lon'], E['lat']))}; ie = np.array([pos.get(int(v), -1) for v in nidx(lon, lat)]); has_e = ie >= 0
def col(name): out = np.full(n, -1, dtype=E[name].dtype); out[has_e] = E[name][ie[has_e]]; return out
kop = col('koppen').astype(int); kop5 = np.where(kop < 1, -1, np.where(kop <= 3, 0, np.where(kop <= 7, 1, np.where(kop <= 16, 2, np.where(kop <= 28, 3, 4)))))
dw = col('dw2023').astype(int); cor = col('corine').astype(int); cdl = col('cdl').astype(int); ghsl = col('ghsl').astype(int); height = col('height').astype(float)
hcls = np.where(height < 0, -1, np.digitize(height, [1, 5, 10, 20, 30]))
cdl_group = np.array([CDL_GROUPS.index(CDL_NAME[int(c)]) if c >= 0 and int(c) in CDL_NAME else -1 for c in cdl])
cor1 = np.where(cor < 0, -1, cor // 100); ycls = sorted(np.unique(y)); yi = np.array([ycls.index(v) for v in y])
def purity(codes, lab):
    m = lab >= 0; codes, lab = codes[m], lab[m]
    order = np.argsort(codes, kind='stable'); cs = codes[order]; ls = lab[order]
    bounds = np.flatnonzero(np.diff(cs)) + 1; starts = np.r_[0, bounds]; ends = np.r_[bounds, len(cs)]
    return float(sum(np.bincount(ls[s:e]).max() for s, e in zip(starts, ends)) / len(codes))
def ami(codes, lab):
    m = lab >= 0; return float(ami_score(lab[m], codes[m])) if m.sum() > 100 else None
def entropy_bits(codes):
    _, c = np.unique(codes, return_counts=True); p = c / c.sum(); return float(-(p * np.log2(p)).sum())
pi_, pj_ = rs.choice(len(ite), 50000), rs.choice(len(ite), 50000); Xte = X[ite]; true_cos = np.sum(Xte[pi_] * Xte[pj_], 1)
probe = rs.choice(len(ite), 2000, replace=False); nn64 = NearestNeighbors(n_neighbors=11, metric='cosine').fit(Xte); _, N64 = nn64.kneighbors(Xte[probe]); N64 = N64[:, 1:]
LAYERS = dict(koppen5=kop5, koppen30=np.where(kop < 1, -1, kop), worldcover=yi, dynamicworld=dw, corine1=cor1, corine3=cor, cdl_group=cdl_group, cdl=cdl, height_class=hcls, ghsl=np.where(ghsl > 0, ghsl, -1))
rows = []
for depth in range(0, DEPTH + 2):
    ctr = prefix_from_reg(REG, depth)[itr]; cte = prefix_from_reg(REG, depth)[ite]
    # the decoded vector: the mean training vector of the prefix, a parent's for an unseen prefix
    u, inv = np.unique(ctr, return_inverse=True); sums = np.zeros((len(u), 64)); np.add.at(sums, inv, X[itr]); cent = unit(sums / np.bincount(inv)[:, None]); posc = {int(k): i for i, k in enumerate(u)}
    Dn = np.zeros((len(ite), 64), np.float32); seen = np.zeros(len(ite), bool)
    seen0 = None
    for i, c in enumerate(cte):
        j = posc.get(int(c))
        if j is not None: Dn[i] = cent[j]; seen[i] = True
    seen0 = seen.copy()
    dd = depth
    while (~seen).any() and dd > 0:
        dd -= 1; pc = prefix_from_reg(REG, dd); utr = np.unique(pc[itr]); s2 = np.zeros((len(utr), 64)); inv2 = np.searchsorted(utr, pc[itr]); np.add.at(s2, inv2, X[itr]); c2 = unit(s2 / np.bincount(inv2)[:, None]); p2 = {int(k): i for i, k in enumerate(utr)}
        for i in np.flatnonzero(~seen):
            j = p2.get(int(pc[ite][i]))
            if j is not None: Dn[i] = c2[j]; seen[i] = True
    unseen0 = float(np.mean(~seen0))
    dec_cos = np.sum(Dn[pi_] * Dn[pj_], 1); rmse = float(np.sqrt(np.mean((true_cos - dec_cos) ** 2))); corr = float(np.corrcoef(true_cos, dec_cos)[0, 1])
    ov = 0.0
    if depth >= 1:
        nn = NearestNeighbors(n_neighbors=11, metric='cosine').fit(Dn); _, Nd = nn.kneighbors(Dn[probe]); Nd = Nd[:, 1:]; ov = float(np.mean([len(set(a) & set(b)) / 10 for a, b in zip(N64, Nd)]))
    # the organism rung: the same prefix in 2022 and 2024 at the same node (held-out nodes with all three years), against the chance of two random nodes
    o = ite[ok3[ite]]; a = prefix_from_reg(REG22, depth)[o]; b = prefix_from_reg(REG24, depth)[o]; c23 = prefix_from_reg(REG, depth)[o]
    same = float(np.mean(a == b)); same23 = float(np.mean((a == c23) & (b == c23))); p = np.bincount(np.unique(c23, return_inverse=True)[1]) / len(c23); chance = float(np.sum(p ** 2))
    row = dict(depth=depth, bits=1 + (3 if depth >= 1 else 0) + 4 * max(depth - 1, 0), states=int(len(np.unique(cte))), entropy=entropy_bits(cte), cos_rmse=rmse, cos_corr=corr, nn10_overlap=ov,
               identity_2022_2024=same, identity_three_years=same23, identity_chance=chance, unseen_prefixes=unseen0)
    for name, lab in LAYERS.items(): row['purity_' + name] = purity(cte, lab[ite]); row['ami_' + name] = ami(cte, lab[ite])
    rows.append(row)
    log(f'depth {depth} ({row["bits"]:2d} bits, {row["states"]:7d} states, H {row["entropy"]:5.2f}): rmse {rmse:.4f} overlap {ov:.3f} | purity K5 {row["purity_koppen5"]:.3f} K30 {row["purity_koppen30"]:.3f} WC {row["purity_worldcover"]:.3f} DW {row["purity_dynamicworld"]:.3f} COR3 {row["purity_corine3"]:.3f} CDL {row["purity_cdl"]:.3f} height {row["purity_height_class"]:.3f} | AMI K30 {row["ami_koppen30"] or 0:.3f} WC {row["ami_worldcover"] or 0:.3f} COR3 {row["ami_corine3"] or 0:.3f} CDL {row["ami_cdl"] or 0:.3f} height {row["ami_height_class"] or 0:.3f} | identity {same:.3f} (chance {chance:.3f})')
# the climate cells, named
names = {}
for h in (0, 1):
    for c in range(B1):
        m = te & (((REG.astype(np.int64) >> 31) & 1) == h) & ((((REG.astype(np.int64) >> 28) & 7)) == c); mk = m & (kop5 >= 0)
        if m.sum() == 0: continue
        comp = np.bincount(kop5[mk], minlength=5) / max(mk.sum(), 1); wc = np.bincount(yi[m], minlength=len(ycls)) / m.sum()
        names[f'{"S" if h else "N"}{c}'] = dict(n=int(m.sum()), median_abs_lat=float(np.median(np.abs(lat[m]))), koppen5=[round(float(v), 3) for v in comp], koppen_group='ABCDE'[int(comp.argmax())], worldcover_majority=int(ycls[int(wc.argmax())]), worldcover_share=float(wc.max()))
T = json.load(open(os.path.join(outdir, 'register32_tower.json'))); T.update(depths=rows, climate_cells=names, layers={k: int(np.sum(v[ite] >= 0)) for k, v in LAYERS.items()})
json.dump(T, open(os.path.join(outdir, 'register32_results.json'), 'w'), indent=1)
log('done')
