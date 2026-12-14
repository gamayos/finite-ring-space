#!/usr/bin/env python3
"""register32_rungs.py -- T36: the rungs read out of sample. For every external layer and every prefix depth, the prefix's majority
label is learnt on the training nodes and read on the held-out nodes (a prefix unseen in training falls back to its parent): the
held-out accuracy of the register as a predictor of the layer, its gain per level, and the depth at which each layer is read best.
Usage: python3 register32_rungs.py <outdir of register32.py> <nodes_global.npz> <external_table.npz>"""
import sys, os, json, time, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/..')
from t30_external import CDL as CDL_NAME, GROUPS as CDL_GROUPS
DEPTH = 7; t0 = time.time()
def nidx(lon, lat): return np.round((np.asarray(lon) - 0.1) / 0.2).astype(np.int64) * 100000 + np.round((np.asarray(lat) - 0.1) / 0.2).astype(np.int64)
outdir, nodes, ext_path = sys.argv[1:4]
R = np.load(os.path.join(outdir, 'register32.npz')); REG, lon, lat, y, te = R['reg'], R['lon'], R['lat'], R['y'], R['test']; tr = ~te; n = len(REG)
def nib(reg, k): return ((reg.astype(np.int64) >> (4 * (DEPTH - k))) & 15)
def prefix_from_reg(reg, depth):
    ids = (reg.astype(np.int64) >> 31) & 1
    if depth >= 1: ids = ids * 16 + ((reg.astype(np.int64) >> 28) & 7)
    for k in range(1, depth): ids = ids * 16 + nib(reg, k)
    return ids
E = np.load(ext_path); pos = {int(v): i for i, v in enumerate(nidx(E['lon'], E['lat']))}; ie = np.array([pos.get(int(v), -1) for v in nidx(lon, lat)]); has_e = ie >= 0
def col(name): out = np.full(n, -1, dtype=E[name].dtype); out[has_e] = E[name][ie[has_e]]; return out
kop = col('koppen').astype(int); kop5 = np.where(kop < 1, -1, np.where(kop <= 3, 0, np.where(kop <= 7, 1, np.where(kop <= 16, 2, np.where(kop <= 28, 3, 4)))))
dw = col('dw2023').astype(int); cor = col('corine').astype(int); cdl = col('cdl').astype(int); ghsl = col('ghsl').astype(int); height = col('height').astype(float)
hcls = np.where(height < 0, -1, np.digitize(height, [1, 5, 10, 20, 30])); h5 = np.where(height < 0, -1, np.minimum(np.floor(height / 5), 8).astype(int))
cdl_group = np.array([CDL_GROUPS.index(CDL_NAME[int(c)]) if c >= 0 and int(c) in CDL_NAME else -1 for c in cdl])
cor1 = np.where(cor < 0, -1, cor // 100); ycls = sorted(np.unique(y)); yi = np.array([ycls.index(v) for v in y])
hemi = (lat < 0).astype(int)
LAYERS = dict(hemisphere=hemi, koppen5=kop5, koppen30=np.where(kop < 1, -1, kop), worldcover=yi, dynamicworld=dw, corine1=cor1, corine3=cor, cdl_group=cdl_group, cdl=cdl, height_class=hcls, height_5m=h5, ghsl=np.where(ghsl > 0, ghsl, -1))
RUNG = dict(hemisphere='biosphere', koppen5='biome', koppen30='biome', worldcover='ecosystem', dynamicworld='ecosystem', corine1='ecosystem', corine3='community', cdl_group='community', cdl='population', height_class='community', height_5m='population', ghsl='population')
def majority_predictor(prefix_tr, lab_tr):
    """prefix -> majority label on the training nodes (labelled ones)"""
    m = lab_tr >= 0; p, l = prefix_tr[m], lab_tr[m]; order = np.argsort(p, kind='stable'); p, l = p[order], l[order]
    bounds = np.flatnonzero(np.diff(p)) + 1; starts = np.r_[0, bounds]; ends = np.r_[bounds, len(p)]
    return {int(p[s]): int(np.bincount(l[s:e]).argmax()) for s, e in zip(starts, ends)}
out = dict(layers={}, n_test_labelled={})
P = {d: prefix_from_reg(REG, d) for d in range(DEPTH + 2)}
for name, lab in LAYERS.items():
    mte = te & (lab >= 0); n_te = int(mte.sum())
    if n_te < 200: continue
    chance = float(np.bincount(lab[tr & (lab >= 0)]).max() / (tr & (lab >= 0)).sum())   # the majority class of the training nodes
    accs = []
    pred = np.full(n, -1)
    for d in range(DEPTH + 2):
        maj = majority_predictor(P[d][tr], lab[tr])
        new = np.array([maj.get(int(k), -1) for k in P[d][mte]]); fallback = new < 0
        if d == 0: new[fallback] = int(np.bincount(lab[tr & (lab >= 0)]).argmax())
        else: new[fallback] = pred[mte][fallback]          # the parent's reading
        pred[mte] = new; accs.append(float(np.mean(new == lab[mte])))
    gains = [accs[0] - chance] + [accs[d] - accs[d - 1] for d in range(1, DEPTH + 2)]
    best = int(np.argmax(accs))
    out['layers'][name] = dict(rung=RUNG[name], n_test=n_te, classes=int(len(np.unique(lab[lab >= 0]))), chance=chance, accuracy=accs, gain=gains, best_depth=best, best_accuracy=accs[best])
    print(f'{name:12s} ({RUNG[name]:10s}, {n_te:6d} nodes, {len(np.unique(lab[lab >= 0])):2d} classes) chance {chance:.3f} | ' + ' '.join(f'{a:.3f}' for a in accs) + f' | best depth {best} ({accs[best]:.3f})  [{time.time()-t0:.0f} s]', flush=True)
json.dump(out, open(os.path.join(outdir, 'register32_rungs.json'), 'w'), indent=1)
print('done')
