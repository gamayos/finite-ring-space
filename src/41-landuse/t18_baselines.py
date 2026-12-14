"""t18_baselines.py -- T18 of the 41-landuse blueprint: the baselines at the register's bit budget on the global census (protocol M14,
ledger E6 on the census). The register of the frozen design (class, two twelve-sector levels, a 32-centre tail; 10 x 12 x 12 x 32 =
46,080 states, 15.5 bits) against four codes a practitioner would use at the same budget, all fitted on the same training blocks and
read on the same held-out blocks (the protocol's S4: 0.5-degree blocks, 70 % training, seed 13):
  register       the frozen rule R1-R5 per class (class_frames.fit_frame on the training nodes of the class), the class digit from
                 the WorldCover label; decoded as the centroid of the training nodes with the same code (fallback to the parent cells);
  k-means tree   label-free hierarchical k-means with the register's branching 10 / 12 / 12 / 32 (each level fitted within its parent
                 cell on the training nodes; a cell with fewer than five nodes per child keeps fewer children), decoded by cell centroid;
  PQ 2 x 256     product quantisation, two 32-dimensional halves with 256 codes each (16 bits), decoded by the sub-centroids;
  PCA 4 x 16     the four leading principal coordinates, each in sixteen quantile bins (16 bits), decoded by the bin means;
  DW hierarchy   the Dynamic World 2023 class probabilities (T29): the top label (9), the second label (9), the top probability in
                 sixteen bins and the second in eight (10,368 states, 13.3 bits), decoded by cell centroid.
Metrics on the held-out blocks, as tower_encoding.py on the development data: the fraction of nodes whose decoded vector lies within
1, 2, 3 collision radii (0.021 rad) of the original and the median angle; the correlation and root-mean-square error of the decoded
cosine against the true cosine on 50,000 random pairs; the 10-nearest-neighbour overlap of the decoded field with the 64-D field on
2,000 probes; the nearest-neighbour class accuracy of the decoded vectors (k = 10, fitted on the full training vectors; the register
carries the class, so its figure is the ceiling of the decode, not a test); the purity of the code against the WorldCover label; the
entropy of the code on the held-out nodes against its budget. The per-pixel support bit of the confidence layer waits for T17's pixels.
Chart-grade [approx]. Usage: python3 t18_baselines.py --nodes nodes_global.npz --ext external_table.npz --classframes <dir> --out t18_global"""
import argparse, json, os, sys, time, math
import numpy as np
from sklearn.cluster import KMeans
from sklearn.decomposition import PCA
from sklearn.neighbors import KNeighborsClassifier, NearestNeighbors

from design import RADIX, B2, B3, K_TAIL   # D37-a
SEED = 13; THETA = 0.021; B = RADIX
NAMES = {10: 'tree', 20: 'shrub', 30: 'grass', 40: 'crop', 50: 'built', 60: 'bare', 70: 'snow', 80: 'water', 90: 'wetland', 100: 'moss'}
def key(lon, lat): return np.round(lon, 6) * 1000 + np.round(lat, 6) / 1000
def entropy(codes):
    _, c = np.unique(codes, return_counts=True); p = c / c.sum(); return float(-(p * np.log2(p)).sum())
def purity(codes, lab):
    order = np.argsort(codes, kind='stable'); cs = codes[order]; ls = lab[order]; tot = 0
    bounds = np.flatnonzero(np.diff(cs)) + 1; starts = np.r_[0, bounds]; ends = np.r_[bounds, len(cs)]
    for s, e in zip(starts, ends): tot += np.bincount(ls[s:e]).max()
    return tot / len(codes)
def centroid_decode(codes_tr, Xtr, codes_te, parents_tr=None, parents_te=None):
    """the decoded vector of a code is the mean training vector of that code; a code unseen in training falls back to its parent code."""
    out = np.zeros((len(codes_te), Xtr.shape[1]), np.float32); done = np.zeros(len(codes_te), bool)
    levels = [(codes_tr, codes_te)] + (list(zip(parents_tr, parents_te)) if parents_tr else [])
    for ctr, cte in levels:
        u, inv = np.unique(ctr, return_inverse=True); sums = np.zeros((len(u), Xtr.shape[1])); np.add.at(sums, inv, Xtr); cnt = np.bincount(inv)
        means = sums / cnt[:, None]; pos = {int(k): i for i, k in enumerate(u)}
        for i in np.flatnonzero(~done):
            j = pos.get(int(cte[i]))
            if j is not None: out[i] = means[j]; done[i] = True
    out[~done] = Xtr.mean(0); return out

def main():
    ap = argparse.ArgumentParser()
    for k in ('nodes', 'ext', 'classframes', 'out'): ap.add_argument('--' + k, required=True)
    a = ap.parse_args(); os.makedirs(a.out, exist_ok=True); t0 = time.time(); rs = np.random.RandomState(SEED)
    sys.path.insert(0, a.classframes); import class_frames as CF
    N = np.load(a.nodes); X = N['X'].astype(np.float32); X /= np.linalg.norm(X, axis=1, keepdims=True); y = N['y']; lon = N['lon']; lat = N['lat']
    E = np.load(a.ext); ek = key(E['lon'], E['lat']); o = np.argsort(ek); p = np.searchsorted(ek[o], key(lon, lat)); ix = o[np.clip(p, 0, len(o)-1)]; assert np.allclose(ek[ix], key(lon, lat))
    PB = ['p_water', 'p_trees', 'p_grass', 'p_flooded_vegetation', 'p_crops', 'p_shrub_and_scrub', 'p_built', 'p_bare', 'p_snow_and_ice']
    P = np.stack([E[b][ix] for b in PB], 1); has_dw = np.isfinite(P).all(1) & (P >= 0).all(1)
    # the block split S4
    blk = (np.floor(lon / 0.5) * 100000 + np.floor(lat / 0.5)).astype(np.int64); ub = np.unique(blk); rs.shuffle(ub)
    trb = set(ub[:int(0.7 * len(ub))].tolist()); tr = np.array([b in trb for b in blk]); te = ~tr
    keep = has_dw   # every method is read on the same held-out nodes: those with Dynamic World probabilities
    te &= keep
    itr = np.flatnonzero(tr); ite = np.flatnonzero(te); Xtr, Xte, ytr, yte = X[itr], X[ite], y[itr], y[ite]
    ycls = {c: i for i, c in enumerate(sorted(np.unique(y)))}; ytr_i = np.array([ycls[v] for v in ytr]); yte_i = np.array([ycls[v] for v in yte])
    print(f'nodes {len(y)}; blocks {len(ub)}; training {len(itr)}, held-out {len(ite)} (with Dynamic World probabilities)', flush=True)
    sub = rs.choice(len(itr), min(len(itr), 60000), replace=False)
    probe = rs.choice(len(ite), 2000, replace=False); pi_, pj_ = rs.choice(len(ite), 50000), rs.choice(len(ite), 50000)
    true_cos = np.sum(Xte[pi_] * Xte[pj_], 1)
    nn64 = NearestNeighbors(n_neighbors=11, metric='cosine').fit(Xte); _, N64 = nn64.kneighbors(Xte[probe]); N64 = N64[:, 1:]
    knn = KNeighborsClassifier(n_neighbors=10).fit(Xtr[sub], ytr_i[sub]); acc_sub = rs.choice(len(ite), 20000, replace=False)
    base_acc = float((knn.predict(Xte[acc_sub]) == yte_i[acc_sub]).mean())
    print(f'64-D nearest-neighbour class accuracy on the held-out blocks {base_acc:.3f}  [{time.time()-t0:.0f} s]', flush=True)
    results = dict(n_train=int(len(itr)), n_test=int(len(ite)), blocks=int(len(ub)), base_acc=base_acc, methods=[])

    def evaluate(name, Dec, codes, bits):
        Dn = Dec / np.maximum(np.linalg.norm(Dec, axis=1, keepdims=True), 1e-12)
        ang = np.arccos(np.clip(np.sum(Dn * Xte, 1), -1, 1))
        dec_cos = np.sum(Dn[pi_] * Dn[pj_], 1); r = float(np.corrcoef(true_cos, dec_cos)[0, 1]); rmse = float(np.sqrt(np.mean((true_cos - dec_cos) ** 2)))
        nn = NearestNeighbors(n_neighbors=11, metric='cosine').fit(Dn); _, Nd = nn.kneighbors(Dn[probe]); Nd = Nd[:, 1:]
        ov = float(np.mean([len(set(x) & set(z)) / 10 for x, z in zip(N64, Nd)]))
        acc = float((knn.predict(Dn[acc_sub]) == yte_i[acc_sub]).mean())
        d = dict(name=name, bits=round(bits, 1), entropy_bits=round(entropy(codes), 2), states_used=int(len(np.unique(codes))), purity=round(float(purity(codes, yte_i)), 3),
                 within_1=round(float(np.mean(ang <= THETA)), 4), within_2=round(float(np.mean(ang <= 2 * THETA)), 4), within_3=round(float(np.mean(ang <= 3 * THETA)), 4), median_deg=round(float(np.degrees(np.median(ang))), 2),
                 cos_corr=round(r, 4), cos_rmse=round(rmse, 4), nn10_overlap=round(ov, 3), knn_acc=round(acc, 3))
        results['methods'].append(d)
        print(f"{name:18s} {bits:5.1f} bits (H {d['entropy_bits']:5.2f}, {d['states_used']:6d} states) | purity {d['purity']:.3f} | within 1/2/3 theta {d['within_1']:.3f} {d['within_2']:.3f} {d['within_3']:.3f}, median {d['median_deg']:5.2f} deg | cos corr {r:.4f} rmse {rmse:.4f} | 10-NN overlap {ov:.3f} | kNN acc {acc:.3f}  [{time.time()-t0:.0f} s]", flush=True)

    # ---- the register, refitted on the training blocks by the frozen rule, the class digit from the label
    cls_list = sorted(c for c in np.unique(ytr) if c in NAMES and (ytr == c).sum() >= 400)
    code_tr = np.full(len(itr), -1, np.int64); code_te = np.full(len(ite), -1, np.int64); par_tr = [np.full(len(itr), -1, np.int64) for _ in range(3)]; par_te = [np.full(len(ite), -1, np.int64) for _ in range(3)]
    for c in cls_list:
        mtr = ytr == c; mte = yte == c; fr = CF.fit_frame(Xtr[mtr], np.random.RandomState(SEED))
        for m, Xs, code, par in ((mtr, Xtr, code_tr, par_tr), (mte, Xte, code_te, par_te)):
            if m.sum() == 0: continue
            L2, _, L3, t = CF.encode(fr, Xs[m]); ci = ycls[c]
            code[m] = ((ci * B2 + L2) * B3 + L3) * K_TAIL + t; par[0][m] = (ci * B2 + L2) * B3 + L3; par[1][m] = ci * B2 + L2; par[2][m] = ci
    ok = (code_tr >= 0); okt = code_te >= 0
    Dec = centroid_decode(code_tr[ok], Xtr[ok], code_te, [p[ok] for p in par_tr], par_te); Dec[~okt] = Xtr.mean(0)
    evaluate('register', Dec, code_te, math.log2(np.prod(B)))
    for lev, (ptr, pte, bits) in enumerate(zip(par_tr[::-1], par_te[::-1], np.cumsum(np.log2(B))[:3]), 1):   # the prefixes: class; class.L2; class.L2.L3
        okp = ptr >= 0; Decp = centroid_decode(ptr[okp], Xtr[okp], pte); Decp[pte < 0] = Xtr.mean(0); evaluate(f'register prefix L{lev}', Decp, pte, float(bits))
    # ---- the label-free hierarchical k-means tree with the same branching
    def tree_fit(Xs, levels, min_per_child=5):
        node = dict(km=None, children={})
        k = min(levels[0], max(1, len(Xs) // min_per_child))
        km = KMeans(k, n_init=1, random_state=SEED, max_iter=50).fit(Xs); node['km'] = km; lab = km.labels_
        if len(levels) > 1:
            for j in range(k): node['children'][j] = tree_fit(Xs[lab == j], levels[1:], min_per_child)
        return node
    def tree_encode(node, Xs, levels):
        out = np.zeros((len(Xs), len(levels)), np.int64)
        if len(Xs) == 0: return out
        lab = node['km'].predict(Xs); out[:, 0] = lab
        if len(levels) > 1:
            for j in np.unique(lab):
                m = lab == j; out[m, 1:] = tree_encode(node['children'][j], Xs[m], levels[1:])
        return out
    tree = tree_fit(Xtr[sub], list(B)); ctr = tree_encode(tree, Xtr, list(B)); cte = tree_encode(tree, Xte, list(B))
    def flat(cd, upto):
        v = np.zeros(len(cd), np.int64)
        for l in range(upto): v = v * B[l] + cd[:, l]
        return v
    Dec = centroid_decode(flat(ctr, 4), Xtr, flat(cte, 4), [flat(ctr, 3), flat(ctr, 2), flat(ctr, 1)], [flat(cte, 3), flat(cte, 2), flat(cte, 1)])
    evaluate('k-means tree', Dec, flat(cte, 4), math.log2(np.prod(B)))
    for lev in (1, 2, 3): evaluate(f'k-means prefix L{lev}', centroid_decode(flat(ctr, lev), Xtr, flat(cte, lev)), flat(cte, lev), float(np.cumsum(np.log2(B))[lev - 1]))
    # ---- product quantisation 2 x 256
    Dec = np.zeros_like(Xte); codes = np.zeros(len(Xte), np.int64)
    for s in range(2):
        km = KMeans(256, n_init=1, random_state=SEED + s, max_iter=50).fit(Xtr[sub][:, s*32:(s+1)*32]); c = km.predict(Xte[:, s*32:(s+1)*32])
        Dec[:, s*32:(s+1)*32] = km.cluster_centers_[c]; codes = codes * 256 + c
    evaluate('PQ 2 x 256', Dec, codes, 16.0)
    # ---- PCA 4 coordinates x 16 quantile bins
    pca = PCA(4, random_state=SEED).fit(Xtr[sub]); Ztr = pca.transform(Xtr); Zte = pca.transform(Xte); Zq = np.zeros_like(Zte); codes = np.zeros(len(Xte), np.int64)
    for j in range(4):
        q = np.quantile(Ztr[:, j], np.linspace(0, 1, 17)[1:-1]); btr = np.searchsorted(q, Ztr[:, j]); bte = np.searchsorted(q, Zte[:, j])
        means = np.array([Ztr[btr == b, j].mean() if (btr == b).any() else 0 for b in range(16)]); Zq[:, j] = means[bte]; codes = codes * 16 + bte
    evaluate('PCA 4 x 16', pca.inverse_transform(Zq), codes, 16.0)
    # ---- the Dynamic World probability hierarchy
    def dw_code(Pm):
        order = np.argsort(-Pm, 1); top = order[:, 0]; second = order[:, 1]; p1 = np.clip((Pm[np.arange(len(Pm)), top] * 16).astype(int), 0, 15); p2 = np.clip((Pm[np.arange(len(Pm)), second] * 8).astype(int), 0, 7)
        return ((top * 9 + second) * 16 + p1) * 8 + p2, top * 9 + second, top
    Ptr = P[itr]; oktr = np.isfinite(Ptr).all(1) & (Ptr >= 0).all(1)
    c4, c2, c1 = dw_code(Ptr[oktr]); d4, d2, d1 = dw_code(P[ite])
    Dec = centroid_decode(c4, Xtr[oktr], d4, [c2, c1], [d2, d1])
    evaluate('DW hierarchy', Dec, d4, math.log2(9 * 9 * 16 * 8))
    json.dump(results, open(os.path.join(a.out, 't18_results.json'), 'w'), indent=1)
    print(f'[{time.time()-t0:.0f} s] written {a.out}/t18_results.json')

if __name__ == '__main__': main()
