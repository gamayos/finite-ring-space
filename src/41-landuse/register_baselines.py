#!/usr/bin/env python3
"""register_baselines.py -- T37-C4 of the 41-landuse blueprint (12 December 2026; protocol deviation D-10, metric M14 on the census):
the register at its two budgets, the class (sixteen bits) and the word (thirty-two), against the codes a practitioner would use at
the same budget, every code fitted on the same training blocks and read on the same held-out blocks (the split of T18: 0.5-degree
blocks, 70 % training, seed 13; the held-out nodes those with Dynamic World probabilities):
  register       the rule of register.py fitted on the training nodes (register.fit_tower, eight levels); the prefix at depth 1..8 decoded
                 as the centroid of the training nodes with the same prefix (fallback up the prefix chain);
  k-means tree   label-free, the register's branching (sixteen cells at depth 1, sixteen within each cell below, a shared k-means for
                 cells under 400 nodes; register_external.KTree) to depth 8, decoded by cell centroid;
  PQ             product quantisation with 2 x 256 codes (16 bits) and 4 x 256 (32 bits), decoded by the sub-centroids;
  PCA            the leading 4 and 8 principal coordinates in sixteen quantile bins (16 and 32 bits), decoded by the bin means;
  DW hierarchy   the Dynamic World 2023 probability hierarchy of T18 (13.3 bits).
Per code: the entropy and states used, the majority purity against WorldCover, the cosine recovered (correlation and rmse on 50,000
held-out pairs), the ten-nearest-neighbour overlap on 2,000 probes, and the WorldCover class read by a 10-NN classifier on the decoded
vectors. Usage: python3 register_baselines.py <nodes_global.npz> <external_table.npz> <outdir>. [APPROX] (float32, seed 13)."""
import sys, os, json, time, numpy as np
from sklearn.cluster import KMeans
from sklearn.decomposition import PCA
from sklearn.neighbors import NearestNeighbors, KNeighborsClassifier
from register import fit_tower, encode, prefix_of, unit, DEPTH
from register_external import KTree
from t18_baselines import entropy, purity, centroid_decode
from class_frames import SEED, THETA
t0 = time.time()
def log(*a): print(f'[{time.time()-t0:6.0f} s]', *a, flush=True)
def key(lon, lat): return np.round(lon, 6) * 1000 + np.round(lat, 6) / 1000

def main():
    nodes, ext_path, outdir = sys.argv[1:4]; os.makedirs(outdir, exist_ok=True); rs = np.random.RandomState(SEED)
    N = np.load(nodes); X = unit(N['X'].astype(np.float32)); y = np.where(N['y'] == 95, 90, N['y']); lon = N['lon']; lat = N['lat']
    E = np.load(ext_path); ek = key(E['lon'], E['lat']); o = np.argsort(ek); p = np.searchsorted(ek[o], key(lon, lat)); ix = o[np.clip(p, 0, len(o) - 1)]; assert np.allclose(ek[ix], key(lon, lat))
    PB = ['p_water', 'p_trees', 'p_grass', 'p_flooded_vegetation', 'p_crops', 'p_shrub_and_scrub', 'p_built', 'p_bare', 'p_snow_and_ice']
    P = np.stack([E[b][ix] for b in PB], 1); has_dw = np.isfinite(P).all(1) & (P >= 0).all(1)
    blk = (np.floor(lon / 0.5) * 100000 + np.floor(lat / 0.5)).astype(np.int64); ub = np.unique(blk); rs.shuffle(ub)
    trb = set(ub[:int(0.7 * len(ub))].tolist()); tr = np.array([b in trb for b in blk]); te = ~tr & has_dw
    itr = np.flatnonzero(tr); ite = np.flatnonzero(te); Xtr, Xte, ytr, yte = X[itr], X[ite], y[itr], y[ite]
    ycls = {c: i for i, c in enumerate(sorted(np.unique(y)))}; ytr_i = np.array([ycls[v] for v in ytr]); yte_i = np.array([ycls[v] for v in yte])
    log(f'nodes {len(y)}; blocks {len(ub)}; training {len(itr)}, held-out {len(ite)}')
    sub = rs.choice(len(itr), min(len(itr), 60000), replace=False); probe = rs.choice(len(ite), 2000, replace=False); pi_, pj_ = rs.choice(len(ite), 50000), rs.choice(len(ite), 50000)
    true_cos = np.sum(Xte[pi_] * Xte[pj_], 1); nn64 = NearestNeighbors(n_neighbors=11, metric='cosine').fit(Xte); _, N64 = nn64.kneighbors(Xte[probe]); N64 = N64[:, 1:]
    knn = KNeighborsClassifier(n_neighbors=10).fit(Xtr[sub], ytr_i[sub]); acc_sub = rs.choice(len(ite), 20000, replace=False); base_acc = float((knn.predict(Xte[acc_sub]) == yte_i[acc_sub]).mean())
    results = dict(n_train=int(len(itr)), n_test=int(len(ite)), blocks=int(len(ub)), base_acc=base_acc, methods=[])
    def evaluate(name, Dec, codes, bits):
        Dn = unit(Dec); ang = np.arccos(np.clip(np.sum(Dn * Xte, 1), -1, 1)); dec_cos = np.sum(Dn[pi_] * Dn[pj_], 1)
        r = float(np.corrcoef(true_cos, dec_cos)[0, 1]); rmse = float(np.sqrt(np.mean((true_cos - dec_cos) ** 2)))
        nn = NearestNeighbors(n_neighbors=11, metric='cosine').fit(Dn); _, Nd = nn.kneighbors(Dn[probe]); Nd = Nd[:, 1:]; ov = float(np.mean([len(set(a) & set(b)) / 10 for a, b in zip(N64, Nd)]))
        acc = float((knn.predict(Dn[acc_sub]) == yte_i[acc_sub]).mean())
        d = dict(name=name, bits=round(bits, 1), entropy_bits=round(entropy(codes), 2), states_used=int(len(np.unique(codes))), purity=round(float(purity(codes, yte_i)), 3),
                 within_1=round(float(np.mean(ang <= THETA)), 4), median_deg=round(float(np.degrees(np.median(ang))), 2), cos_corr=round(r, 4), cos_rmse=round(rmse, 4), nn10_overlap=round(ov, 3), knn_acc=round(acc, 3))
        results['methods'].append(d); json.dump(results, open(os.path.join(outdir, 'register_baselines.json'), 'w'), indent=1)
        log(f"{name:22s} {bits:5.1f} bits (H {d['entropy_bits']:5.2f}, {d['states_used']:6d} states) | purity {d['purity']:.3f} | cos corr {r:.4f} rmse {rmse:.4f} | 10-NN overlap {ov:.3f} | kNN acc {acc:.3f}")
    # ---- the register fitted on the training blocks
    model = fit_tower(Xtr, lat[itr], rs, log=log, depth=DEPTH); h_tr, dg_tr, w_tr = encode(model, Xtr); h_te, dg_te, w_te = encode(model, Xte)
    chain = lambda w, k: [prefix_of(w, j).astype(np.int64) for j in range(k - 1, 0, -1)]
    for k in range(1, DEPTH + 2):
        ptr = prefix_of(w_tr, k).astype(np.int64); pte = prefix_of(w_te, k).astype(np.int64)
        Dec = centroid_decode(ptr, Xtr, pte, chain(w_tr, k), chain(w_te, k)); evaluate(f'register depth {k}' + (' (class)' if k == 4 else ' (word)' if k == 8 else ''), Dec, pte, 4.0 * k)
    # ---- the k-means tree
    tree = KTree(Xtr, rs, depth=DEPTH + 1); ctr = tree.codes(Xtr); cte = tree.codes(Xte)
    for k in (1, 2, 3, 4, 8):
        Dec = centroid_decode(ctr[:, k - 1], Xtr, cte[:, k - 1], [ctr[:, j - 1] for j in range(k - 1, 0, -1)], [cte[:, j - 1] for j in range(k - 1, 0, -1)]); evaluate(f'k-means tree depth {k}', Dec, cte[:, k - 1], 4.0 * k)
    # ---- product quantisation
    for parts, width in ((2, 32), (4, 16)):
        Dec = np.zeros_like(Xte); codes = np.zeros(len(Xte), np.int64)
        for s in range(parts):
            km = KMeans(256, n_init=1, random_state=SEED + s, max_iter=50).fit(Xtr[sub][:, s * width:(s + 1) * width]); c = km.predict(Xte[:, s * width:(s + 1) * width])
            Dec[:, s * width:(s + 1) * width] = km.cluster_centers_[c]; codes = codes * 256 + c
        evaluate(f'PQ {parts} x 256', Dec, codes, 8.0 * parts)
    # ---- PCA coordinates in sixteen quantile bins
    for ncomp in (4, 8):
        pca = PCA(ncomp, random_state=SEED).fit(Xtr[sub]); Ztr = pca.transform(Xtr); Zte = pca.transform(Xte); Zq = np.zeros_like(Zte); codes = np.zeros(len(Xte), np.int64)
        for j in range(ncomp):
            q = np.quantile(Ztr[:, j], np.linspace(0, 1, 17)[1:-1]); btr = np.searchsorted(q, Ztr[:, j]); bte = np.searchsorted(q, Zte[:, j])
            means = np.array([Ztr[btr == b, j].mean() if (btr == b).any() else 0 for b in range(16)]); Zq[:, j] = means[bte]; codes = codes * 16 + bte
        evaluate(f'PCA {ncomp} x 16', pca.inverse_transform(Zq), codes, 4.0 * ncomp)
    # ---- the Dynamic World probability hierarchy (T18)
    def dw_code(Pm):
        order = np.argsort(-Pm, 1); top = order[:, 0]; second = order[:, 1]; p1 = np.clip((Pm[np.arange(len(Pm)), top] * 16).astype(int), 0, 15); p2 = np.clip((Pm[np.arange(len(Pm)), second] * 8).astype(int), 0, 7)
        return ((top * 9 + second) * 16 + p1) * 8 + p2
    dtr = dw_code(P[itr]); dte = dw_code(P[ite]); ok = has_dw[itr]
    evaluate('DW hierarchy', centroid_decode(dtr[ok], Xtr[ok], dte), dte, np.log2(9 * 9 * 16 * 8))
    log('done')

if __name__ == '__main__':
    main()
