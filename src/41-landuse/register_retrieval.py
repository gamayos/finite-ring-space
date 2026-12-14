#!/usr/bin/env python3
"""register_retrieval.py -- T37-C6 of the 41-landuse blueprint (12 December 2026; protocol deviation D-10, metric M12, report-only; the
application F5 of T28 on the register of record). On 5,000 probe nodes the ten 64-dimensional cosine nearest neighbours among all
labelled census nodes are found; per depth 1-8 the fraction of them that share the probe's prefix (recall@10 by prefix) and the share
of the census the prefix set is. Product quantisation with four codebooks of 256 (fitted on the pool outside the test regions, seed 13),
read by its first one to four sub-codes (8 to 32 bits), beside it. Usage: python3 register_retrieval.py <nodes_global.npz>
<register_nodes.npz> <outdir>. [APPROX]; deterministic."""
import sys, os, json, numpy as np
from sklearn.cluster import KMeans
from register import prefix_of, unit, DEPTH
from sectors import in_regions, topk_neighbours
from class_frames import SEED

def main():
    nodes, reg_path, outdir = sys.argv[1:4]; os.makedirs(outdir, exist_ok=True); rs = np.random.RandomState(SEED)
    d = np.load(nodes); X = unit(d['X'].astype(np.float32)); lon = d['lon']; lat = d['lat']; n = len(X); held, _ = in_regions(lon, lat); pool = ~held
    W = np.load(reg_path)['word']; probes = np.sort(rs.choice(n, 5000, replace=False)); N = topk_neighbours(X, probes, block=200)
    out = dict(n=int(n), probes=int(len(probes)), register={}, pq={})
    for k in range(1, DEPTH + 2):
        p = prefix_of(W, k); same = float(np.mean(p[N] == p[probes][:, None])); u, inv = np.unique(p, return_inverse=True); sizes = np.bincount(inv); share = float(np.mean(sizes[inv[probes]] / n))
        out['register'][f'depth_{k}'] = dict(recall10=same, census_share=share, states=int(len(u)))
    sub = rs.choice(np.flatnonzero(pool), 60000, replace=False); codes = np.zeros((n, 4), np.int64)
    for s in range(4):
        km = KMeans(256, n_init=1, random_state=SEED + s, max_iter=50).fit(X[sub][:, s * 16:(s + 1) * 16]); codes[:, s] = km.predict(X[:, s * 16:(s + 1) * 16])
    for k in range(1, 5):
        c = np.zeros(n, np.int64)
        for s in range(k): c = c * 256 + codes[:, s]
        same = float(np.mean(c[N] == c[probes][:, None])); u, inv = np.unique(c, return_inverse=True); sizes = np.bincount(inv); share = float(np.mean(sizes[inv[probes]] / n))
        out['pq'][f'subcodes_{k}'] = dict(bits=8 * k, recall10=same, census_share=share, states=int(len(u)))
    json.dump(out, open(os.path.join(outdir, 'register_retrieval.json'), 'w'), indent=1)
    print('register: ' + ' '.join(f"d{k}: {v['recall10']:.2f} ({v['census_share']:.4f})" for k, v in ((int(kk.split('_')[1]), vv) for kk, vv in out['register'].items())))
    print('PQ 4x256: ' + ' '.join(f"{k} sub-codes: {v['recall10']:.2f} ({v['census_share']:.4f})" for k, v in ((int(kk.split('_')[1]), vv) for kk, vv in out['pq'].items())))

if __name__ == '__main__':
    main()
