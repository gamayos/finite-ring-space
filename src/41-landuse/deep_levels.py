#!/usr/bin/env python3
"""deep_levels.py -- T36, decision D45: what the lower sixteen bits can carry. The residual after depth 4 (the node minus the mean
training vector of its 16-bit prefix) is coded with 16 more bits four ways, fitted on the training nodes and read on the held-out
ones: (i) the study's shared residual codebook, four stages of sixteen codewords; (ii) product quantisation, four blocks of sixteen
dimensions with sixteen codewords each (one nibble per block); (iii) product quantisation, two blocks of 32 dimensions with 256
codewords each (what sixteen bits can do when the digit is a byte); (iv) a residual quantiser of two stages of 256 codewords.
Measured: cosine rmse and 10-NN overlap of the decoded field at 32 bits, and the share of nodes whose 2022 and 2024 embeddings
take the same 32-bit register. Usage: python3 deep_levels.py <outdir of register32.py> <nodes_global.npz> <census_03_2022.npz> <census_03_2024.npz>"""
import sys, os, json, time, numpy as np
from sklearn.cluster import KMeans
from sklearn.neighbors import NearestNeighbors
SEED = 13; DEPTH = 7; t0 = time.time(); rs = np.random.RandomState(SEED)
def log(*a): print(f'[{time.time()-t0:5.0f} s]', *a, flush=True)
def nidx(lon, lat): return np.round((np.asarray(lon) - 0.1) / 0.2).astype(np.int64) * 100000 + np.round((np.asarray(lat) - 0.1) / 0.2).astype(np.int64)
def unit(A): return A / np.maximum(np.linalg.norm(A, axis=1, keepdims=True), 1e-12)
outdir, nodes, p22, p24 = sys.argv[1:5]
R = np.load(os.path.join(outdir, 'register32.npz')); REG, REG22, REG24, lon, lat, ok3, te = R['reg'], R['reg2022'], R['reg2024'], R['lon'], R['lat'], R['ok3'], R['test']; tr = ~te; n = len(REG)
d = np.load(nodes); X = unit(d['X'].astype(np.float32))
def match(A):
    p2 = {int(v): i for i, v in enumerate(nidx(A['lon'], A['lat']))}; hit = np.array([p2.get(int(v), 0) for v in nidx(lon, lat)]); return unit(A['X'][hit].astype(np.float32))
X22 = match(np.load(p22)); X24 = match(np.load(p24))
def prefix4(reg): return (reg.astype(np.int64) >> 16)        # hemisphere, climate, L2, L3, L4: the upper sixteen bits
P, P22, P24 = prefix4(REG), prefix4(REG22), prefix4(REG24)
u, inv = np.unique(P[tr], return_inverse=True); sums = np.zeros((len(u), 64)); np.add.at(sums, inv, X[tr]); cent = (sums / np.bincount(inv)[:, None]).astype(np.float32); pos = {int(k): i for i, k in enumerate(u)}
def centroid_of(pref):
    out = np.zeros((len(pref), 64), np.float32); miss = np.zeros(len(pref), bool)
    for i, k in enumerate(pref):
        j = pos.get(int(k))
        if j is None: miss[i] = True
        else: out[i] = cent[j]
    return out, miss
C23, m23 = centroid_of(P); C22, m22 = centroid_of(P22); C24, m24 = centroid_of(P24)
res = X - C23; res22 = X22 - C22; res24 = X24 - C24
log(f'residual after depth 4: norm {np.linalg.norm(res[te], axis=1).mean():.3f} (test), prefixes unseen {m23[te].mean():.3f}; 2022 unseen {m22[te].mean():.3f}, 2024 {m24[te].mean():.3f}')
ite = np.flatnonzero(te); Xte = X[ite]; pi_, pj_ = rs.choice(len(ite), 50000), rs.choice(len(ite), 50000); true_cos = np.sum(Xte[pi_] * Xte[pj_], 1)
probe = rs.choice(len(ite), 2000, replace=False); nn64 = NearestNeighbors(n_neighbors=11, metric='cosine').fit(Xte); _, N64 = nn64.kneighbors(Xte[probe]); N64 = N64[:, 1:]
sub = rs.choice(np.flatnonzero(tr), 60000, replace=False)
o = ite[ok3[ite]]
def evaluate(name, dec_te, code_te, code22, code24, bits):
    Dn = unit(C23[ite] + dec_te); dec_cos = np.sum(Dn[pi_] * Dn[pj_], 1); rmse = float(np.sqrt(np.mean((true_cos - dec_cos) ** 2)))
    nn = NearestNeighbors(n_neighbors=11, metric='cosine').fit(Dn); _, Nd = nn.kneighbors(Dn[probe]); ov = float(np.mean([len(set(a) & set(b)) / 10 for a, b in zip(N64, Nd[:, 1:])]))
    same_deep = float(np.mean(code22[o] == code24[o])); same_all = float(np.mean((P22[o] == P24[o]) & (code22[o] == code24[o])))
    states = int(len(np.unique(P[ite] * (1 << 16) + code_te)))
    log(f'{name:44s} {bits:2d} bits | rmse {rmse:.4f} overlap {ov:.3f} | same deep code 2022/2024 {same_deep:.3f}, same 32-bit register {same_all:.3f} | registers among held-out {states:,}')
    return dict(name=name, bits=bits, cos_rmse=rmse, nn10_overlap=ov, identity_deep=same_deep, identity_32=same_all, states=states)
out = []
# depth 4 alone (reference)
out.append(evaluate('depth 4 alone (16 bits)', np.zeros((len(ite), 64), np.float32), np.zeros(len(ite), int), np.zeros(n, int), np.zeros(n, int), 16))
# (i) shared residual codebook, four stages of sixteen
def rq(K, stages):
    r, r22, r24 = res.copy(), res22.copy(), res24.copy(); code = np.zeros(n, np.int64); code22 = np.zeros(n, np.int64); code24 = np.zeros(n, np.int64); dec = np.zeros((n, 64), np.float32)
    for s in range(stages):
        km = KMeans(n_clusters=K, n_init=2, random_state=SEED + s).fit(r[sub])
        for rr, cc in ((r, code), (r22, code22), (r24, code24)):
            c = km.predict(rr); cc[:] = cc * K + c; rr -= km.cluster_centers_[c]
            if rr is r: dec += km.cluster_centers_[c]
    return dec, code, code22, code24
dec, c, c22, c24 = rq(16, 4); out.append(evaluate('(i) shared residual codebook, 4 x 16', dec[ite], c[ite], c22, c24, 32))
dec, c, c22, c24 = rq(256, 2); out.append(evaluate('(iv) residual quantiser, 2 x 256', dec[ite], c[ite], c22, c24, 32))
# (ii), (iii) product quantisation
def pq(blocks, K):
    w = 64 // blocks; code = np.zeros(n, np.int64); code22 = np.zeros(n, np.int64); code24 = np.zeros(n, np.int64); dec = np.zeros((n, 64), np.float32)
    for b in range(blocks):
        sl = slice(b * w, (b + 1) * w); km = KMeans(n_clusters=K, n_init=2, random_state=SEED + b).fit(res[sub][:, sl])
        for rr, cc in ((res, code), (res22, code22), (res24, code24)):
            c = km.predict(rr[:, sl]); cc[:] = cc * K + c
            if rr is res: dec[:, sl] = km.cluster_centers_[c]
    return dec, code, code22, code24
dec, c, c22, c24 = pq(4, 16); out.append(evaluate('(ii) product quantisation, 4 blocks x 16', dec[ite], c[ite], c22, c24, 32))
dec, c, c22, c24 = pq(2, 256); out.append(evaluate('(iii) product quantisation, 2 blocks x 256', dec[ite], c[ite], c22, c24, 32))
# the ceiling: the residual itself (no quantisation) and the interannual agreement of the residual
Dn22 = unit(X22[ite]); same_field = float(np.mean(np.sum(unit(X22[o]) * unit(X24[o]), 1) > np.cos(0.021 * 3)))
log(f'ceiling: 2022 and 2024 embeddings of the same node within three collision radii: {same_field:.3f}; median angle {np.degrees(np.median(np.arccos(np.clip(np.sum(unit(X22[o]) * unit(X24[o]), 1), -1, 1)))):.1f} deg')
json.dump(dict(methods=out, interannual_within_3theta=same_field), open(os.path.join(outdir, 'deep_levels.json'), 'w'), indent=1)
log('done')
