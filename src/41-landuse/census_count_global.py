"""census_count_global.py -- T07: the collision census on census_03.npz (the global 0.2-degree census), the E7 thresholds of the
hypersphere paper, the Renyi-2 support, the local count dimension between thresholds, and the sector-conditioned split of the
collisions (K = 20 k-means sectors on the census, seed 13, numpy only). Blocked float32 matmul; a run at 4 x 10^5 nodes is
about 8 x 10^10 pairs. Also the split by WorldCover label of the collision pairs at the three finest thresholds.
Usage: python3 census_count_global.py [census_03.npz] [--block 400].  Chart-grade [approx]; deterministic."""
import numpy as np, math, sys, time, argparse

ap = argparse.ArgumentParser(); ap.add_argument('path', nargs='?', default='census_03.npz'); ap.add_argument('--block', type=int, default=400)
ap.add_argument('--out', default='census_count_global.npz'); ap.add_argument('--budget', type=float, default=150, help='seconds per invocation; progress is checkpointed in <out>.ckpt.npz and the run resumes'); a = ap.parse_args()
import os, pickle
d = np.load(a.path); X = d['X'].astype(np.float32); X /= np.linalg.norm(X, axis=1, keepdims=True); n = len(X)
lab = d['label'] if 'label' in d.files else np.full(n, -1, np.int16)
THS = [0.021, 0.0265, 0.04, 0.05, 0.06, 0.08, 0.10, 0.12, 0.18, 0.27]; CTH = np.array([math.cos(t) for t in THS], np.float32)

def kmeans(Z, K, iters=25, seed=13):
    rs = np.random.RandomState(seed); C = Z[rs.choice(len(Z), K, replace=False)].copy()
    for _ in range(iters):
        asg = np.argmax(Z @ C.T, axis=1)
        for k in range(K):
            m = asg == k
            if m.any(): C[k] = Z[m].mean(0); C[k] /= np.linalg.norm(C[k])
    return C
ck = a.out + '.ckpt.pkl'
if os.path.exists(ck):
    st = pickle.load(open(ck, 'rb')); C, sec, pairs, sec_pairs, lab_pairs, s0 = st['C'], st['sec'], st['pairs'], st['sec_pairs'], st['lab_pairs'], st['next']
    assert st['n'] == n, 'checkpoint from a different census'
else:
    rs = np.random.RandomState(13); C = kmeans(X[rs.choice(n, min(n, 60000), replace=False)], 20)
    sec = np.argmax(X @ C.T, axis=1).astype(np.int16)
    pairs = np.zeros(len(THS), np.int64); sec_pairs = {}; lab_pairs = {}; s0 = 0
t0 = time.time(); B = a.block
for s in range(s0, n, B):
    if time.time() - t0 > a.budget:
        pickle.dump(dict(C=C, sec=sec, pairs=pairs, sec_pairs=sec_pairs, lab_pairs=lab_pairs, next=s, n=n), open(ck, 'wb'))
        print(f'checkpoint at row {s}/{n} ({100 * s / n:.1f} %); run again to continue'); sys.exit(0)
    D = X[s:s + B] @ X.T                       # rows s..s+B against every node
    r = np.arange(D.shape[0])[:, None] + s; c = np.arange(n)[None, :]
    D[c <= r] = -2.0                           # keep j > i once
    coarse = D >= CTH[-1]
    if not coarse.any(): continue
    ii, jj = np.nonzero(coarse); vals = D[ii, jj]; ii = ii + s
    for k, cth in enumerate(CTH):
        m = vals >= cth; pairs[k] += int(m.sum())
        if k <= 2 and m.any():
            for i_, j_ in zip(ii[m], jj[m]):
                key = (k, int(sec[i_]), int(sec[j_])); sec_pairs[key] = sec_pairs.get(key, 0) + 1
                key = (k, int(lab[i_]), int(lab[j_])); lab_pairs[key] = lab_pairs.get(key, 0) + 1
    if (s // B) % 50 == 0: print(f'  {s + D.shape[0]}/{n} ({time.time() - t0:.0f}s)', flush=True)
tot = n * (n - 1) / 2
print(f'[CENSUS 0.2 deg, global] n = {n}, pairs = {tot:,.0f}, {time.time() - t0:.0f}s')
print('theta(deg)  cells  collision-pairs    Renyi-2 support')
for t, p in zip(THS, pairs):
    m2 = tot / max(p, 1); note = ' (lower bound)' if p == 0 else ''
    print(f'  {math.degrees(t):6.2f}  {t / 0.021:5.1f}  {p:10d}   {m2:>18,.0f}{note}')
print('local count dimension between thresholds (Renyi-2):')
for (t1, p1), (t2, p2) in zip(zip(THS, pairs), zip(THS[1:], pairs[1:])):
    if p1 > 0 and p2 > 0: print(f'  {math.degrees(t1):5.2f}-{math.degrees(t2):5.2f} deg: d = {math.log(p2 / p1) / math.log(t2 / t1):4.1f}')
print('sector sizes', np.bincount(sec, minlength=20).tolist())
for k in range(3):
    items = sorted([(v, s1, s2) for (kk, s1, s2), v in sec_pairs.items() if kk == k], reverse=True)[:8]
    print(f'  theta={math.degrees(THS[k]):.2f} deg by sector:', ', '.join(f'({s1},{s2}):{v}' for v, s1, s2 in items) or 'none')
    items = sorted([(v, s1, s2) for (kk, s1, s2), v in lab_pairs.items() if kk == k], reverse=True)[:8]
    print(f'  theta={math.degrees(THS[k]):.2f} deg by WorldCover label:', ', '.join(f'({s1},{s2}):{v}' for v, s1, s2 in items) or 'none')
np.savez(a.out, pairs=pairs, ths=np.array(THS), sec=sec, centers=C, n=n)
if os.path.exists(ck): os.remove(ck)
