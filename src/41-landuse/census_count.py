"""census_count.py -- collision census on census_02.npz: pairs within theta at the E7 thresholds,
Renyi-2 support, count dimension, and the sector-conditioned split. Chart-grade [approx]."""
import numpy as np, math, sys, time
from sklearn.cluster import KMeans
from design import load_census_02   # D37-a: the census from its banked halves
d = load_census_02(); X = d['X']; lon = d['lon']; lat = d['lat']
X = X / np.linalg.norm(X, axis=1, keepdims=True); n = len(X)
THS = [0.021, 0.0265, 0.04, 0.05, 0.06, 0.08, 0.10, 0.12, 0.18, 0.27]
CTH = [math.cos(t) for t in THS]
# sectors: k-means K=20 on the census itself (seeded), to condition the collisions
km = KMeans(n_clusters=20, n_init=2, random_state=13).fit(X[np.random.RandomState(13).choice(n, min(n, 60000), replace=False)])
sec = km.predict(X)
pairs = np.zeros(len(THS), dtype=np.int64); same_sec = np.zeros(len(THS), dtype=np.int64)
sec_pairs = {}
t0 = time.time()
for a in range(0, n, 1000):
    D = X[a:a+1000] @ X.T
    for r in range(D.shape[0]):
        i = a + r
        row = D[r, i+1:]
        sel = np.nonzero(row >= CTH[-1])[0]
        if len(sel):
            vals = row[sel]; js = sel + i + 1
            for k, c in enumerate(CTH):
                m = vals >= c
                pairs[k] += int(m.sum())
                if k <= 2 and m.any():
                    for j in js[m]:
                        key = (k, int(sec[i]), int(sec[j])); sec_pairs[key] = sec_pairs.get(key, 0) + 1
    if a % 20000 == 0: print(f'  {a}/{n} ({time.time()-t0:.0f}s)', flush=True)
tot = n * (n - 1) / 2
print(f'[CENSUS 0.2 deg] n = {n}, pairs = {tot:,.0f}')
print('theta(deg)  cells  collision-pairs    Renyi-2 support')
for t, p in zip(THS, pairs):
    m2 = tot / max(p, 1); note = ' (lower bound)' if p == 0 else ''
    print(f'  {math.degrees(t):6.2f}  {t/0.021:5.1f}  {p:10d}   {m2:>18,.0f}{note}')
print('local count dimension between thresholds (Renyi-2):')
for (t1, p1), (t2, p2) in zip(zip(THS, pairs), zip(THS[1:], pairs[1:])):
    if p1 > 0 and p2 > 0: print(f'  {math.degrees(t1):5.2f}-{math.degrees(t2):5.2f} deg: d = {math.log(p2/p1)/math.log(t2/t1):4.1f}')
print('collision pairs at the three finest thresholds by sector (sector, sector): count; sector sizes:')
sizes = np.bincount(sec, minlength=20); print('  sector sizes', sizes.tolist())
for k in range(3):
    items = sorted([(v, s1, s2) for (kk, s1, s2), v in sec_pairs.items() if kk == k], reverse=True)[:8]
    print(f'  theta={math.degrees(THS[k]):.2f} deg:', ', '.join(f'({s1},{s2}):{v}' for v, s1, s2 in items))
# sector centroid description: mean lat and the fraction of nodes in the driest band (proxy): report centroid cosines
C = km.cluster_centers_ / np.linalg.norm(km.cluster_centers_, axis=1, keepdims=True)
np.savez('census_count.npz', pairs=pairs, ths=np.array(THS), sec=sec, centers=C)
