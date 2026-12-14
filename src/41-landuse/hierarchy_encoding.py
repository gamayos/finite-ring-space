"""hierarchy_encoding.py -- the prototype register: L1 = WorldCover class, L2 = sector of the class ring
(phase of the class's top eigenplane, frame fitted on the pooled sample), L3 = sector of the next ring
(phase of the top plane of the residual after the class ring and its harmonic plane are removed), tail =
residual quantiser code.  Measured properties: prefix purity of 64-D neighbourhoods, the ring property
(sector-centroid cosine against sector distance), resolution per level, and cross-continent coherence
of the L2 sectors (same sector -> same latitude band on both continents).  Chart-grade [approx]."""
import numpy as np, math
from sklearn.decomposition import PCA
from sklearn.neighbors import KNeighborsClassifier, NearestNeighbors
from sklearn.cluster import KMeans
from design import B2, B3, K_TAIL, CLASSES, NAMES, merge_labels, load_census_02   # D37-a (11 December 2026): the decimal register; B2 = B3 = 12, 32 codes, eleven classes before it (D4)
THETA = 0.021
names = NAMES
d = np.load('sample_tiles.npz'); Xt = d['X'] / np.linalg.norm(d['X'], axis=1, keepdims=True); yt = merge_labels(d['y']); lont = d['lon']; latt = d['lat']
c = load_census_02(); Xc = c['X'] / np.linalg.norm(c['X'], axis=1, keepdims=True); lonc = c['lon']; latc = c['lat']
yc = KNeighborsClassifier(n_neighbors=10).fit(Xt, yt).predict(Xc)
X = np.vstack([Xt, Xc]); y = np.concatenate([yt, yc]); lon = np.concatenate([lont, lonc]); lat = np.concatenate([latt, latc])
src = np.concatenate([np.zeros(len(Xt), int), np.ones(len(Xc), int)])       # 0 = tiles (global, labelled), 1 = Americas census (pseudo-labelled)
n = len(X); rs = np.random.RandomState(13)
def ph(Z, j): return np.arctan2(Z[:, 2*j+1], Z[:, 2*j])
L2 = np.full(n, -1); L3 = np.full(n, -1); tail = np.full(n, -1); th2 = np.zeros(n); r2 = np.zeros(n); frames = {}
for cls in np.unique(y):
    m = y == cls
    if m.sum() < 300: continue
    mu = X[m].mean(0); p = PCA(8, random_state=13).fit(X[m] - mu); Z = p.transform(X[m] - mu)
    t2 = ph(Z, 0); L2[m] = np.floor((t2 % (2*np.pi)) / (2*np.pi) * B2).astype(int); th2[m] = t2; r2[m] = np.hypot(Z[:, 0], Z[:, 1])
    R = (X[m] - mu) - Z[:, :4] @ p.components_[:4]
    p3 = PCA(4, random_state=13).fit(R); Z3 = p3.transform(R); t3 = ph(Z3, 0); L3[m] = np.floor((t3 % (2*np.pi)) / (2*np.pi) * B3).astype(int)
    R3 = R - Z3[:, :2] @ p3.components_[:2]
    km = KMeans(n_clusters=K_TAIL, n_init=2, random_state=13).fit(R3[rs.choice(m.sum(), min(m.sum(), 8000), replace=False)]); tail[m] = km.predict(R3)
    frames[cls] = (mu, p, p3)
ok = L2 >= 0
print(f'encoded {ok.sum()} of {n} pixels (classes with >= 300 pixels); digits: L1 ({len(CLASSES)} classes) . L2 ({B2} sectors) . L3 ({B3} sectors) . tail ({K_TAIL} codes)')

# --- prefix purity of 64-D neighbourhoods
probe = rs.choice(np.nonzero(ok)[0], 3000, replace=False)
nn = NearestNeighbors(n_neighbors=11, metric='cosine').fit(X[ok]); idx_ok = np.nonzero(ok)[0]
_, N = nn.kneighbors(X[probe]); N = idx_ok[N[:, 1:]]
same1 = np.mean(y[N] == y[probe][:, None]); same2 = np.mean((y[N] == y[probe][:, None]) & (L2[N] == L2[probe][:, None]))
same3 = np.mean((y[N] == y[probe][:, None]) & (L2[N] == L2[probe][:, None]) & (L3[N] == L3[probe][:, None]))
same4 = np.mean((y[N] == y[probe][:, None]) & (L2[N] == L2[probe][:, None]) & (L3[N] == L3[probe][:, None]) & (tail[N] == tail[probe][:, None]))
adj2 = np.mean((y[N] == y[probe][:, None]) & (np.minimum((L2[N] - L2[probe][:, None]) % B2, (L2[probe][:, None] - L2[N]) % B2) <= 1))
print(f'10-NN prefix purity: L1 {same1:.3f} | L1.L2 {same2:.3f} (L2 within one sector either way: {adj2:.3f}) | L1.L2.L3 {same3:.3f} | with tail code {same4:.3f}')

# --- the ring property at L2: sector-centroid cosine against sector distance, per class, averaged
print(f'ring property at L2 (mean cosine between sector centroids at sector distance 1..{B2 // 2}; ring => decreasing):')
for cls in (10, 30, 40, 60, 80):
    m = (y == cls) & ok
    C = []; occ = []
    for k in range(B2):
        mk = m & (L2 == k)
        if mk.sum() >= 30:
            v = X[mk].mean(0); C.append(v / np.linalg.norm(v)); occ.append(k)
    C = np.array(C); occ = np.array(occ)
    row = []
    for dlt in range(1, B2 // 2 + 1):
        vals = [C[i] @ C[j] for i in range(len(occ)) for j in range(len(occ)) if min((occ[i]-occ[j]) % B2, (occ[j]-occ[i]) % B2) == dlt]
        row.append(f'{np.mean(vals):.2f}' if vals else ' -- ')
    amp = r2[m].mean()
    print(f'  {names[cls]:6s} occupied sectors {len(occ)}/{B2}: ' + ' '.join(row) + f' | ring amplitude {amp:.2f} -> {2*math.pi*amp/THETA:.0f} cells; sector width {360 / B2:.0f} deg = {2 * math.pi / B2 * amp / THETA:.1f} collision radii')

# --- cross-continent coherence of the L2 sectors: same sector -> same latitude band?
print('cross-continent coherence at L2 (pooled frame): per sector, median |lat| on the Americas census vs the Old-World tiles')
for cls in (10, 30, 40, 60):
    m = (y == cls) & ok; rowsA, rowsO = [], []
    for k in range(B2):
        a = m & (L2 == k) & (src == 1); o = m & (L2 == k) & (src == 0) & (lon > -30)
        if a.sum() >= 40 and o.sum() >= 40:
            rowsA.append(np.median(np.abs(lat[a]))); rowsO.append(np.median(np.abs(lat[o])))
    if len(rowsA) >= 4:
        rA, rO = np.array(rowsA), np.array(rowsO)
        print(f'  {names[cls]:6s} sectors with both continents: {len(rA)}; |lat| Americas vs Old World per sector: ' +
              ', '.join(f'{a:.0f}/{o:.0f}' for a, o in zip(rA, rO)) + f' | corr {np.corrcoef(rA, rO)[0,1]:.2f}, mean |diff| {np.mean(np.abs(rA-rO)):.0f} deg')
    else:
        print(f'  {names[cls]:6s} fewer than 4 sectors populated on both continents ({len(rowsA)})')

# --- what the L2 sector means physically: sector vs latitude band on the census (continuous coverage), per class
print('L2 sector against latitude on the Americas census (circular-linear association: resultant of theta_2 - k*2*lat):')
for cls in (10, 30, 40, 60, 80):
    m = (y == cls) & ok & (src == 1)
    best = max([(abs(np.mean(np.exp(1j*(th2[m] - k*np.radians(2*lat[m]))))), k) for k in (1, 2, 3)])
    print(f'  {names[cls]:6s} n={m.sum()}: R={best[0]:.2f} at k={best[1]}; sector occupancy ({B2}): ' + ' '.join(f'{(L2[m]==k).mean():.2f}' for k in range(B2)))
np.savez('hierarchy_codes.npz', y=y, L2=L2, L3=L3, tail=tail, src=src, lon=lon, lat=lat)
