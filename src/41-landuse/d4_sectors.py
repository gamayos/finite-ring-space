"""d4_sectors.py -- decision D4 on development data: fixed sector counts B in {6,8,10,12,16,24} (ten added under D-9, 11 December 2026) against
density-minimum boundaries, by prefix purity (exact and within one sector), cross-continent coherence of the
sector -> |lat| reading, populated sectors, and sector width in collision radii. Chart-grade [approx], (dev)."""
import numpy as np, math
from sklearn.decomposition import PCA
from sklearn.neighbors import KNeighborsClassifier, NearestNeighbors
THETA = 0.021
from design import merge_labels, load_census_02, NAMES   # D37-a (11 December 2026): ten classes, the census from its banked halves
names = NAMES
d = np.load('sample_tiles.npz'); Xt = d['X'] / np.linalg.norm(d['X'], axis=1, keepdims=True); yt = merge_labels(d['y']); lont = d['lon']; latt = d['lat']
c = load_census_02(); Xc = c['X'] / np.linalg.norm(c['X'], axis=1, keepdims=True); lonc = c['lon']; latc = c['lat']
yc = KNeighborsClassifier(n_neighbors=10).fit(Xt, yt).predict(Xc)
X = np.vstack([Xt, Xc]); y = np.concatenate([yt, yc]); lon = np.concatenate([lont, lonc]); lat = np.concatenate([latt, latc]); src = np.concatenate([np.zeros(len(Xt), int), np.ones(len(Xc), int)])
n = len(X); rs = np.random.RandomState(13)
def ph(Z): return np.arctan2(Z[:, 1], Z[:, 0])
# class frames (pooled) and phases
th = np.zeros(n); amp = np.zeros(n); frames = {}
for cls in np.unique(y):
    m = y == cls
    if m.sum() < 300: continue
    mu = X[m].mean(0); p = PCA(2, random_state=13).fit(X[m] - mu); Z = p.transform(X[m] - mu); th[m] = ph(Z); amp[m] = np.hypot(Z[:, 0], Z[:, 1]); frames[cls] = (mu, p)
ok = amp > 0
def density_minima_sectors(t, bw_deg=12, min_share=0.02):
    g = np.linspace(0, 2*np.pi, 360, endpoint=False); kappa = 1/math.radians(bw_deg)**2
    dens = np.array([np.mean(np.exp(kappa*(np.cos(g[i]-t)-1))) for i in range(360)])
    mins = [i for i in range(360) if dens[i] < dens[i-1] and dens[i] <= dens[(i+1) % 360]]
    # boundaries at minima; sectors = arcs between consecutive minima; drop boundaries that create sectors under min_share
    b = sorted(mins)
    if not b: return np.zeros(len(t), int), 1
    edges = np.array(b) * 2*np.pi/360
    sec = np.searchsorted(edges, t % (2*np.pi)) % len(edges)
    # merge small sectors into the neighbour with the lower boundary density
    while True:
        counts = np.bincount(sec, minlength=len(edges))
        small = np.nonzero(counts < min_share*len(t))[0]
        if len(small) == 0 or len(edges) <= 2: break
        k = small[0]; edges = np.delete(edges, k)  # remove the boundary starting sector k -> merges with previous
        sec = np.searchsorted(edges, t % (2*np.pi)) % len(edges)
    return sec, len(edges)
def sectors_fixed(t, B, origin=0.0): return np.floor(((t - origin) % (2*np.pi)) / (2*np.pi) * B).astype(int)
probe = rs.choice(np.nonzero(ok)[0], 3000, replace=False)
nn = NearestNeighbors(n_neighbors=11, metric='cosine').fit(X[ok]); idx_ok = np.nonzero(ok)[0]; _, N = nn.kneighbors(X[probe]); N = idx_ok[N[:, 1:]]
def evaluate(L2, B_of):
    same = (y[N] == y[probe][:, None])
    exact = np.mean(same & (L2[N] == L2[probe][:, None]))
    Bn = np.array([B_of[c_] for c_ in y[probe]])[:, None]
    adj = np.mean(same & (np.minimum((L2[N] - L2[probe][:, None]) % Bn, (L2[probe][:, None] - L2[N]) % Bn) <= 1))
    # cross-continent coherence for tree/grass/bare: per-sector median |lat| Americas census vs Old-World tiles
    coh = []
    for cls in (10, 30, 60):
        m = (y == cls) & ok; rA, rO = [], []
        for k in range(B_of[cls]):
            a = m & (L2 == k) & (src == 1); o = m & (L2 == k) & (src == 0) & (lon > -30)
            if a.sum() >= 40 and o.sum() >= 40: rA.append(np.median(np.abs(lat[a]))); rO.append(np.median(np.abs(lat[o])))
        if len(rA) >= 3: coh.append((np.corrcoef(rA, rO)[0, 1], np.mean(np.abs(np.array(rA) - np.array(rO))), len(rA)))
    return exact, adj, coh
print('rule                 | purity exact / within one | coherence tree, grass, bare (r, |dlat|, sectors on both continents) | populated sectors (tree/grass/crop/bare/water) | sector width in collision radii (tree)')
for B in (6, 8, 10, 12, 16, 24):
    L2 = np.full(n, -1); B_of = {}
    for cls, (mu, p) in frames.items():
        m = y == cls; L2[m] = sectors_fixed(th[m], B); B_of[cls] = B
    ex, ad, coh = evaluate(L2, B_of)
    pop = [len(np.unique(L2[(y == cls) & ok])) for cls in (10, 30, 40, 60, 80)]
    w = (2*np.pi/B) * amp[y == 10].mean() / THETA
    print(f'fixed B={B:2d}           | {ex:.3f} / {ad:.3f}          | ' + '; '.join(f'{r:.2f}, {dl:.0f}°, {k}' for r, dl, k in coh) + f' | {pop} | {w:.1f}')
L2 = np.full(n, -1); B_of = {}
for cls, (mu, p) in frames.items():
    m = y == cls; sec, Bc = density_minima_sectors(th[m]); L2[m] = sec; B_of[cls] = Bc
ex, ad, coh = evaluate(L2, B_of)
print(f'density minima       | {ex:.3f} / {ad:.3f}          | ' + '; '.join(f'{r:.2f}, {dl:.0f}°, {k}' for r, dl, k in coh) + f' | sectors per class: ' + ', '.join(f'{names[c_]}:{B_of[c_]}' for c_ in (10, 30, 40, 60, 80)))
# stability of density-minimum boundaries under resampling (bootstrap halves): how often does the sector count change?
changes = 0; trials = 20
for t_ in range(trials):
    half = rs.rand(n) < 0.5
    for cls in (10, 30, 40, 60, 80):
        m = (y == cls) & half; _, Bc = density_minima_sectors(th[m])
        if Bc != B_of[cls]: changes += 1
print(f'density-minimum sector count changes under half-sample resampling: {changes} of {trials*5} class-trials')
