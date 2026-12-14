"""hierarchy_structure.py -- the structure below the WorldCover level: within each WorldCover class the
class ring (fundamental phase, harmonic ladder, angular support, what it tracks, resolution in cells),
its coherence across continents (Americas census, pseudo-labelled by the 64-D kNN of the tiles, against
the Old-World tiles), the native arcs (density modes on the ring), and the second ring below it.
Chart-grade [approx]; deterministic."""
import numpy as np, math, itertools
from sklearn.decomposition import PCA
from sklearn.neighbors import KNeighborsClassifier
from scipy.linalg import subspace_angles

THETA = 0.021
from design import merge_labels, load_census_02, NAMES   # D37-a (11 December 2026): ten classes, the census from its banked halves
names = NAMES
d = np.load('sample_tiles.npz'); X = d['X'] / np.linalg.norm(d['X'], axis=1, keepdims=True); y = merge_labels(d['y']); lon = d['lon']; lat = d['lat']; tile = d['tile']; tiles = [str(t) for t in d['tiles']]
c = load_census_02(); Xc = c['X'] / np.linalg.norm(c['X'], axis=1, keepdims=True); lonc = c['lon']; latc = c['lat']
rs = np.random.RandomState(13)
# pseudo-labels for the census from the tile classifier (64-D kNN, 0.864 held-out accuracy on the tiles)
knn = KNeighborsClassifier(n_neighbors=10).fit(X, y); yc = knn.predict(Xc)
print('census pseudo-labels: ' + ', '.join(f'{names[k]}:{v}' for k, v in zip(*np.unique(yc, return_counts=True))))
old = lon > -30   # Old-World tiles (sahara, alps, java, taiga, nile, sundarbans, iberia, sahel, kanto, outback)

def ph(Z, j): return np.arctan2(Z[:, 2*j+1], Z[:, 2*j])
def ring(Xs, nplanes=4):
    mu = Xs.mean(0); pca = PCA(2*nplanes, random_state=13).fit(Xs - mu); Z = pca.transform(Xs - mu)
    return mu, pca, Z
def ladder(Z, label):
    th0 = ph(Z, 0); perm = rs.permutation(len(Z)); out = []
    for k in range(1, Z.shape[1]//2):
        best = max([(abs(np.mean(np.exp(1j*(ph(Z, k) - m*th0)))), m) for m in range(-6, 7) if m != 0])
        null = abs(np.mean(np.exp(1j*(ph(Z, k) - best[1]*th0[perm]))))
        out.append((k, best[1], best[0], null))
    return out
def support(th, bins=36):
    h = np.histogram(th % (2*np.pi), bins=bins, range=(0, 2*np.pi))[0]
    occ = h > max(3, 0.002*len(th));
    # longest run of empty bins on the circle
    e = np.concatenate([~occ, ~occ]); best = run = 0
    for v in e:
        run = run + 1 if v else 0; best = max(best, run)
    return occ.sum(), min(best, bins)
def modes(th, bw_deg=12):
    g = np.linspace(0, 2*np.pi, 360, endpoint=False); kappa = 1/math.radians(bw_deg)**2
    dens = np.array([np.mean(np.exp(kappa*(np.cos(g[i]-th)-1))) for i in range(360)])
    peaks = [i for i in range(360) if dens[i] > dens[i-1] and dens[i] > dens[(i+1) % 360] and dens[i] > 0.15*dens.max()]
    return len(peaks)

print('\n=== E1: the class ring within each WorldCover class (tiles pooled globally) ===')
class_frames = {}
for cls in np.unique(y):
    m = y == cls
    if m.sum() < 400: continue
    mu, pca, Z = ring(X[m]); th0 = ph(Z, 0); ev = pca.explained_variance_ratio_
    lad = ladder(Z, names[cls]); occ, gap = support(th0)
    r = np.hypot(Z[:, 0], Z[:, 1]).mean()
    trk_lat = max([(abs(np.mean(np.exp(1j*(th0 - k*np.radians(2*lat[m]))))), k) for k in (1, 2, 3)])
    trk_lon = max([(abs(np.mean(np.exp(1j*(th0 - k*np.radians(lon[m]))))), k) for k in (1, 2, 3)])
    # per-tile concentration of the class ring phase
    tile_res = [abs(np.mean(np.exp(1j*th0[tile[m] == t]))) for t in range(len(tiles)) if (tile[m] == t).sum() >= 40]
    nm = modes(th0)
    class_frames[cls] = (mu, pca)
    print(f'{names[cls]:9s} n={m.sum():5d} | ring plane variance {ev[0]+ev[1]:.2f} (next {ev[2]+ev[3]:.2f}) | ladder: ' +
          ' '.join(f'{k}:m={mm:+d} R={R:.2f}({nu:.2f})' for k, mm, R, nu in lad[:3]) +
          f' | support {occ}/36 bins, largest gap {gap} bins | tracks lat R={trk_lat[0]:.2f}(k={trk_lat[1]}) lon R={trk_lon[0]:.2f} | per-tile resultant median {np.median(tile_res):.2f} | '
          f'amplitude r={r:.2f} -> 2πr/θ_eff = {2*math.pi*r/THETA:.0f} cells | density modes {nm}')

print('\n=== E2: coherence of the class ring across continents (Americas census pseudo-labels vs Old-World tiles) ===')
for cls in (10, 30, 40, 60, 80):
    ma = yc == cls; mo = (y == cls) & old
    if ma.sum() < 400 or mo.sum() < 300: continue
    muA, pA, ZA = ring(Xc[ma]); muO, pO, ZO = ring(X[mo])
    PA, PO = pA.components_[:2].T, pO.components_[:2].T
    ang = np.degrees(subspace_angles(PA, PO))
    # cross reading: the Americas frame applied to Old-World pixels -- does its phase still carry class-internal structure?
    ZOa = pA.transform(X[mo] - muA); thOa = ph(ZOa, 0); thO = ph(ZO, 0)
    # agreement between the two frames' phases on the Old-World pixels: resultant of (thO - s*thOa - c) over s=+-1
    agree = max(abs(np.mean(np.exp(1j*(thO - s*thOa)))) for s in (1, -1))
    # does the Americas class ring track latitude in the Americas, and the Old-World one in the Old World?
    tA = max([abs(np.mean(np.exp(1j*(ph(ZA, 0) - k*np.radians(2*latc[ma]))))) for k in (1, 2, 3)])
    tO = max([abs(np.mean(np.exp(1j*(thO - k*np.radians(2*lat[mo]))))) for k in (1, 2, 3)])
    print(f'{names[cls]:9s} Americas n={ma.sum():6d}, Old World n={mo.sum():5d} | principal angles between class-ring planes {ang[0]:.0f}°,{ang[1]:.0f}° '
          f'(random 2-planes: ~87°) | phase agreement of the two frames on Old-World pixels {agree:.2f} | class ring tracks latitude: Americas {tA:.2f}, Old World {tO:.2f}')

print('\n=== E3: the second ring below the class ring (peel planes 0-1, re-fit within class, locking test) ===')
for cls in (10, 30, 40, 60, 80):
    m = y == cls; mu, pca, Z = ring(X[m], nplanes=4)
    R = (X[m] - mu) - Z[:, :4] @ pca.components_[:4]          # remove the class ring and its second-harmonic plane
    p2 = PCA(8, random_state=13).fit(R); Z2 = p2.transform(R); ev2 = p2.explained_variance_ratio_
    lad2 = ladder(Z2, names[cls]); perm = rs.permutation(len(Z2))
    # locking among the residual planes (best pair, permutation null)
    best = (0, 0, 0, 0, 0, 0, 0)
    for j, k in itertools.combinations(range(4), 2):
        for a in range(1, 4):
            for b in range(-3, 4):
                if b == 0: continue
                Rr = abs(np.mean(np.exp(1j*(a*ph(Z2, j) - b*ph(Z2, k))))); Rp = abs(np.mean(np.exp(1j*(a*ph(Z2, j) - b*ph(Z2[perm], k)))))
                if Rr - Rp > best[0]: best = (Rr - Rp, Rr, Rp, j, k, a, b)
    th2 = ph(Z2, 0); tile_res = [abs(np.mean(np.exp(1j*th2[tile[m] == t]))) for t in range(len(tiles)) if (tile[m] == t).sum() >= 40]
    print(f'{names[cls]:9s} residual variance of its top plane {ev2[0]+ev2[1]:.2f} | best residual locking ({best[3]},{best[4]};{best[5]},{best[6]}) excess {best[0]:.2f} (R {best[1]:.2f}, null {best[2]:.2f}) | '
          f'ladder vs residual theta_0: ' + ' '.join(f'{k}:m={mm:+d} R={Rv:.2f}({nu:.2f})' for k, mm, Rv, nu in lad2[:2]) + f' | per-tile resultant median {np.median(tile_res):.2f}')
np.savez('class_frames.npz', **{f'mu_{k}': v[0] for k, v in class_frames.items()}, **{f'comp_{k}': v[1].components_ for k, v in class_frames.items()})
