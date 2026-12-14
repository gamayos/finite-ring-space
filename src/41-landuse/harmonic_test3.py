"""harmonic_test3.py -- what the fundamental phase theta_0 is: its relation to longitude, latitude, land
cover and the second eigenplane; the harmonic ladder across the top eigenplanes; the share of the pairing
carried by the harmonic part.  Chart-grade [approx]."""
import numpy as np, math, itertools
from sklearn.decomposition import PCA
from design import merge_labels, load_census_02, NAMES   # D37-a (11 December 2026): ten classes, the census from its banked halves
d = np.load('sample_tiles.npz'); X = d['X'] / np.linalg.norm(d['X'], axis=1, keepdims=True); y = merge_labels(d['y']); lon = d['lon']; lat = d['lat']; tile = d['tile']
c = load_census_02(); Xc = c['X'] / np.linalg.norm(c['X'], axis=1, keepdims=True); lonc = c['lon']; latc = c['lat']
names = NAMES
pca = PCA(64, random_state=13).fit(X); ev = pca.explained_variance_ratio_
def ph(Z, j): return np.arctan2(Z[:, 2*j+1], Z[:, 2*j])
def amp(Z, j): return np.hypot(Z[:, 2*j+1], Z[:, 2*j])
Z = pca.transform(X); Zc = pca.transform(Xc)
th0 = ph(Z, 0); th0c = ph(Zc, 0)
print('variance shares of eigenplanes 0..5: ' + ', '.join(f'{ev[2*j]+ev[2*j+1]:.3f}' for j in range(6)))
# relation to longitude/latitude: resultant of theta_0 - m * (2 pi lon/360)
for m in (1, 2, 3, 4):
    print(f'  m={m}: |mean exp(i(theta0 - m*lon))| tiles {abs(np.mean(np.exp(1j*(th0 - m*np.radians(lon))))):.3f}, census {abs(np.mean(np.exp(1j*(th0c - m*np.radians(lonc))))):.3f}; '
          f'lat: tiles {abs(np.mean(np.exp(1j*(th0 - m*np.radians(2*lat))))):.3f}, census {abs(np.mean(np.exp(1j*(th0c - m*np.radians(2*latc))))):.3f}')
# distribution of theta_0 by class: circular mean and resultant per class
print('theta_0 by class (circular mean deg, resultant, n):')
for cls in np.unique(y):
    m = y == cls; z = np.mean(np.exp(1j*th0[m])); print(f'  {names[cls]:9s} {math.degrees(np.angle(z)):7.1f}  R={abs(z):.2f}  n={m.sum()}')
print('theta_0 by tile (circular mean deg, resultant):')
for t, name in enumerate(d['tiles']):
    m = tile == t; z = np.mean(np.exp(1j*th0[m])); print(f'  {str(name):11s} {math.degrees(np.angle(z)):7.1f}  R={abs(z):.2f}')
# harmonic ladder: for each plane k, the best integer relation theta_k ~ m*theta_0 (excess over permutation null)
rs = np.random.RandomState(13); perm = rs.permutation(len(X))
print('harmonic ladder against theta_0 (tiles): plane k -> best m with resultant of (theta_k - m theta_0), permutation null:')
for k in range(1, 8):
    thk = ph(Z, k)
    best = max(((abs(np.mean(np.exp(1j*(thk - m*th0)))), m) for m in range(-6, 7) if m != 0))
    null = abs(np.mean(np.exp(1j*(thk - best[1]*th0[perm]))))
    print(f'  plane {k}: m={best[1]:+d}, R={best[0]:.3f} (null {null:.3f}); amplitude {amp(Z,k).mean():.3f}')
# does the harmonic part carry the pairing? fit theta_1 = 2 theta_0 + c, reconstruct planes 0,1 from theta_0 and the
# class-mean amplitudes; correlation of the reconstructed 4-D pairing with the full pairing
c1 = np.angle(np.mean(np.exp(1j*(ph(Z, 1) - 2*th0))))
r0, r1 = amp(Z, 0), amp(Z, 1)
H = np.stack([r0*np.cos(th0), r0*np.sin(th0), r1*np.cos(2*th0 + c1), r1*np.sin(2*th0 + c1)], 1)
idx = rs.choice(len(X), 3000, replace=False)
full = (X[idx] @ X[idx].T)[np.triu_indices(3000, 1)]
harm = (H[idx] @ H[idx].T)[np.triu_indices(3000, 1)]
top4 = (Z[idx, :4] @ Z[idx, :4].T)[np.triu_indices(3000, 1)]
print(f'pairing carried: corr(full cosine, top-4-PC pairing) = {np.corrcoef(full, top4)[0,1]:.3f}; corr(full, harmonic reconstruction from theta_0 alone) = {np.corrcoef(full, harm)[0,1]:.3f}; '
      f'corr(top-4, harmonic) = {np.corrcoef(top4, harm)[0,1]:.3f}')
