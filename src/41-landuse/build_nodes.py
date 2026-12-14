"""build_nodes.py -- assemble the labelled development node file for T11 (dev rehearsal):
the fourteen tiles (src = 0, WorldCover label sampled with the embedding, pull_sample.py) and the Americas
census (src = 1, one 10 m pixel per 0.2-degree node, WorldCover label fetched post hoc by census_labels.py).
Nodes without a WorldCover label (-1) are dropped. Also reports the agreement of the earlier kNN pseudo-labels
with the fetched labels. Output: nodes_dev_labelled.npz (X, y, lon, lat, src)."""
import numpy as np, os
from design import merge_labels   # D37-a: mangroves (95) merged into herbaceous wetland (90)
t = np.load('sample_tiles.npz', allow_pickle=True)
if os.path.exists('census_02.npz'):
    c = np.load('census_02.npz')
else:   # the banked halves (validation/census_02_part1.npz, part2) reconstruct the census exactly
    p1, p2 = np.load('census_02_part1.npz'), np.load('census_02_part2.npz')
    c = {k: np.concatenate([p1[k], p2[k]]) for k in ('X', 'lon', 'lat')}
lab = np.load('census_02_labels.npz')['labels']
keep = lab >= 0
print('census nodes', len(lab), 'labelled', int(keep.sum()), 'unlabelled', int((~keep).sum()))
u, k = np.unique(lab[keep], return_counts=True); print('census label counts', dict(zip(u.tolist(), k.tolist())))
u, k = np.unique(t['y'], return_counts=True); print('tile label counts', dict(zip(u.tolist(), k.tolist())))
try:
    p = np.load('nodes_dev_pseudo.npz', allow_pickle=True); yp = p['y'][p['src'] == 1]
    a = (yp[keep] == lab[keep]).mean(); print(f'pseudo-label agreement with WorldCover on the census: {a:.3f}')
    for cls in np.unique(lab[keep]):
        m = lab[keep] == cls; print(f'  class {cls:3d}: n {m.sum():6d}  pseudo agrees {(yp[keep][m] == cls).mean():.3f}')
except FileNotFoundError:
    pass
X = np.concatenate([t['X'].astype(np.float32), c['X'][keep].astype(np.float32)])
y = merge_labels(np.concatenate([t['y'].astype(int), lab[keep].astype(int)]))
lon = np.concatenate([t['lon'], c['lon'][keep]]); lat = np.concatenate([t['lat'], c['lat'][keep]])
src = np.concatenate([np.zeros(len(t['y']), int), np.ones(int(keep.sum()), int)])
np.savez('nodes_dev_labelled.npz', X=X, y=y, lon=lon, lat=lat, src=src)
print('nodes_dev_labelled.npz', X.shape)
