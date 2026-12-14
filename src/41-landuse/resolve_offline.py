#!/usr/bin/env python3
"""resolve_offline.py -- T37-A1 of the 41-landuse blueprint (decision D46-a, 12 December 2026): the RESOLVE Ecoregions 2017 biome
and ecoregion at every census node by point-in-polygon on the published shapefile (Dinerstein et al. 2017; Ecoregions2017.zip of
storage.googleapis.com/teow2016, 149,248,653 bytes), offline. The route of external_offline.py: no Earth Engine compute. The values
are cross-checked against the nodes external_resolve.py fetched through Earth Engine (the same dataset as the asset
RESOLVE/ECOREGIONS/2017) where both exist. Writes external_resolve.npz (lon, lat, biome, ecoregion, realm; -1 where no polygon
contains the node) keyed by the node order of census_03.npz / external_table.npz; the external table itself is not changed.
Usage: python3 resolve_offline.py <shapefile stem> <external_table.npz> [<ee partial npz> ...]
Chart-grade [approx] (the polygons as published); deterministic."""
import sys, time, numpy as np, shapefile, shapely
from shapely.geometry import shape
from shapely import STRtree
t0 = time.time()
stem, table = sys.argv[1], sys.argv[2]; partials = sys.argv[3:]
T = dict(np.load(table)); lon = T['lon']; lat = T['lat']; n = len(lon)
r = shapefile.Reader(stem, encoding='latin-1'); fields = [f[0] for f in r.fields][1:]; ib, ie, ir = fields.index('BIOME_NUM'), fields.index('ECO_ID'), fields.index('REALM')
geoms, biome, eco, realm = [], [], [], []
for k in range(r.numRecords):
    rec = r.record(k); g = shape(r.shape(k).__geo_interface__)
    geoms.append(g); biome.append(int(rec[ib])); eco.append(int(rec[ie])); realm.append(str(rec[ir]))
print(f'[{time.time()-t0:.0f} s] {len(geoms)} ecoregion polygons read; nodes {n}', flush=True)
tree = STRtree(geoms); pts = shapely.points(lon, lat)
out_b = np.full(n, -1, np.int16); out_e = np.full(n, -1, np.int16); out_r = np.full(n, '', dtype='<U12')
qi, gi = tree.query(pts, predicate='within')
print(f'[{time.time()-t0:.0f} s] {len(qi)} node-polygon containments ({len(np.unique(qi))} nodes)', flush=True)
# a node on a shared boundary may lie within two polygons: keep the first by polygon order (deterministic)
order = np.lexsort((gi, qi)); qi, gi = qi[order], gi[order]; first = np.concatenate([[True], qi[1:] != qi[:-1]])
qi, gi = qi[first], gi[first]
out_b[qi] = np.array(biome)[gi]; out_e[qi] = np.array(eco)[gi]; out_r[qi] = np.array(realm)[gi]
print(f'[{time.time()-t0:.0f} s] assigned {len(qi)} nodes; no polygon {int((out_b == -1).sum())}; biomes {np.unique(out_b[out_b > 0]).tolist()}', flush=True)
for p in partials:   # the Earth Engine cross-check
    q = np.load(p); m = q['biome'] != -2
    same_b = np.mean(q['biome'][m] == out_b[m]); same_e = np.mean(q['ecoregion'][m] == out_e[m])
    print(f'cross-check {p}: {m.sum()} nodes fetched through Earth Engine; biome agrees {same_b:.4f}, ecoregion {same_e:.4f}', flush=True)
np.savez_compressed('external_resolve.npz', lon=lon, lat=lat, biome=out_b, ecoregion=out_e, realm=out_r)
print(f'[{time.time()-t0:.0f} s] external_resolve.npz written (external_table.npz is not changed: the layer is a banked file of its own)', flush=True)
