"""census_labels.py -- WorldCover 2021 v200 labels at the banked Americas census nodes (interactive point
sampling of the label image only; light compute). Output: census_02_labels.npz (label per node, -1 if none)."""
import ee, json, time, sys
import numpy as np
KEY = '/mnt/user-data/uploads/finite-universe-3/40-hyper-20260829/validation/agh-ml-2025-597ccb20ac59.json'
ee.Initialize(ee.ServiceAccountCredentials(json.load(open(KEY))['client_email'], KEY), project='agh-ml-2025')
c = np.load('census_02.npz'); lon = c['lon']; lat = c['lat']; n = len(lon)
wc = ee.ImageCollection('ESA/WorldCover/v200').first().select('Map')
labels = np.full(n, -1, dtype=np.int16)
B = 3000
t0 = time.time()
for a in range(0, n, B):
    idx = list(range(a, min(a + B, n)))
    fc = ee.FeatureCollection([ee.Feature(ee.Geometry.Point(float(lon[i]), float(lat[i])), {'i': i}) for i in idx])
    for attempt in range(3):
        try:
            res = wc.sampleRegions(collection=fc, scale=10, geometries=False).getInfo()['features']; break
        except Exception as e:
            print('retry', a, str(e)[:120], flush=True); time.sleep(10); res = []
    for f in res:
        p = f['properties']
        if p.get('Map') is not None: labels[p['i']] = int(p['Map'])
    print(f'{a + len(idx)}/{n} labelled so far {(labels >= 0).sum()} ({time.time() - t0:.0f}s)', flush=True)
np.savez('census_02_labels.npz', labels=labels)
u, k = np.unique(labels, return_counts=True); print(dict(zip(u.tolist(), k.tolist())))
