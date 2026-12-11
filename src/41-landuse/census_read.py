"""census_read.py -- read the six exported census assets (0.2-degree grid, 2023 mosaic, one 10 m pixel
per node) into census_02.npz, then count collisions at the E7 thresholds. Chart-grade [approx]."""
import ee, json, time, math, sys
import numpy as np
KEY = '/mnt/user-data/uploads/finite-universe-3/40-hyper-20260829/validation/agh-ml-2025-597ccb20ac59.json'
ee.Initialize(ee.ServiceAccountCredentials(json.load(open(KEY))['client_email'], KEY), project='agh-ml-2025')
BANDS = [f'A{i:02d}' for i in range(64)]
X, lon, lat = [], [], []
tasks = json.load(open('census_tasks_boxes.json'))
done = [name for name, tid in tasks.items() if ee.data.getTaskStatus(tid)[0]['state'] == 'COMPLETED']
print(f'{len(done)} of {len(tasks)} box tasks completed', flush=True)
for name in done:
    fc = ee.FeatureCollection(f'projects/agh-ml-2025/assets/{name}')
    n = fc.size().getInfo(); print(f'{name}: {n} features', flush=True)
    if n == 0: continue
    lst = fc.toList(n)
    for off in range(0, n, 4000):
        for attempt in range(3):
            try:
                feats = ee.FeatureCollection(lst.slice(off, min(off+4000, n))).getInfo()['features']; break
            except Exception as e:
                print('retry', off, e); time.sleep(5)
        for f in feats:
            p = f['properties']
            if any(p.get(b) is None for b in BANDS): continue
            X.append([p[b] for b in BANDS]); c = f['geometry']['coordinates']; lon.append(c[0]); lat.append(c[1])
        print(f'  {off+len(feats)}/{n}', flush=True)
X = np.array(X, dtype=np.float64); lon = np.array(lon); lat = np.array(lat)
np.savez('census_02.npz', X=X, lon=lon, lat=lat, boxes=np.array(done))
print('census total', X.shape)
