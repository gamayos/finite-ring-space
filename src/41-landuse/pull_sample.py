"""Deterministic labelled sample of the AlphaEarth field (chart-grade [approx]).

Frame data (all fixed, no entropy): dataset, year, bands, tiles, seed.
Labels: ESA WorldCover v200 (2021), 10 m, band 'Map'.
Output: sample_tiles.npz with X (n x 64 float64), y (n int), tile (n int), lon, lat.
"""
import ee, json, time, sys
import numpy as np

KEY = '/mnt/user-data/uploads/finite-universe-3/40-hyper-20260829/validation/agh-ml-2025-597ccb20ac59.json'
SA = json.load(open(KEY))['client_email']
ee.Initialize(ee.ServiceAccountCredentials(SA, KEY), project='agh-ml-2025')

DATASET = 'GOOGLE/SATELLITE_EMBEDDING/V1/ANNUAL'
YEAR = 2023
BANDS = [f'A{i:02d}' for i in range(64)]
SEED = 13
N_PER = 2000
TILES = {  # lon_min, lat_min (1x1 degree tiles); first six are the paper's E1 tiles
    'amazon':     (-61.0,  -4.0),
    'sahara':     ( 10.0,  22.0),
    'alps':       (  8.0,  46.0),
    'corn_belt':  (-94.0,  41.5),
    'java':       (110.0,  -7.6),
    'taiga':      ( 95.0,  60.0),
    'nile_delta': ( 30.5,  30.5),
    'sundarbans': ( 89.0,  21.7),
    'iberia':     ( -4.0,  38.0),
    'sahel':      ( -2.0,  13.5),
    'greenland':  (-51.0,  64.0),
    'kanto':      (139.5,  35.5),
    'pampas':     (-60.0, -35.0),
    'outback':    (133.0, -24.0),
}

img = (ee.ImageCollection(DATASET).filterDate(f'{YEAR}-01-01', f'{YEAR+1}-01-01')
       .mosaic().select(BANDS))
wc = ee.ImageCollection('ESA/WorldCover/v200').first().select('Map').rename('label')
stack = img.addBands(wc)

X, y, t, lon, lat = [], [], [], [], []
for k, (name, (x0, y0)) in enumerate(TILES.items()):
    geom = ee.Geometry.Rectangle([x0, y0, x0 + 1.0, y0 + 1.0])
    t0 = time.time()
    fc = stack.sample(region=geom, scale=10, numPixels=N_PER, seed=SEED, geometries=True)
    rows = fc.getInfo()['features']
    n = 0
    for f in rows:
        p = f['properties']
        if p.get('label') is None or any(p.get(b) is None for b in BANDS):
            continue
        X.append([p[b] for b in BANDS]); y.append(int(p['label'])); t.append(k)
        c = f['geometry']['coordinates']; lon.append(c[0]); lat.append(c[1])
        n += 1
    print(f'{name:11s} {n:5d} labelled samples  ({time.time()-t0:.1f}s)', flush=True)

X = np.array(X, dtype=np.float64); y = np.array(y); t = np.array(t)
np.savez('sample_tiles.npz', X=X, y=y, tile=t, lon=np.array(lon), lat=np.array(lat),
         tiles=np.array(list(TILES.keys())))
print('total', X.shape, 'classes', dict(zip(*np.unique(y, return_counts=True))))
