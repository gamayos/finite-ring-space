"""external_sample.py -- T29 of the 41-landuse blueprint: the external table at every census node (protocol F2), by interactive point
sampling in batches of 3,000 nodes (the route of census_labels_global.py; light compute, resumable, sharded).  Decisions D25-a (GLAD
2020 canopy height, 30 m) and D26-a (LUCAS 2022 microdata, offline) of 9 December 2026.
Passes (one image each, sampled at every node of census_03.npz; a value of -2 means not yet fetched, -1 no data):
  static : corine  COPERNICUS/CORINE/V20/100m/2018 'landcover' (level-3 code, 100 m)
           cdl     USDA/NASS/CDL/2023 'cropland' (30 m, conterminous US)
           gsw     JRC/GSW1_4/GlobalSurfaceWater 'seasonality' (months, 30 m)
           ghsl    JRC/GHSL/P2023A/GHS_BUILT_C/2018 'built_characteristics' (10 m)
           loss    UMD/hansen/global_forest_change_2023_v1_11 'lossyear' (0 none, 1-23 = 2001-2023; 30 m; the protocol's version)
           loss13  UMD/hansen/global_forest_change_2025_v1_13 'lossyear' (1-25 = 2001-2025; the current version, for the 2024 loss of S3)
           wc2020  ESA/WorldCover/v100/2020 'Map' (10 m; the stable-cover rule of S3)
           height  projects/glad/GLCLU2020/Forest_height_2020 (metres, 30 m; D25-a)
           cv18    1 inside the eighteen Central Valley counties of D8 (TIGER/2018/Counties), else 0
  dw2022, dw2023, dw2024 : GOOGLE/DYNAMICWORLD/V1 annual mode of 'label' (0-8); dw2023 also the annual mean of the nine class
           probabilities (water, trees, grass, flooded_vegetation, crops, shrub_and_scrub, built, bare, snow_and_ice).
The Koeppen-Geiger map (Beck et al. 2018), the Sacks et al. 2010 crop calendar and the LUCAS 2022 points are sampled offline by
external_offline.py, and the LUCAS 2022 points by external_lucas.py.  --finish merges every pass and shard, external_offline.npz and
external_lucas.npz into external_table.npz (keyed by the node order of census_03.npz).
Usage: python3 external_sample.py --key <service-account.json> --pass static [--batches 3] [--shard i/S] [--budget 150] [--finish]
Chart-grade [approx]; deterministic (the node order of census_03.npz; the Earth Engine assets at their stated versions)."""
import argparse, json, time, sys, glob
import numpy as np

CV18 = ['Shasta', 'Tehama', 'Glenn', 'Butte', 'Colusa', 'Sutter', 'Yuba', 'Yolo', 'Sacramento', 'Solano', 'San Joaquin', 'Stanislaus',
        'Merced', 'Madera', 'Fresno', 'Kings', 'Tulare', 'Kern']
DWP = ['water', 'trees', 'grass', 'flooded_vegetation', 'crops', 'shrub_and_scrub', 'built', 'bare', 'snow_and_ice']
BANDS = {'static': ['corine', 'cdl', 'gsw', 'ghsl', 'loss', 'loss13', 'wc2020', 'height', 'cv18'],
         'dw2022': ['dw2022'], 'dw2023': ['dw2023'] + ['p_' + b for b in DWP], 'dw2024': ['dw2024']}
FLOAT = {'height'} | {'p_' + b for b in DWP}

def image(ee, which):
    if which == 'static':
        counties = ee.FeatureCollection('TIGER/2018/Counties').filter(ee.Filter.eq('STATEFP', '06')).filter(ee.Filter.inList('NAME', CV18))
        cv = ee.Image(0).byte().paint(counties, 1).rename('cv18')
        return (ee.Image('COPERNICUS/CORINE/V20/100m/2018').select('landcover').rename('corine')
                .addBands(ee.Image('USDA/NASS/CDL/2023').select('cropland').rename('cdl'))
                .addBands(ee.Image('JRC/GSW1_4/GlobalSurfaceWater').select('seasonality').rename('gsw'))
                .addBands(ee.Image('JRC/GHSL/P2023A/GHS_BUILT_C/2018').select('built_characteristics').rename('ghsl'))
                .addBands(ee.Image('UMD/hansen/global_forest_change_2023_v1_11').select('lossyear').rename('loss'))
                .addBands(ee.Image('UMD/hansen/global_forest_change_2025_v1_13').select('lossyear').rename('loss13'))
                .addBands(ee.Image('ESA/WorldCover/v100/2020').select('Map').rename('wc2020'))
                .addBands(ee.Image('projects/glad/GLCLU2020/Forest_height_2020').rename('height'))
                .addBands(cv))
    year = int(which[2:]); col = ee.ImageCollection('GOOGLE/DYNAMICWORLD/V1').filterDate(f'{year}-01-01', f'{year + 1}-01-01')
    img = col.select('label').reduce(ee.Reducer.mode()).rename(which)
    if year == 2023:
        img = img.addBands(col.select(DWP).mean().rename(['p_' + b for b in DWP]))
    return img

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--key', required=True); ap.add_argument('--pass', dest='which', default='static', choices=list(BANDS))
    ap.add_argument('--batches', type=int, default=3); ap.add_argument('--budget', type=float, default=150.0, help='seconds; no new batch starts after it')
    ap.add_argument('--census', default='census_03.npz'); ap.add_argument('--shard', default=None, help='i/S: this invocation fetches the nodes of rank i mod S')
    ap.add_argument('--finish', action='store_true'); ap.add_argument('--tilescale', type=int, default=4); ap.add_argument('--batch-size', type=int, default=3000); a = ap.parse_args()
    c = np.load(a.census); lon = c['lon']; lat = c['lat']; n = len(lon); t0 = time.time()
    if a.finish:
        out = {}
        for which, bands in BANDS.items():
            for f in sorted(glob.glob(f'external_{which}_partial*.npz')):
                q = np.load(f)
                for b in bands:
                    cur = out.get(b, np.full(n, -2, np.float32 if b in FLOAT else np.int16)); v = q[b]
                    out[b] = np.where((cur == -2) & (v != -2), v, cur).astype(cur.dtype)
        for extra in ('external_offline.npz', 'external_lucas.npz'):
            try:
                q = np.load(extra)
                for kk in q.files:
                    if kk not in ('lon', 'lat'): out[kk] = q[kk]
            except FileNotFoundError: print(f'{extra} absent; not merged')
        np.savez_compressed('external_table.npz', lon=lon, lat=lat, **out)
        print('external_table.npz: ' + '; '.join(f"{b} {(v != -2).sum()} fetched, {(v == -1).sum()} no data" for b, v in out.items())); return
    bands = BANDS[a.which]; mine = f'external_{a.which}_partial' + ('' if a.shard is None else f'_s{a.shard.split("/")[0]}') + '.npz'
    done = np.zeros(n, bool)
    for f in sorted(glob.glob(f'external_{a.which}_partial*.npz')):
        done |= np.load(f)[bands[0]] != -2
    try: part = dict(np.load(mine))
    except FileNotFoundError: part = {b: np.full(n, -2, np.float32 if b in FLOAT else np.int16) for b in bands}
    mask = np.ones(n, bool)
    if a.shard:
        i, S = (int(v) for v in a.shard.split('/')); mask[:] = False; mask[i::S] = True
    todo = np.flatnonzero(~done & mask)
    print(f'pass {a.which}: census {n}; fetched {done.sum()}; this shard to fetch {len(todo)}', flush=True)
    if len(todo) == 0: return
    import ee
    key = json.load(open(a.key)); ee.Initialize(ee.ServiceAccountCredentials(key['client_email'], a.key), project='agh-ml-2025')
    img = image(ee, a.which); B = a.batch_size
    for b in range(a.batches):
        if time.time() - t0 > a.budget: break
        todo = np.flatnonzero(~done & mask)
        if len(todo) == 0: break
        idx = todo[:B]
        fc = ee.FeatureCollection([ee.Feature(ee.Geometry.Point(float(lon[i]), float(lat[i])), {'i': int(i)}) for i in idx])
        res = None
        for attempt in range(3):
            try:
                res = img.reduceRegions(collection=fc, reducer=ee.Reducer.first(), scale=10, tileScale=a.tilescale).getInfo()['features']; break
            except Exception as e:
                print(f'  retry {attempt}: {str(e)[:120]}', flush=True); time.sleep(10)
        if res is None: break
        got = {f['properties']['i']: f['properties'] for f in res}
        for i in idx:
            p = got.get(int(i), {})
            for bd in bands:
                v = p.get(bd, p.get('first') if len(bands) == 1 else None); part[bd][i] = -1 if v is None else v   # a one-band reduceRegions names its output 'first'
            done[i] = True
        np.savez(mine, **part)
        print(f'  batch {b + 1}: {len(idx)} nodes; fetched {done.sum()}/{n} ({time.time() - t0:.0f}s)', flush=True)
    print(f'remaining in this shard: {int((~done & mask).sum())}; in the pass: {int((~done).sum())}')

if __name__ == '__main__':
    main()
