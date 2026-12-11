"""external_export.py -- T29, the Dynamic World passes as table exports (the interactive route takes ~140 s per 3,000 nodes for the
annual mode; an export runs server-side without the shell's time limit).  For a year Y the image is the annual mode of the
'label' band of GOOGLE/DYNAMICWORLD/V1 over Y (and, for 2023, the annual mean of the nine class probabilities), sampled by
reduceRegions(first, scale 10) at the census nodes in chunks of --chunk nodes, each chunk one table asset
projects/agh-ml-2025/assets/ring_census_ext_<pass>_<k>.  --start begins the tasks; --status lists them; --read pages every
finished asset back into external_<pass>_partial_export.npz (merged by external_sample.py --finish).
Usage: python3 external_export.py --key <json> --pass dw2022 --start | --status | --read | --cancel ready|all   [--chunk 10000]
Chunks of 50,000 nodes failed out of memory under the project's restricted mode (9 December, dw2022_0, dw2022_1); decision D28-a resubmitted
in chunks of 10,000, named ring_census_ext_<pass>_10k_<k>.  Those 86 tasks dropped the point geometry before the export and every one that
ran (42 of dw2024, 9-11 December) failed at the write step with 'Unable to export features with null geometry' after its computation
(about 17,000 EECU-s each, 722,000 in all, nothing banked); the geometry is now kept.  Resubmission on the author's word (D29)."""
import argparse, json, time, sys
import numpy as np
from external_sample import image, BANDS, FLOAT

ROOT = 'projects/agh-ml-2025/assets/'

def tname(which, chunk, k):
    return f'ring_census_ext_{which}_{k}' if chunk == 50000 else f'ring_census_ext_{which}_{chunk // 1000}k_{k}'

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--key', required=True); ap.add_argument('--pass', dest='which', required=True)
    ap.add_argument('--census', default='census_03.npz'); ap.add_argument('--chunk', type=int, default=50000)
    ap.add_argument('--start', action='store_true'); ap.add_argument('--status', action='store_true'); ap.add_argument('--read', action='store_true')
    ap.add_argument('--cancel', default=None, choices=['ready', 'all'], help='cancel this pass\'s queued (ready) or all unfinished tasks')
    ap.add_argument('--only', default=None, help='comma-separated chunk indices'); a = ap.parse_args()
    c = np.load(a.census); lon = c['lon']; lat = c['lat']; n = len(lon); bands = BANDS[a.which]
    import ee
    key = json.load(open(a.key)); ee.Initialize(ee.ServiceAccountCredentials(key['client_email'], a.key), project='agh-ml-2025')
    chunks = list(range(0, n, a.chunk)); sel = set(int(x) for x in a.only.split(',')) if a.only else None
    if a.start:
        img = image(ee, a.which)
        for k, s in enumerate(chunks):
            if sel is not None and k not in sel: continue
            idx = range(s, min(s + a.chunk, n))
            pts = ee.List([[float(lon[i]), float(lat[i]), int(i)] for i in idx])   # one list, serialised as plain JSON; the features are built server-side
            fc = ee.FeatureCollection(pts.map(lambda t: ee.Feature(ee.Geometry.Point([ee.List(t).get(0), ee.List(t).get(1)]), {'i': ee.List(t).get(2)})))
            out = img.reduceRegions(collection=fc, reducer=ee.Reducer.first(), scale=10, tileScale=4)   # the point geometry is kept: an asset export refuses a null geometry (the failure of 9-11 December, 42 tasks, 722,000 EECU-s)
            name = tname(a.which, a.chunk, k)
            t = ee.batch.Export.table.toAsset(collection=out, description=name, assetId=ROOT + name); t.start()
            print(f'started {name}: {t.id} ({len(idx)} nodes)', flush=True)
        return
    if a.cancel:
        n_c = 0
        for t in ee.batch.Task.list()[:200]:
            d = t.status(); desc = d.get('description', '')
            if desc.startswith(f'ring_census_ext_{a.which}_') and (d['state'] == 'READY' or (a.cancel == 'all' and d['state'] == 'RUNNING')):
                t.cancel(); n_c += 1; print('cancelled', desc, d['state'])
        print(f'{n_c} tasks cancelled'); return
    if a.status:
        for t in ee.batch.Task.list()[:200]:
            d = t.status(); desc = d.get('description', '')
            if desc.startswith('ring_census_ext_'): print(desc, d['state'], d.get('error_message', '')[:80])
        return
    if a.read:
        part = {b: np.full(n, -2, np.float32 if b in FLOAT else np.int16) for b in bands}
        try:
            old = np.load(f'external_{a.which}_partial_export.npz'); part = {b: old[b] for b in bands}
        except FileNotFoundError: pass
        for k, s in enumerate(chunks):
            name = ROOT + tname(a.which, a.chunk, k)
            if (part[bands[0]][s:min(s + a.chunk, n)] != -2).all(): continue
            try: fc = ee.FeatureCollection(name); size = fc.size().getInfo()
            except Exception as e: print(f'chunk {k}: not ready ({str(e)[:60]})'); continue
            lst = fc.toList(size); got = 0
            for p in range(0, size, 5000):
                feats = ee.FeatureCollection(lst.slice(p, min(p + 5000, size))).getInfo()['features']
                for f in feats:
                    pr = f['properties']; i = int(pr['i'])
                    for b in bands:
                        v = pr.get(b, pr.get('first') if len(bands) == 1 else None); part[b][i] = -1 if v is None else v
                    got += 1
            # nodes of the chunk that the table does not hold (none expected) are marked no data
            for b in bands:
                seg = part[b][s:min(s + a.chunk, n)]; seg[seg == -2] = -1
            np.savez(f'external_{a.which}_partial_export.npz', **part); print(f'chunk {k}: {got} rows read', flush=True)
        print(f'{a.which}: fetched {(part[bands[0]] != -2).sum()} of {n}')

if __name__ == '__main__':
    main()
