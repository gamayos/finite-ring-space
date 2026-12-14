"""external_resolve.py -- T37-A1 of the 41-landuse blueprint (decision D46-a, 12 December 2026): the RESOLVE Ecoregions 2017
biome and ecoregion at every census node, by interactive point sampling in batches of 3,000 nodes (the route of
external_sample.py; light compute, resumable, sharded).  The layer is the reference of the biome rung of the register's
ladder and enters the external table as protocol deviation D-10.
Bands (sampled at every node of census_03.npz; a value of -2 means not yet fetched, -1 no polygon at the node):
  biome      RESOLVE/ECOREGIONS/2017 'BIOME_NUM' painted at 10 m (1-14; 98 and 99 the dataset's N/A codes)
  ecoregion  RESOLVE/ECOREGIONS/2017 'ECO_ID'    painted at 10 m (1-847)
--finish writes external_resolve.npz (keyed by the node order of census_03.npz) and adds the two bands to external_table.npz.
Usage: python3 external_resolve.py --key <service-account.json> [--batches 3] [--shard i/S] [--budget 150] [--finish]
Chart-grade [approx]; deterministic (the node order of census_03.npz; the Earth Engine asset at its stated version)."""
import argparse, json, time, glob
import numpy as np

BANDS = ['biome', 'ecoregion']

def image(ee):
    fc = ee.FeatureCollection('RESOLVE/ECOREGIONS/2017')
    return (ee.Image(-1).int16().paint(fc, 'BIOME_NUM').rename('biome')
            .addBands(ee.Image(-1).int16().paint(fc, 'ECO_ID').rename('ecoregion')))

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--key', required=True)
    ap.add_argument('--batches', type=int, default=3); ap.add_argument('--budget', type=float, default=150.0, help='seconds; no new batch starts after it')
    ap.add_argument('--census', default='census_03.npz'); ap.add_argument('--shard', default=None, help='i/S: this invocation fetches the nodes of rank i mod S')
    ap.add_argument('--finish', action='store_true'); ap.add_argument('--tilescale', type=int, default=4); ap.add_argument('--batch-size', type=int, default=3000); a = ap.parse_args()
    c = np.load(a.census); lon = c['lon']; lat = c['lat']; n = len(lon); t0 = time.time()
    if a.finish:
        out = {b: np.full(n, -2, np.int16) for b in BANDS}
        for f in sorted(glob.glob('external_resolve_partial*.npz')):
            q = np.load(f)
            for b in BANDS:
                out[b] = np.where((out[b] == -2) & (q[b] != -2), q[b], out[b]).astype(np.int16)
        np.savez_compressed('external_resolve.npz', lon=lon, lat=lat, **out)
        t = dict(np.load('external_table.npz'))
        assert np.array_equal(t['lon'], lon) and np.array_equal(t['lat'], lat), 'node order differs from external_table.npz'
        for b in BANDS: t[b] = out[b]
        np.savez_compressed('external_table.npz', **t)
        print('external_resolve.npz and external_table.npz: ' + '; '.join(f"{b} {(v != -2).sum()} fetched, {(v == -1).sum()} no polygon" for b, v in out.items())); return
    mine = 'external_resolve_partial' + ('' if a.shard is None else f'_s{a.shard.split("/")[0]}') + '.npz'
    done = np.zeros(n, bool)
    for f in sorted(glob.glob('external_resolve_partial*.npz')):
        done |= np.load(f)[BANDS[0]] != -2
    try: part = dict(np.load(mine))
    except FileNotFoundError: part = {b: np.full(n, -2, np.int16) for b in BANDS}
    mask = np.ones(n, bool)
    if a.shard:
        i, S = (int(v) for v in a.shard.split('/')); mask[:] = False; mask[i::S] = True
    todo = np.flatnonzero(~done & mask)
    print(f'pass resolve: census {n}; fetched {done.sum()}; this shard to fetch {len(todo)}', flush=True)
    if len(todo) == 0: return
    import ee
    key = json.load(open(a.key)); ee.Initialize(ee.ServiceAccountCredentials(key['client_email'], a.key), project='agh-ml-2025')
    img = image(ee); B = a.batch_size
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
            for bd in BANDS:
                v = p.get(bd); part[bd][i] = -1 if v is None else int(v)
            done[i] = True
        np.savez(mine, **part)
        print(f'  batch {b + 1}: {len(idx)} nodes; fetched {done.sum()}/{n} ({time.time() - t0:.0f}s)', flush=True)
    print(f'remaining in this shard: {int((~done & mask).sum())}; in the pass: {int((~done).sum())}')

if __name__ == '__main__':
    main()
