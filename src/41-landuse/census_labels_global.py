"""census_labels_global.py -- T07: the WorldCover 2021 v200 label at every census node that has none, by interactive point sampling of
the label image alone in batches of 3,000 nodes (the method of census_labels.py, September 2026, deviation D-2; light compute).
The batch export of a label table per box fails out of memory on this project (1-2 December 2026: 8 whole-box tables, five attempts
each), so the labels are fetched this way for the global census as for the Americas. Resumable: progress is kept in
census_03_labels_partial.npz (label per node of census_03.npz, -1 none, -2 not yet fetched); each invocation processes --batches
batches and exits, so that it fits a bounded shell; the final pass writes the labels back into census_03.npz.
Usage: python3 census_labels_global.py --key <service-account.json> [--batches 6] [--census census_03.npz] [--finish]
Chart-grade [approx]; deterministic (the node order of census_03.npz)."""
import argparse, json, time, os, sys
import numpy as np

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--key', required=True); ap.add_argument('--batches', type=int, default=6)
    ap.add_argument('--census', default='census_03.npz'); ap.add_argument('--partial', default='census_03_labels_partial.npz')
    ap.add_argument('--finish', action='store_true', help='write the fetched labels into the census file and exit')
    ap.add_argument('--shard', default=None, help='i/S: this invocation fetches the nodes whose rank among the unlabelled is i mod S, into its own partial file; --finish merges all shards'); a = ap.parse_args()
    c = np.load(a.census); lon = c['lon']; lat = c['lat']; lab0 = c['label'].astype(np.int16); n = len(lon)
    import glob
    base = np.where(lab0 >= 0, lab0, -2).astype(np.int16); unl = np.flatnonzero(base == -2)      # the fixed rank of every unlabelled node
    partials = sorted(glob.glob(a.partial.replace('.npz', '*.npz')))
    lab = base.copy()
    for f in partials:      # merge every partial file (the single file and the shards): any fetched value wins over -2
        q = np.load(f)['labels'].astype(np.int16)
        if len(q) != n: sys.exit(f'{f} has {len(q)} entries, the census {n}: delete the partial files to restart')
        lab = np.where((lab == -2) & (q != -2), q, lab)
    mine = a.partial if a.shard is None else a.partial.replace('.npz', f'_s{a.shard.split("/")[0]}.npz')
    if a.shard:
        i, S = (int(v) for v in a.shard.split('/')); mask = np.zeros(n, bool); mask[unl[i::S]] = True
    else:
        mask = np.ones(n, bool)
    todo = np.flatnonzero((lab == -2) & mask)
    print(f'census {n} nodes; labelled {(lab >= 0).sum()}; no label {(lab == -1).sum()}; to fetch {len(todo)}', flush=True)
    if a.finish or len(todo) == 0:
        out = {k: c[k] for k in c.files}; out['label'] = np.where(lab >= 0, lab, -1).astype(np.int16)
        np.savez(a.census, **out); u, k = np.unique(out['label'][out['label'] >= 0], return_counts=True)
        print(f'{a.census}: labels written, {(out["label"] >= 0).sum()} labelled of {n}; counts', dict(zip(u.tolist(), k.tolist()))); return
    import ee
    key = json.load(open(a.key)); ee.Initialize(ee.ServiceAccountCredentials(key['client_email'], a.key), project='agh-ml-2025')
    wc = ee.Image('ESA/WorldCover/v200/2021').select('Map'); B = 3000; t0 = time.time()
    for b in range(a.batches):
        todo = np.flatnonzero((lab == -2) & mask)
        if len(todo) == 0: break
        idx = todo[:B]
        fc = ee.FeatureCollection([ee.Feature(ee.Geometry.Point(float(lon[i]), float(lat[i])), {'i': int(i)}) for i in idx])
        res = None
        for attempt in range(3):
            try:
                res = wc.sampleRegions(collection=fc, scale=10, geometries=False).getInfo()['features']; break
            except Exception as e:
                print(f'  retry {attempt}: {str(e)[:100]}', flush=True); time.sleep(10)
        if res is None: break
        got = {f['properties']['i']: int(f['properties']['Map']) for f in res if f['properties'].get('Map') is not None}
        for i in idx: lab[i] = got.get(int(i), -1)
        np.savez(mine, labels=np.where(mask, lab, -2).astype(np.int16))
        print(f'  batch {b + 1}: {len(idx)} nodes, {len(got)} labelled; fetched so far {(lab != -2).sum()}/{n}, remaining {(lab == -2).sum()} ({time.time() - t0:.0f}s)', flush=True)
    print(f'remaining to fetch: {(lab == -2).sum()}')

if __name__ == '__main__':
    main()
