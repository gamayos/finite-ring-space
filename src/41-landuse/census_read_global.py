"""census_read_global.py -- T07 of the 41-landuse blueprint: read the global census assets into one file.
Sources, merged by grid node (i, j) = (round((lon - 0.1)/0.2), round((lat - 0.1)/0.2)), one node once:
  (1) the banked Americas boxes box00-box16 of September 2026 (validation/census_02_part1.npz, part2; labels fetched post hoc,
      validation/census_02_labels.npz; 112,559 nodes, 111,162 labelled);
  (2) every completed Earth Engine asset ring_census_02_<geom>_<year> written by census_export.py (the embedding bands A00-A63
      and the WorldCover 2021 label Map at the node), including the legacy name ring_census_02_W-060_S-25_2023;
  (3) every completed label table ring_census_02_<geom>_labels (Map only), which supplies the label of a node that has none.
Output: census_03.npz with X (float32, unit norm as served), lon, lat, label (int16; -1 none), year (int16), src (0 banked,
1 asset), and a printed summary. Each asset read is cached in census_cache/<asset>.npz, and a run stops after --budget seconds of
reading and resumes where it stopped (the device shell is bounded to three minutes); labels missing from the assets come from
census_labels_global.py. Summary: boxes read, nodes per box, labelled nodes against the protocol's gate of 3 x 10^5.
Usage:  python3 census_read_global.py --key <service-account.json> [--status] [--year 2023] [--out census_03.npz]
--status lists the assets and the task states and reads nothing. Chart-grade [approx]; deterministic."""
import argparse, json, time, sys
import numpy as np

BANDS = [f'A{i:02d}' for i in range(64)]
PROJECT = 'agh-ml-2025'

def node_index(lon, lat):
    return np.round((np.asarray(lon) - 0.1) / 0.2).astype(np.int64), np.round((np.asarray(lat) - 0.1) / 0.2).astype(np.int64)

def read_asset(ee, name, with_bands=True, chunk=4000):
    fc = ee.FeatureCollection(f'projects/{PROJECT}/assets/{name}')
    n = fc.size().getInfo(); lst = fc.toList(n)
    X, lon, lat, lab = [], [], [], []
    for off in range(0, n, chunk):
        feats = None
        for attempt in range(4):
            try:
                feats = ee.FeatureCollection(lst.slice(off, min(off + chunk, n))).getInfo()['features']; break
            except Exception as e:
                print(f'  retry {name} {off}: {str(e)[:100]}', flush=True); time.sleep(10)
        if feats is None: raise RuntimeError(f'{name}: slice {off} unreadable')
        for f in feats:
            p = f['properties']; c = f['geometry']['coordinates']
            if with_bands:
                if any(p.get(b) is None for b in BANDS): continue
                X.append([p[b] for b in BANDS])
            lon.append(c[0]); lat.append(c[1]); lab.append(int(p['Map']) if p.get('Map') is not None else -1)
    return (np.array(X, dtype=np.float32) if with_bands else None), np.array(lon), np.array(lat), np.array(lab, dtype=np.int16), n

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--key', required=True); ap.add_argument('--status', action='store_true')
    ap.add_argument('--year', type=int, default=2023); ap.add_argument('--out', default='census_03.npz')
    ap.add_argument('--budget', type=float, default=140, help='seconds of asset reading per invocation; assets are cached in census_cache/ and the run resumes'); a = ap.parse_args()
    import ee
    key = json.load(open(a.key)); ee.Initialize(ee.ServiceAccountCredentials(key['client_email'], a.key), project=PROJECT)
    assets = sorted(x['id'].split('/')[-1] for x in ee.data.listAssets({'parent': f'projects/{PROJECT}/assets'}).get('assets', []))
    emb = [n for n in assets if n.startswith('ring_census_02_') and n.endswith(f'_{a.year}')]
    labs = [n for n in assets if n.startswith('ring_census_02_') and n.endswith('_labels')]
    if a.status:
        from collections import Counter
        ts = ee.data.getTaskList(); print('tasks', dict(Counter(t['state'] for t in ts)))
        for t in ts:
            if t['state'] in ('RUNNING', 'FAILED'): print(' ', t['state'], t['description'], round(t.get('batch_eecu_usage_seconds', 0)), t.get('error_message', '')[:80])
        print(f'assets: {len(emb)} embedding boxes for {a.year}, {len(labs)} label tables'); print(' ', emb); print(' ', labs); return
    # (1) the banked Americas (2023 only; the other years are exported at every box)
    if a.year == 2023:
        p1, p2 = np.load('census_02_part1.npz'), np.load('census_02_part2.npz')
        X = [np.concatenate([p1['X'], p2['X']]).astype(np.float32)]; lon = [np.concatenate([p1['lon'], p2['lon']])]; lat = [np.concatenate([p1['lat'], p2['lat']])]
        lab = [np.load('census_02_labels.npz')['labels'].astype(np.int16)]; src = [np.zeros(len(lon[0]), np.int8)]
        print(f'banked Americas: {len(lon[0])} nodes, {(lab[0] >= 0).sum()} labelled', flush=True)
    else:
        X, lon, lat, lab, src = [], [], [], [], []
    # (2) the assets
    import os; os.makedirs('census_cache', exist_ok=True); t_start = time.time()
    for name in emb:
        cache = f'census_cache/{name}.npz'
        if os.path.exists(cache):
            z = np.load(cache); Xa, lo, la, lb = z['X'], z['lon'], z['lat'], z['lab']
        else:
            if time.time() - t_start > a.budget: sys.exit(f'time budget reached after caching; run again to continue ({len([e for e in emb if os.path.exists(f"census_cache/{e}.npz")])}/{len(emb)} assets cached)')
            t0 = time.time(); Xa, lo, la, lb, n = read_asset(ee, name); np.savez(cache, X=Xa, lon=lo, lat=la, lab=lb)
            print(f'{name}: {n} features, {len(lo)} nodes with all bands, {(lb >= 0).sum()} labelled ({time.time() - t0:.0f}s)', flush=True)
        X.append(Xa); lon.append(lo); lat.append(la); lab.append(lb); src.append(np.ones(len(lo), np.int8))
    X = np.concatenate(X); lon = np.concatenate(lon); lat = np.concatenate(lat); lab = np.concatenate(lab); src = np.concatenate(src)
    # one node once: the first occurrence wins (banked before assets, assets in name order)
    i, j = node_index(lon, lat); key = i * 100000 + j
    _, first = np.unique(key, return_index=True); first = np.sort(first)
    dup = len(key) - len(first)
    X, lon, lat, lab, src = X[first], lon[first], lat[first], lab[first], src[first]
    # (3) the label tables fill nodes without a label
    filled = 0
    if labs and a.year == 2023:
        i, j = node_index(lon, lat); pos = {int(k): t for t, k in enumerate(i * 100000 + j)}
        for name in labs:
            _, lo, la, lb, n = read_asset(ee, name, with_bands=False)
            li, lj = node_index(lo, la)
            for k, l in zip(li * 100000 + lj, lb):
                t = pos.get(int(k))
                if t is not None and lab[t] < 0 and l >= 0: lab[t] = l; filled += 1
            print(f'{name}: {n} labels read', flush=True)
    np.savez(a.out, X=X, lon=lon, lat=lat, label=lab, year=np.full(len(lon), a.year, np.int16), src=src)
    u, k = np.unique(lab[lab >= 0], return_counts=True)
    print(f'{a.out}: {len(lon)} nodes ({dup} duplicates dropped), {(lab >= 0).sum()} labelled ({filled} from the label tables); gate 3e5 labelled land nodes: {"met" if (lab >= 0).sum() >= 300000 else "not yet"}')
    print('label counts', dict(zip(u.tolist(), k.tolist())))

if __name__ == '__main__':
    main()
