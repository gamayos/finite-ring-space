#!/usr/bin/env python3
"""t25_fetch.py -- the 10 m windows of T25 (protocol M10): for every node of t25_nodes.json a window of <size> x <size> pixels of 10 m
centred on the node, the AlphaEarth 2023 embedding (64 bands), fetched with ee.data.computePixels on a geographic grid (EPSG:4326,
the pixel 10/111320 degrees of latitude and that over cos(lat) in longitude, as zoom_export.py). Resumable: windows already in
<out>/part_*.npz are skipped; a call stops after --budget seconds. Runs on the machine that holds the project's service-account key;
the key is never copied. The raw windows stay outside the repository; t25_aggregation.py banks the derived words and means.
Usage: python3 t25_fetch.py --key <service-account.json> --nodes t25_nodes.json --out t25_raw [--size 100] [--budget 150] [--part 25]"""
import argparse, json, math, time, os, glob, sys, numpy as np
import ee

def main():
    a = argparse.ArgumentParser(); a.add_argument('--key', required=True); a.add_argument('--nodes', required=True); a.add_argument('--out', required=True)
    a.add_argument('--size', type=int, default=100); a.add_argument('--budget', type=float, default=150); a.add_argument('--part', type=int, default=25); a = a.parse_args()
    os.makedirs(a.out, exist_ok=True); nodes = json.load(open(a.nodes))['nodes']; n = a.size
    done = set()
    for p in glob.glob(os.path.join(a.out, 'part_*.npz')): done.update(np.load(p)['index'].tolist())
    todo = [k for k in range(len(nodes)) if k not in done]
    print(f'{len(nodes)} windows, {len(done)} fetched, {len(todo)} to go', flush=True)
    if not todo: return
    key = json.load(open(a.key)); ee.Initialize(ee.ServiceAccountCredentials(key['client_email'], a.key), project='agh-ml-2025')
    emb = ee.ImageCollection('GOOGLE/SATELLITE_EMBEDDING/V1/ANNUAL').filterDate('2023-01-01', '2024-01-01').mosaic()
    t0 = time.time(); batch = []; part_id = len(glob.glob(os.path.join(a.out, 'part_*.npz')))
    def flush():
        nonlocal batch, part_id
        if not batch: return
        np.savez(os.path.join(a.out, f'part_{part_id:03d}.npz'), index=np.array([b[0] for b in batch]), X=np.stack([b[1] for b in batch]).astype(np.float32),
                 lon=np.array([nodes[b[0]]['lon'] for b in batch]), lat=np.array([nodes[b[0]]['lat'] for b in batch]), y=np.array([nodes[b[0]]['label'] for b in batch]),
                 region=np.array([nodes[b[0]]['region'] for b in batch]))
        print(f'  part_{part_id:03d}.npz: {len(batch)} windows', flush=True); part_id += 1; batch = []
    for k in todo:
        if time.time() - t0 > a.budget: break
        nd = nodes[k]; lat0, lon0 = nd['lat'], nd['lon']; dlat = 10.0 / 111320.0; dlon = dlat / math.cos(math.radians(lat0))
        grid = dict(dimensions=dict(width=n, height=n), affineTransform=dict(scaleX=dlon, shearX=0, translateX=lon0 - dlon * n / 2, shearY=0, scaleY=-dlat, translateY=lat0 + dlat * n / 2), crsCode='EPSG:4326')
        t = time.time()
        try: arr = ee.data.computePixels(dict(expression=emb, grid=grid, fileFormat='NUMPY_NDARRAY'))
        except Exception as e: print(f'  window {k} ({nd["region"]}, {nd["label"]}): {str(e)[:160]}', flush=True); continue
        X = np.stack([arr[f'A{i:02d}'] for i in range(64)], -1).astype(np.float32); nan = int(np.isnan(X).any(-1).sum())
        print(f'  window {k} ({nd["region"]}, {nd["label"]}): {time.time() - t:.1f} s' + (f', {nan} nan pixels' if nan else ''), flush=True); batch.append((k, X))
        if len(batch) >= a.part: flush()
    flush(); print(f'{time.time() - t0:.0f} s this call', flush=True)

if __name__ == '__main__': main()
