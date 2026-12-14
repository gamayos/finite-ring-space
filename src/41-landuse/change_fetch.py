#!/usr/bin/env python3
"""change_fetch.py -- the change sites of T28 (F4's demonstration): a window of <size> x <size> pixels of 10 m about a census node with
documented forest loss (the Hansen loss year at the node), the AlphaEarth embeddings of 2022, 2023 and 2024, the Hansen loss-year band
(UMD/hansen/global_forest_change_2025_v1_13, 30 m resampled onto the window's grid) and a Sentinel-2 2023 true-colour median, by
computePixels on the geographic grid of zoom_export.py. Runs on the machine that holds the key; the files stay outside the repository.
Usage: python3 change_fetch.py --key <json> --site <name> <lat> <lon> --out <dir> [--size 256]"""
import sys, os, json, math, time, argparse, numpy as np
import ee

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--key', required=True); ap.add_argument('--site', nargs=3, required=True); ap.add_argument('--out', required=True); ap.add_argument('--size', type=int, default=256); a = ap.parse_args()
    key = json.load(open(a.key)); ee.Initialize(ee.ServiceAccountCredentials(key['client_email'], a.key), project='agh-ml-2025')
    name, lat0, lon0 = a.site[0], float(a.site[1]), float(a.site[2]); n = a.size; dlat = 10.0 / 111320.0; dlon = dlat / math.cos(math.radians(lat0))
    west = lon0 - dlon * n / 2; north = lat0 + dlat * n / 2
    grid = dict(dimensions=dict(width=n, height=n), affineTransform=dict(scaleX=dlon, shearX=0, translateX=west, shearY=0, scaleY=-dlat, translateY=north), crsCode='EPSG:4326')
    out_path = os.path.join(a.out, f'change_{name}.npz'); os.makedirs(a.out, exist_ok=True)
    out = dict(np.load(out_path)) if os.path.exists(out_path) else dict(centre=np.array([lat0, lon0]), size=n, pixel_deg=np.array([dlat, dlon]), west=west, north=north)
    def fetch(img, label):
        t = time.time(); arr = ee.data.computePixels(dict(expression=img, grid=grid, fileFormat='NUMPY_NDARRAY')); print(f'  {name} {label}: {time.time() - t:.0f} s', flush=True); return arr
    for year in (2022, 2023, 2024):
        if f'X{year}' in out: continue
        emb = ee.ImageCollection('GOOGLE/SATELLITE_EMBEDDING/V1/ANNUAL').filterDate(f'{year}-01-01', f'{year + 1}-01-01').mosaic()
        arr = fetch(emb, f'AlphaEarth {year}'); out[f'X{year}'] = np.stack([arr[f'A{i:02d}'] for i in range(64)], -1).astype(np.float32); np.savez(out_path, **out)
    if 'lossyear' not in out:
        arr = fetch(ee.Image('UMD/hansen/global_forest_change_2025_v1_13').select('lossyear'), 'Hansen loss year'); out['lossyear'] = arr['lossyear'].astype(np.uint8)
        v, c = np.unique(out['lossyear'], return_counts=True); print('  loss years', dict(zip(v.tolist(), c.tolist()))); np.savez(out_path, **out)
    if 's2' not in out:
        s2 = (ee.ImageCollection('COPERNICUS/S2_SR_HARMONIZED').filterDate('2023-01-01', '2024-01-01').filter(ee.Filter.lt('CLOUDY_PIXEL_PERCENTAGE', 20))
              .filterBounds(ee.Geometry.Point(lon0, lat0)).select(['B4', 'B3', 'B2']).median().divide(10000))
        arr = fetch(s2, 'Sentinel-2 2023'); out['s2'] = np.stack([arr['B4'], arr['B3'], arr['B2']], -1).astype(np.float32); np.savez(out_path, **out)
    if 'wc' not in out:
        arr = fetch(ee.ImageCollection('ESA/WorldCover/v200').first().select('Map'), 'WorldCover 2021'); out['wc'] = arr['Map'].astype(np.uint8); np.savez(out_path, **out)
    print('written', out_path, sorted(out.keys()))

if __name__ == '__main__': main()
