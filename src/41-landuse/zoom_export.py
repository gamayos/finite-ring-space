#!/usr/bin/env python3
"""zoom_export.py -- the 10 m validation window of Figure 3 (decision D59-a, 13 December 2026): one window of W x H pixels at 10 m
around a centre, fetched from Earth Engine with computePixels in a geographic grid (EPSG:4326, a pixel 0.0000898 degrees of latitude
and 0.0000898/cos(lat) of longitude, nearest-neighbour from the sources' own grids):
  X    GOOGLE/SATELLITE_EMBEDDING/V1/ANNUAL, the 2023 image, 64 bands float32 (the AlphaEarth embedding, as served);
  wc   ESA/WorldCover/v200 (2021), the Map band, uint8;
  s2   COPERNICUS/S2_SR_HARMONIZED 2023, the median of the scenes under 20 % cloud, B4 B3 B2 / 10000 (true colour, float32).
Writes <out>.npz with X, wc, s2, lon (W), lat (H), centre, size and the pixel size, and prints the counts. Runs on the machine that holds
the service-account key; the key is never copied. Usage:
  python3 zoom_export.py --key <service-account.json> --centre 52.245 17.09 --size 256 --out zoom_kornik [--only X|wc|s2]
The quota is the author's; one window costs one request of 64 x W x H floats and two small ones."""
import argparse, json, math, time, sys, numpy as np
import ee

def main():
    a = argparse.ArgumentParser(); a.add_argument('--key', required=True); a.add_argument('--centre', nargs=2, type=float, required=True); a.add_argument('--size', type=int, default=256)
    a.add_argument('--out', required=True); a.add_argument('--only', default=None); a = a.parse_args()
    key = json.load(open(a.key)); ee.Initialize(ee.ServiceAccountCredentials(key['client_email'], a.key), project='agh-ml-2025')
    lat0, lon0 = a.centre; n = a.size; dlat = 10.0 / 111320.0; dlon = dlat / math.cos(math.radians(lat0))
    west = lon0 - dlon * n / 2; north = lat0 + dlat * n / 2
    grid = dict(dimensions=dict(width=n, height=n), affineTransform=dict(scaleX=dlon, shearX=0, translateX=west, shearY=0, scaleY=-dlat, translateY=north), crsCode='EPSG:4326')
    out = dict(centre=np.array([lat0, lon0]), size=n, pixel_deg=np.array([dlat, dlon]), west=west, north=north,
               lon=west + dlon * (np.arange(n) + 0.5), lat=north - dlat * (np.arange(n) + 0.5))
    def fetch(img, name):
        t = time.time(); arr = ee.data.computePixels(dict(expression=img, grid=grid, fileFormat='NUMPY_NDARRAY'))
        print(f'{name}: {len(arr.dtype.names)} bands, {arr.shape}, {time.time() - t:.0f} s', flush=True); return arr
    if a.only in (None, 'X'):
        emb = ee.ImageCollection('GOOGLE/SATELLITE_EMBEDDING/V1/ANNUAL').filterDate('2023-01-01', '2024-01-01').mosaic()
        arr = fetch(emb, 'AlphaEarth 2023'); out['X'] = np.stack([arr[f'A{i:02d}'] for i in range(64)], -1).astype(np.float32)
        print('  X range', float(out['X'].min()), float(out['X'].max()), 'nan pixels', int(np.isnan(out['X']).any(-1).sum()))
    if a.only in (None, 'wc'):
        wc = ee.ImageCollection('ESA/WorldCover/v200').first().select('Map'); arr = fetch(wc, 'WorldCover 2021'); out['wc'] = arr['Map'].astype(np.uint8)
        v, c = np.unique(out['wc'], return_counts=True); print('  WorldCover classes', dict(zip(v.tolist(), c.tolist())))
    if a.only in (None, 's2'):
        s2 = (ee.ImageCollection('COPERNICUS/S2_SR_HARMONIZED').filterDate('2023-01-01', '2024-01-01').filter(ee.Filter.lt('CLOUDY_PIXEL_PERCENTAGE', 20))
              .filterBounds(ee.Geometry.Point(lon0, lat0)).select(['B4', 'B3', 'B2']).median().divide(10000))
        arr = fetch(s2, 'Sentinel-2 2023 true colour'); out['s2'] = np.stack([arr['B4'], arr['B3'], arr['B2']], -1).astype(np.float32)
    if a.only is not None:   # merge into an existing file
        try:
            prev = dict(np.load(a.out + '.npz', allow_pickle=False)); prev.update(out); out = prev
        except FileNotFoundError: pass
    np.savez_compressed(a.out + '.npz', **out); print('written', a.out + '.npz')

if __name__ == '__main__': main()
