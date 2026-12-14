#!/usr/bin/env python3
"""zoom_esri.py -- the Esri World Imagery basemap of the 10 m validation window (D59-a, 13 December 2026): the tiles of the ArcGIS
World_Imagery service at a zoom level are fetched, stitched and resampled onto the window's geographic grid (the grid of
zoom_export.py: W x H pixels of 0.0000898 degrees of latitude), and written as <out>_esri.png with the attribution in
<out>_esri.json (Esri, Maxar, Earthstar Geographics, and the GIS User Community). The basemap is a reference picture, not a datum
of the paper. Usage: python3 zoom_esri.py <zoom npz> <out> [--zoom 16]"""
import argparse, io, json, math, sys, urllib.request, numpy as np
from PIL import Image

URL = 'https://services.arcgisonline.com/ArcGIS/rest/services/World_Imagery/MapServer/tile/{z}/{y}/{x}'

def merc(lon, lat, z):
    n = 2 ** z; x = (lon + 180.0) / 360.0 * n; y = (1 - math.log(math.tan(math.radians(lat)) + 1 / math.cos(math.radians(lat))) / math.pi) / 2 * n; return x, y

def main():
    a = argparse.ArgumentParser(); a.add_argument('npz'); a.add_argument('out'); a.add_argument('--zoom', type=int, default=16); a = a.parse_args()
    d = np.load(a.npz); lon = d['lon']; lat = d['lat']; z = a.zoom
    west, east = lon[0] - (lon[1] - lon[0]) / 2, lon[-1] + (lon[1] - lon[0]) / 2; north, south = lat[0] + (lat[0] - lat[1]) / 2, lat[-1] - (lat[0] - lat[1]) / 2
    x0, y0 = merc(west, north, z); x1, y1 = merc(east, south, z); tx0, ty0, tx1, ty1 = int(x0), int(y0), int(x1), int(y1)
    W = (tx1 - tx0 + 1) * 256; H = (ty1 - ty0 + 1) * 256; mosaic = Image.new('RGB', (W, H))
    for ty in range(ty0, ty1 + 1):
        for tx in range(tx0, tx1 + 1):
            req = urllib.request.Request(URL.format(z=z, x=tx, y=ty), headers={'User-Agent': '41-landuse validation figure'})
            mosaic.paste(Image.open(io.BytesIO(urllib.request.urlopen(req, timeout=30).read())).convert('RGB'), ((tx - tx0) * 256, (ty - ty0) * 256))
    print(f'{(tx1 - tx0 + 1) * (ty1 - ty0 + 1)} tiles at zoom {z}')
    # resample onto the window grid: for every window pixel the mosaic pixel of its centre
    m = np.asarray(mosaic); out = np.zeros((len(lat), len(lon), 3), np.uint8)
    for i, la in enumerate(lat):
        xs, ys = merc(lon, la, z); px = ((xs - tx0) * 256).astype(int).clip(0, W - 1); py = int((ys - ty0) * 256) if np.isscalar(ys) else ((ys - ty0) * 256).astype(int).clip(0, H - 1)
        out[i] = m[py, px]
    Image.fromarray(out).save(a.out + '_esri.png')
    json.dump(dict(source='Esri World Imagery (ArcGIS World_Imagery tile service)', zoom=z, tiles=[tx0, ty0, tx1, ty1], attribution='Esri, Maxar, Earthstar Geographics, and the GIS User Community', window=dict(west=west, east=east, south=south, north=north)), open(a.out + '_esri.json', 'w'), indent=1)
    print('written', a.out + '_esri.png')

if __name__ == '__main__': main()
