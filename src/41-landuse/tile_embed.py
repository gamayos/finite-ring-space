#!/usr/bin/env python3
"""tile_embed.py -- the AlphaEarth 2023 embedding of a tile of the band (product_band.py --tile), on the tile's own grid, by
computePixels in blocks (T18, the support bit needs the pixel's vector; the band carries the words only). Runs on the machine that
holds the key. Writes <out>.npz with X (n x n x 64 float32) and the tile's grid; the file stays outside the repository.
Usage: python3 tile_embed.py --key <json> --tile t37_global/product_tile_poland.npz --out ../_to_delete/t18-20261213/tile_embed_poland [--block 224]"""
import sys, os, json, time, argparse, numpy as np
import ee

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--key', required=True); ap.add_argument('--tile', required=True); ap.add_argument('--out', required=True); ap.add_argument('--block', type=int, default=224); a = ap.parse_args()
    key = json.load(open(a.key)); ee.Initialize(ee.ServiceAccountCredentials(key['client_email'], a.key), project='agh-ml-2025')
    T = np.load(a.tile); n = int(T['size']); dlat, dlon = [float(v) for v in T['pixel_deg']]; west = float(T['west']); north = float(T['north'])
    emb = ee.ImageCollection('GOOGLE/SATELLITE_EMBEDDING/V1/ANNUAL').filterDate('2023-01-01', '2024-01-01').mosaic()
    X = np.zeros((n, n, 64), np.float32); blk = a.block; os.makedirs(os.path.dirname(a.out) or '.', exist_ok=True)
    for r0 in range(0, n, blk):
        for c0 in range(0, n, blk):
            cache = f'{a.out}_{r0}_{c0}.npy'
            if os.path.exists(cache): X[r0:r0 + blk, c0:c0 + blk] = np.load(cache); continue
            g = dict(dimensions=dict(width=min(blk, n - c0), height=min(blk, n - r0)), affineTransform=dict(scaleX=dlon, shearX=0, translateX=west + c0 * dlon, shearY=0, scaleY=-dlat, translateY=north - r0 * dlat), crsCode='EPSG:4326')
            t = time.time(); arr = ee.data.computePixels(dict(expression=emb, grid=g, fileFormat='NUMPY_NDARRAY'))
            blkX = np.stack([arr[f'A{i:02d}'] for i in range(64)], -1).astype(np.float32); np.save(cache, blkX); X[r0:r0 + blkX.shape[0], c0:c0 + blkX.shape[1]] = blkX
            print(f'  block ({r0}, {c0}): {blkX.shape[:2]}, {time.time() - t:.0f} s, nan {int(np.isnan(blkX).any(-1).sum())}', flush=True)
    np.savez(a.out + '.npz', X=X, size=n, pixel_deg=T['pixel_deg'], west=west, north=north, centre=T['centre']); print('written', a.out + '.npz')

if __name__ == '__main__': main()
