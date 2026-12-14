#!/usr/bin/env python3
"""product_band.py -- 41-landuse T17: the register as an Earth Engine image expression (13 December 2026). From product_constants.json
(product_constants.py) the band computes, per pixel of the AlphaEarth 2023 annual mosaic, the hemisphere by the linear probe and the
eight digits by the rule of register.read_level in its matrix form (the pixel's own frame rows sliced from the level's constant array by
its prefix id, the digit the argmax of sixteen scores, the residual handed down), and returns two 16-bit bands: 'class' (the first four
hexadecimal digits: the hemisphere, the biome, L1, L2, L3) and 'low' (the four digits below). Runs on the machine that holds the
project's key; numpy only, no import of register.py.
Modes:  --kornik <zoom_kornik.npz> <zoom_kornik_register.npz>   the band on the 256 x 256 window by computePixels against the record's
            words pixel by pixel (M13 at the pixel);
        --m13 <register_nodes.npz>   the band sampled at every census node of the three test regions against the record (M13);
        --tile <lat> <lon> --out <stem> [--size 1000]   the band on a tile of <size> x <size> pixels of 10 m about the centre, with
            WorldCover 2021 and a Sentinel-2 2023 true-colour median, by computePixels in blocks of 500 x 500; writes <stem>.npz.
Usage: python3 product_band.py --key <service-account.json> --constants product_constants.json [mode ...]"""
import sys, os, json, math, time, argparse, numpy as np
import ee
sys.setrecursionlimit(20000)

REGIONS = {'Poland': (14.1, 24.2, 49.0, 54.9), 'Central Valley': (-123.1, -117.6, 34.8, 41.2), 'Mato Grosso': (-56.0, -53.0, -12.0, -9.0)}
BANDS = [f'A{i:02d}' for i in range(64)]

def sector_W(n):
    phi = (np.arange(n) + 0.5) * 2 * np.pi / n; U = np.stack([np.cos(phi), np.sin(phi)], 1); W = np.zeros((16, 16)); W[:n, :n] = (2.0 / n) ** 2 * U @ U.T; return W

def gather(idx, rows, nf):
    """the per-pixel row of a constant table (nf rows) at the pixel's index, as a 1-D array image: one remap per column, so that no
    pixel carries more than its own row (a constant array image of the whole table sliced per pixel exceeds the memory limit)."""
    cols = [idx.remap(list(range(nf)), [float(r[k]) for r in rows], 0.0) for k in range(len(rows[0]))]
    return ee.ImageCollection(cols).toBands().toArray()   # one node for the whole row (Image.cat nests the columns and overflows the client's recursion)

def band(C):
    """the image expression: bands class and low (uint16)."""
    emb = ee.ImageCollection('GOOGLE/SATELLITE_EMBEDDING/V1/ANNUAL').filterDate('2023-01-01', '2024-01-01').mosaic().select(BANDS)
    x = emb.toArray().toArray(1)                                                         # 64 x 1
    inv = x.matrixTranspose().matrixMultiply(x).arrayGet([0, 0]).sqrt().pow(-1).toArray().toArray(1); x = x.matrixMultiply(inv)   # unit vector; scalars enter array arithmetic as 1 x 1 arrays
    pw = ee.Image(ee.Array([[v] for v in C['probe']['w']]))                               # 64 x 1
    h = x.matrixTranspose().matrixMultiply(pw).arrayGet([0, 0]).add(C['probe']['b']).gt(0).toInt()
    R = x; ids = h; digits = []
    eye = ee.Image(ee.Array(np.eye(16).tolist())); shape = ee.Image([16, 64]).toArray()
    for level in range(1, C['depth'] + 2):
        L = C['levels'][str(level)]; nf = len(L['ids']) + (1 if L['default'] >= 0 else 0)
        idx = ids.remap(L['ids'], list(range(len(L['ids']))), L['default']).toInt() if L['ids'] else ee.Image.constant(L['default']).toInt()
        if nf == 1:   # one frame (the shared codebook alone): constants
            Msel = ee.Image(ee.Array(L['M'][0])); bsel = ee.Image(ee.Array([[v] for v in L['b'][0]])); musel = ee.Image(ee.Array([[v] for v in L['mu'][0]])); fl = float(L['flag'][0])
            f1 = ee.Image(ee.Array([[fl]])); f0 = ee.Image(ee.Array([[1.0 - fl]]))
        else:
            Msel = gather(idx, [[v for row in Mi for v in row] for Mi in L['M']], nf).arrayReshape(shape, 2)   # 16 x 64
            bsel = gather(idx, L['b'], nf).toArray(1); musel = gather(idx, L['mu'], nf).toArray(1)              # 16 x 1, 64 x 1
            flag = idx.remap(list(range(nf)), [float(f) for f in L['flag']], 0.0); f1 = flag.toArray().toArray(1); f0 = flag.multiply(-1).add(1).toArray().toArray(1)
        Rc = R.subtract(musel); raw = Msel.matrixMultiply(Rc); scores = raw.subtract(bsel)
        d = scores.arrayArgmax().arrayGet([0]).toInt()
        s_ring = ee.Image(ee.Array(sector_W(L['nsec']).tolist())).matrixMultiply(raw)
        onehot = eye.arraySlice(1, d, d.add(1))                                           # 16 x 1, the digit's unit vector
        s = s_ring.matrixMultiply(f1).add(onehot.matrixMultiply(f0))
        R = Rc.subtract(Msel.matrixTranspose().matrixMultiply(s)); ids = ids.multiply(16).add(d); digits.append(d)
    cls = h.leftShift(15).bitwiseOr(digits[0].leftShift(12)).bitwiseOr(digits[1].leftShift(8)).bitwiseOr(digits[2].leftShift(4)).bitwiseOr(digits[3])
    low = digits[4].leftShift(12).bitwiseOr(digits[5].leftShift(8)).bitwiseOr(digits[6].leftShift(4)).bitwiseOr(digits[7])
    return ee.Image.cat([cls.rename('class').toUint16(), low.rename('low').toUint16()])

def grid_at(lat0, lon0, n, west=None, north=None):
    dlat = 10.0 / 111320.0; dlon = dlat / math.cos(math.radians(lat0))
    west = lon0 - dlon * n / 2 if west is None else west; north = lat0 + dlat * n / 2 if north is None else north
    return dict(dimensions=dict(width=n, height=n), affineTransform=dict(scaleX=dlon, shearX=0, translateX=west, shearY=0, scaleY=-dlat, translateY=north), crsCode='EPSG:4326'), dlat, dlon, west, north

def fetch_block(img, g, name, cache):
    """computePixels of one block, cached as <cache>.npz so that an interrupted run resumes where it stopped."""
    import os
    if os.path.exists(cache + '.npz'):
        z = np.load(cache + '.npz'); return dict(cls=z['cls'], low=z['low'])
    arr = fetch(img, g, name); out = dict(cls=arr['class'], low=arr['low']); os.makedirs(os.path.dirname(cache) or '.', exist_ok=True); np.savez_compressed(cache + '.npz', **out); return out

def fetch(img, grid, name):
    t = time.time(); arr = ee.data.computePixels(dict(expression=img, grid=grid, fileFormat='NUMPY_NDARRAY')); print(f'  {name}: {arr.shape}, {time.time() - t:.0f} s', flush=True); return arr

def digits_of(cls, low):
    """the eight digits and the hemisphere from the two 16-bit halves."""
    cls = cls.astype(np.int64); low = low.astype(np.int64)
    return (cls >> 15) & 1, np.stack([(cls >> 12) & 7, (cls >> 8) & 15, (cls >> 4) & 15, cls & 15, (low >> 12) & 15, (low >> 8) & 15, (low >> 4) & 15, low & 15], -1)

def compare(cls_b, low_b, words, label):
    h_b, d_b = digits_of(cls_b, low_b); w = words.astype(np.int64); h_r, d_r = digits_of(w >> 16, w & 0xffff)
    names = ('hemisphere', 'biome', 'L1', 'L2', 'L3', 'L4', 'L5', 'L6', 'L7')
    agree = [float(np.mean(h_b == h_r))] + [float(np.mean(d_b[..., k] == d_r[..., k])) for k in range(8)]
    cls_ok = float(np.mean(cls_b.astype(np.int64) == (w >> 16))); print(f'{label}: ' + ', '.join(f'{nm} {a:.4f}' for nm, a in zip(names, agree)) + f'; the class {cls_ok:.4f} ({len(w):,} pixels)', flush=True)
    return dict(zip(names, agree)), cls_ok

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--key', required=True); ap.add_argument('--constants', default='product_constants.json')
    ap.add_argument('--kornik', nargs=2); ap.add_argument('--m13'); ap.add_argument('--tile', nargs=2, type=float); ap.add_argument('--out'); ap.add_argument('--size', type=int, default=1000); ap.add_argument('--block', type=int, default=64); ap.add_argument('--cache', default='product_band_blocks'); ap.add_argument('--batch', type=int, default=20); ap.add_argument('--workers', type=int, default=3); ap.add_argument('--budget', type=float, default=150); ap.add_argument('--report', default='t37_global/product_band.json')
    a = ap.parse_args(); key = json.load(open(a.key)); ee.Initialize(ee.ServiceAccountCredentials(key['client_email'], a.key), project='agh-ml-2025')
    C = json.load(open(a.constants)); img = band(C); res = {}
    try: res = json.load(open(a.report))
    except FileNotFoundError: pass
    if a.kornik:
        K = np.load(a.kornik[0]); Z = np.load(a.kornik[1]); n = int(K['size'])
        grid, dlat, dlon, west, north = grid_at(float(K['centre'][0]), float(K['centre'][1]), n, west=float(K['west']), north=float(K['north'])); blk = a.block
        cls_b = np.zeros((n, n), np.uint16); low_b = np.zeros((n, n), np.uint16)
        for r0 in range(0, n, blk):
            for c0 in range(0, n, blk):
                g = dict(dimensions=dict(width=min(blk, n - c0), height=min(blk, n - r0)), affineTransform=dict(scaleX=dlon, shearX=0, translateX=west + c0 * dlon, shearY=0, scaleY=-dlat, translateY=north - r0 * dlat), crsCode='EPSG:4326')
                arr = fetch_block(img, g, f'the band on the Kornik window, block ({r0}, {c0})', f'{a.cache}/kornik_{r0}_{c0}'); cls_b[r0:r0 + arr['cls'].shape[0], c0:c0 + arr['cls'].shape[1]] = arr['cls']; low_b[r0:r0 + arr['cls'].shape[0], c0:c0 + arr['cls'].shape[1]] = arr['low']
        arr = dict(cls=cls_b, low=low_b); cls_b = cls_b.reshape(-1); low_b = low_b.reshape(-1)
        agree, cls_ok = compare(cls_b, low_b, Z['word'], 'Kornik, pixel by pixel'); res['kornik'] = dict(pixels=n * n, agreement=agree, class_agreement=cls_ok)
        np.savez_compressed('t37_global/product_band_kornik.npz', cls=arr['cls'], low=arr['low'])
    if a.m13:
        Rg = np.load(a.m13); lon, lat, w = Rg['lon'], Rg['lat'], Rg['word'].astype(np.int64); res.setdefault('m13', {})
        cache = f'{a.cache}/m13_nodes.npz'; done = {}
        if os.path.exists(cache): z = np.load(cache); done = {int(i): (int(c), int(l)) for i, c, l in zip(z['i'], z['cls'], z['low'])}
        t0 = time.time(); n_new = 0
        for reg, (x0, x1, y0, y1) in REGIONS.items():
            m = np.flatnonzero((lon >= x0) & (lon <= x1) & (lat >= y0) & (lat <= y1)); todo = [int(i) for i in m if int(i) not in done]
            for s in range(0, len(todo), a.batch):
                if time.time() - t0 > a.budget: break
                ids = todo[s:s + a.batch]
                fc = ee.FeatureCollection([ee.Feature(ee.Geometry.Point([float(lon[i]), float(lat[i])]), {'i': int(i)}) for i in ids])
                t = time.time(); got = img.sampleRegions(collection=fc, properties=['i'], scale=10, geometries=False).getInfo()['features']
                for f in got: done[int(f['properties']['i'])] = (int(f['properties']['class']), int(f['properties']['low']))
                n_new += len(got); print(f'  {reg}: {len(got)} of {len(ids)} nodes sampled in {time.time() - t:.0f} s ({len([i for i in m if int(i) in done])} of {len(m)} done)', flush=True)
                os.makedirs(os.path.dirname(cache) or '.', exist_ok=True); ks = sorted(done); np.savez(cache, i=np.array(ks), cls=np.array([done[k][0] for k in ks]), low=np.array([done[k][1] for k in ks]))
        for reg, (x0, x1, y0, y1) in REGIONS.items():
            m = np.flatnonzero((lon >= x0) & (lon <= x1) & (lat >= y0) & (lat <= y1)); have = np.array([int(i) for i in m if int(i) in done])
            if not len(have): continue
            cls_b = np.array([done[i][0] for i in have]); low_b = np.array([done[i][1] for i in have])
            agree, cls_ok = compare(cls_b, low_b, w[have], f'  M13 {reg}')
            res['m13'][reg] = dict(nodes=int(len(m)), sampled=int(len(have)), agreement=agree, class_agreement=cls_ok, complete=bool(len(have) == len(m)), pass_099=bool(min(agree[k] for k in ('hemisphere', 'biome', 'L1', 'L2', 'L3')) >= 0.99))
    if a.tile:
        lat0, lon0 = a.tile; n = a.size; grid, dlat, dlon, west, north = grid_at(lat0, lon0, n); blk = a.block
        cls = np.zeros((n, n), np.uint16); low = np.zeros((n, n), np.uint16); t0 = time.time()
        blocks = [(r0, c0) for r0 in range(0, n, blk) for c0 in range(0, n, blk)]; stem = os.path.basename(a.out)
        todo = [b for b in blocks if not os.path.exists(f'{a.cache}/{stem}_{b[0]}_{b[1]}.npz')]
        def one(b):
            r0, c0 = b
            if time.time() - t0 > a.budget: return None
            g = dict(dimensions=dict(width=min(blk, n - c0), height=min(blk, n - r0)), affineTransform=dict(scaleX=dlon, shearX=0, translateX=west + c0 * dlon, shearY=0, scaleY=-dlat, translateY=north - r0 * dlat), crsCode='EPSG:4326')
            return fetch_block(img, g, f'the band, block ({r0}, {c0})', f'{a.cache}/{stem}_{r0}_{c0}')
        from concurrent.futures import ThreadPoolExecutor
        with ThreadPoolExecutor(max_workers=a.workers) as ex: list(ex.map(one, todo))
        pending = 0
        for r0, c0 in blocks:
            f = f'{a.cache}/{stem}_{r0}_{c0}.npz'
            if not os.path.exists(f): pending += 1; continue
            z = np.load(f); cls[r0:r0 + z['cls'].shape[0], c0:c0 + z['cls'].shape[1]] = z['cls']; low[r0:r0 + z['cls'].shape[0], c0:c0 + z['cls'].shape[1]] = z['low']
        if pending: print(f'{pending} blocks left for the next call'); json.dump(res, open(a.report, 'w'), indent=1); return
        wc = fetch(ee.ImageCollection('ESA/WorldCover/v200').first().select('Map'), grid, 'WorldCover 2021')['Map'].astype(np.uint8)
        s2i = (ee.ImageCollection('COPERNICUS/S2_SR_HARMONIZED').filterDate('2023-01-01', '2024-01-01').filter(ee.Filter.lt('CLOUDY_PIXEL_PERCENTAGE', 20))
               .filterBounds(ee.Geometry.Point(lon0, lat0)).select(['B4', 'B3', 'B2']).median().divide(10000))
        s2a = fetch(s2i, grid, 'Sentinel-2 2023 true colour'); s2 = np.stack([s2a['B4'], s2a['B3'], s2a['B2']], -1).astype(np.float32)
        np.savez_compressed(a.out + '.npz', cls=cls, low=low, wc=wc, s2=s2, centre=np.array([lat0, lon0]), size=n, pixel_deg=np.array([dlat, dlon]), west=west, north=north)
        u, c = np.unique(cls, return_counts=True); print(f'written {a.out}.npz: {len(u)} classes, the largest {sorted(zip(c.tolist(), u.tolist()))[-3:]}', flush=True)
        res.setdefault('tiles', {})[a.out] = dict(centre=[lat0, lon0], size=n, classes=int(len(u)))
    json.dump(res, open(a.report, 'w'), indent=1); print('report', a.report)

if __name__ == '__main__': main()
