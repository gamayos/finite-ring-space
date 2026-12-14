#!/usr/bin/env python3
"""t25_aggregation.py -- 41-landuse T25, protocol M10 (E7): aggregation coherence of the register. For a window of 10 m pixels, the
register of the renormalised mean embedding of a tile (register.encode with the frames of record) against the majority prefix of the
tile's pixels at depth 2 (the first byte: the hemisphere, the biome, L1); agreement per WorldCover stratum, at 100 m (10 x 10 pixels)
and at 1 km (100 x 100 pixels). Pass (M10): >= 0.9 at 100 m and >= 0.8 at 1 km for tree, grass, crop, bare.
Two inputs. --window <zoom_kornik.npz>: the rehearsal on one banked window, every 10 x 10 tile (625) and every 100 x 100 tile
(the four non-overlapping and the sliding tiles at stride 20), the stratum the tile's WorldCover majority. --nodes <t25_windows_raw.npz>:
the confirmatory run on windows fetched around census nodes of the test regions (t25_fetch.py; the raw windows stay outside the repository), the stratum the node's WorldCover
label, the 100 m tile the central 10 x 10 and the 1 km tile the whole window; banks t25_regions_words.npz beside the script (the words of every pixel, the
renormalised means at both scales, the nodes); --banked <t25_regions_words.npz> reproduces the run's table from that file without the raw windows.
Writes <outdir>/t25_kornik.json (--window), t25_regions.json (--nodes) or t25_regions_banked.json (--banked). Chart-grade [approx];
the counts exact.
Usage: python3 t25_aggregation.py --window zoom_kornik.npz --frames register_frames --out t37_global
       python3 t25_aggregation.py --nodes t25_raw/t25_windows_raw.npz --frames register_frames --out t37_global
       python3 t25_aggregation.py --banked t25_regions_words.npz --frames register_frames --out t37_global"""
import sys, os, json, argparse, numpy as np
from register import load_model, encode, unit, prefix_of, class_str

STRATA = {10: 'tree', 30: 'grass', 40: 'crop', 60: 'bare', 20: 'shrub', 50: 'built', 80: 'water', 90: 'wetland', 70: 'snow', 100: 'moss'}
TESTED = ('tree', 'grass', 'crop', 'bare')

def majority(v):
    u, c = np.unique(v, return_counts=True); k = int(np.argmax(c)); return int(u[k]), float(c[k] / len(v))

def tile_test(model, X, w, depth=2):
    """X the tile's unit embeddings (m x 64), w their words: the prefix of the renormalised mean against the majority prefix."""
    pm, share = majority(prefix_of(w, depth)); xm = unit(X.mean(0, keepdims=True)); _, _, wm = encode(model, xm.astype(np.float32))
    return int(prefix_of(wm, depth)[0]), pm, share, int(wm[0])

def run_tiles(model, X, wc, w, n, size, stride):
    rows = []
    for r0 in range(0, n - size + 1, stride):
        for c0 in range(0, n - size + 1, stride):
            sl = (slice(r0, r0 + size), slice(c0, c0 + size)); Xt = X[sl].reshape(-1, 64); wt = w[sl].reshape(-1); lab, lshare = majority(wc[sl].reshape(-1))
            p_mean, p_maj, pshare, wm = tile_test(model, Xt, wt)
            d1_mean, d1_maj = p_mean >> 4, p_maj >> 4
            rows.append(dict(r0=r0, c0=c0, label=lab, label_share=round(lshare, 3), prefix_mean=p_mean, prefix_majority=p_maj, majority_share=round(pshare, 3),
                             agree2=int(p_mean == p_maj), agree1=int(d1_mean == d1_maj), class_mean=class_str(prefix_of(np.array([wm], np.uint32), 4)[0])))
    return rows

def summarise(rows, by='label'):
    out = {}
    for name in sorted({STRATA.get(r[by], str(r[by])) for r in rows}):
        rs = [r for r in rows if STRATA.get(r[by], str(r[by])) == name]
        out[name] = dict(tiles=len(rs), agree_depth2=round(float(np.mean([r['agree2'] for r in rs])), 3), agree_depth1=round(float(np.mean([r['agree1'] for r in rs])), 3),
                         majority_share_median=round(float(np.median([r['majority_share'] for r in rs])), 3))
    out['all'] = dict(tiles=len(rows), agree_depth2=round(float(np.mean([r['agree2'] for r in rows])), 3), agree_depth1=round(float(np.mean([r['agree1'] for r in rows])), 3),
                      majority_share_median=round(float(np.median([r['majority_share'] for r in rows])), 3))
    return out

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--window'); ap.add_argument('--nodes'); ap.add_argument('--banked'); ap.add_argument('--frames', default='register_frames'); ap.add_argument('--out', default='t37_global')
    a = ap.parse_args(); model = load_model(a.frames); os.makedirs(a.out, exist_ok=True); res = dict(protocol='M10', depth=2)
    if a.window:
        d = np.load(a.window); n = int(d['size']); X = unit(d['X'].reshape(-1, 64).astype(np.float32)); wc = d['wc']
        _, _, w = encode(model, X); X = X.reshape(n, n, 64); w = w.reshape(n, n)
        t100 = run_tiles(model, X, wc, w, n, 10, 10); t1k = run_tiles(model, X, wc, w, n, 100, 100); t1k_s = run_tiles(model, X, wc, w, n, 100, 20)
        res.update(mode='window', window=os.path.basename(a.window), centre=d['centre'].tolist(), pixels=n * n,
                   m100=summarise(t100), m1000=summarise(t1k), m1000_sliding=summarise(t1k_s), tiles_100m=t100, tiles_1km=t1k)
        for nm, s in (('100 m, 625 tiles', res['m100']), ('1 km, 4 tiles', res['m1000']), ('1 km, sliding stride 200 m', res['m1000_sliding'])):
            print(nm + ': ' + '; '.join(f"{k} {v['agree_depth2']:.2f} (d1 {v['agree_depth1']:.2f}, n {v['tiles']}, majority share {v['majority_share_median']:.2f})" for k, v in s.items()))
        tag = 'kornik'
    elif a.nodes:
        d = np.load(a.nodes); Xw = d['X']; y = d['y']; N, n = Xw.shape[0], Xw.shape[1]; rows100, rows1k = [], []; words = np.zeros((N, n, n), np.uint32); means = np.zeros((N, 2, 64), np.float32)
        for i in range(N):
            X = unit(Xw[i].reshape(-1, 64).astype(np.float32)); _, _, w = encode(model, X); X = X.reshape(n, n, 64); w = w.reshape(n, n); c = n // 2; words[i] = w
            for size, rows in ((10, rows100), (n, rows1k)):
                sl = (slice(c - size // 2, c - size // 2 + size), slice(c - size // 2, c - size // 2 + size)) if size < n else (slice(0, n), slice(0, n))
                p_mean, p_maj, pshare, wm = tile_test(model, X[sl].reshape(-1, 64), w[sl].reshape(-1)); means[i, 0 if size < n else 1] = unit(X[sl].reshape(-1, 64).mean(0, keepdims=True))[0]
                rows.append(dict(node=i, lon=float(d['lon'][i]), lat=float(d['lat'][i]), region=str(d['region'][i]), label=int(y[i]), prefix_mean=p_mean, prefix_majority=p_maj,
                                 majority_share=round(pshare, 3), agree2=int(p_mean == p_maj), agree1=int(p_mean >> 4 == p_maj >> 4), class_mean=class_str(prefix_of(np.array([wm], np.uint32), 4)[0])))
        res.update(mode='nodes', windows=int(N), window_pixels=int(n), m100=summarise(rows100), m1000=summarise(rows1k), tiles_100m=rows100, tiles_1km=rows1k)
        for reg in sorted(set(str(x) for x in d['region'])):
            res.setdefault('by_region', {})[reg] = dict(m100=summarise([r for r in rows100 if r['region'] == reg]), m1000=summarise([r for r in rows1k if r['region'] == reg]))
        for nm, s in (('100 m', res['m100']), ('1 km', res['m1000'])):
            print(nm + ': ' + '; '.join(f"{k} {v['agree_depth2']:.2f} (d1 {v['agree_depth1']:.2f}, n {v['tiles']})" for k, v in s.items()))
        tag = 'regions'
        np.savez_compressed('t25_regions_words.npz', word=words, mean100=means[:, 0], mean1k=means[:, 1], lon=d['lon'], lat=d['lat'], y=y, region=d['region'], index=d['index'])
        print('banked t25_regions_words.npz (the words of every pixel, the renormalised means at 100 m and 1 km, the nodes)')
    if a.banked:
        d = np.load(a.banked); words, y = d['word'], d['y']; N, n = words.shape[0], words.shape[1]; c = n // 2; rows100, rows1k = [], []
        for i in range(N):
            w = words[i]
            for size, rows, mean in ((10, rows100, d['mean100'][i]), (n, rows1k, d['mean1k'][i])):
                sl = (slice(c - size // 2, c - size // 2 + size), slice(c - size // 2, c - size // 2 + size)) if size < n else (slice(0, n), slice(0, n))
                p_maj, pshare = majority(prefix_of(w[sl].reshape(-1), 2)); _, _, wm = encode(model, unit(mean[None, :]).astype(np.float32)); p_mean = int(prefix_of(wm, 2)[0])
                rows.append(dict(node=i, lon=float(d['lon'][i]), lat=float(d['lat'][i]), region=str(d['region'][i]), label=int(y[i]), prefix_mean=p_mean, prefix_majority=p_maj,
                                 majority_share=round(pshare, 3), agree2=int(p_mean == p_maj), agree1=int(p_mean >> 4 == p_maj >> 4), class_mean=class_str(prefix_of(np.array([wm[0]], np.uint32), 4)[0])))
        res.update(mode='banked', windows=int(N), window_pixels=int(n), m100=summarise(rows100), m1000=summarise(rows1k), tiles_100m=rows100, tiles_1km=rows1k)
        for reg in sorted(set(str(x) for x in d['region'])):
            res.setdefault('by_region', {})[reg] = dict(m100=summarise([r for r in rows100 if r['region'] == reg]), m1000=summarise([r for r in rows1k if r['region'] == reg]))
        for nm, s in (('100 m', res['m100']), ('1 km', res['m1000'])):
            print(nm + ': ' + '; '.join(f"{k} {v['agree_depth2']:.2f} (d1 {v['agree_depth1']:.2f}, n {v['tiles']})" for k, v in s.items()))
        tag = 'regions_banked'
    res['verdict'] = {k: dict(m100=res['m100'].get(k, {}).get('agree_depth2'), m1000=res['m1000'].get(k, {}).get('agree_depth2'),
                              pass_100m=(res['m100'].get(k, {}).get('agree_depth2') or 0) >= 0.9, pass_1km=(res['m1000'].get(k, {}).get('agree_depth2') or 0) >= 0.8) for k in TESTED}
    print('M10 verdict:', res['verdict'])
    json.dump(res, open(os.path.join(a.out, f't25_{tag}.json'), 'w'), indent=1); print('written', os.path.join(a.out, f't25_{tag}.json'))

if __name__ == '__main__': main()
