#!/usr/bin/env python3
"""t18_support.py -- 41-landuse T18, the support bit of the confidence layer (protocol D-7): for every product pixel, whether its
nearest census node of its prefix lies within the prefix's 10-nearest-neighbour radius. The prefix at depth 1 (the first hexadecimal
digit: the hemisphere and the biome, sixteen cells) and at depth 2 (the first byte, with L1, 256 cells): the cells of M15, a radius
wherever the pool holds at least eleven nodes of the cell. The radius of a prefix is the median cosine from a training node of the prefix to its tenth nearest training node of the
prefix (register_metrics.tenth_cos on at most 30,000 nodes, seed 13; the same statistic as M15); the bit is 1 when the pixel's largest
cosine to those nodes is at least the radius. The training nodes are the register's pool (the census outside the test regions, S2);
beside it the bit against every labelled census node, the deployed layer's reference. Pixels: the three tiles of the band (their
embeddings fetched by tile_embed.py, outside the repository), the Kornik window, the 203 aggregation windows of T25. Writes
<outdir>/t18_support.json and <outdir>/t18_support_tiles.npz (the bit per pixel of the tiles and the window, for the confidence
layer of the figure). Chart-grade [approx].
Usage: python3 t18_support.py --tiles-embed <dir> --raw t25_raw/t25_windows_raw.npz --words t25_regions_words.npz --out t37_global"""
import sys, os, json, time, argparse, numpy as np
from register import unit, prefix_of, prefix_ids, load_model
from register_metrics import tenth_cos

WC = {10: 'tree', 20: 'shrub', 30: 'grass', 40: 'crop', 50: 'built', 60: 'bare', 70: 'snow', 80: 'water', 90: 'wetland', 95: 'mangrove', 100: 'moss'}

def radii(Xp, ids, rs, cap=30000, min_n=11):
    """the 10-NN radius (cosine) and the (capped) node index set per prefix id of the pool."""
    out = {}
    for c in np.unique(ids):
        idx = np.flatnonzero(ids == c)
        if len(idx) < min_n: continue
        if len(idx) > cap: idx = np.sort(rs.choice(idx, cap, replace=False))
        out[int(c)] = dict(idx=idx, r10=float(np.median(tenth_cos(Xp[idx]))))
    return out

def support(X, pid, R, Xp, chunk=2000):
    """the bit and the nearest cosine for pixels X with prefix ids pid, against the pool rows of their prefix."""
    bit = np.zeros(len(X), np.int8); near = np.full(len(X), np.nan, np.float32); defined = np.zeros(len(X), bool)
    for c in np.unique(pid):
        if int(c) not in R: continue
        m = np.flatnonzero(pid == c); P = Xp[R[int(c)]['idx']]; r10 = R[int(c)]['r10']; defined[m] = True
        for s in range(0, len(m), chunk):
            q = m[s:s + chunk]; near[q] = (X[q] @ P.T).max(1)
        bit[m] = near[m] >= r10
    return bit, near, defined

def summarise(bit, defined, labels=None):
    out = dict(pixels=int(len(bit)), prefix_defined=float(defined.mean()), in_support=float(bit.mean()), in_support_given_defined=float(bit[defined].mean()) if defined.any() else None)
    if labels is not None:
        out['by_class'] = {WC.get(int(k), str(k)): dict(pixels=int((labels == k).sum()), in_support=float(bit[labels == k].mean())) for k in np.unique(labels) if (labels == k).sum() >= 100}
    return out

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--tiles-embed', required=True); ap.add_argument('--raw', required=True); ap.add_argument('--words', required=True)
    ap.add_argument('--kornik', default='zoom_kornik.npz'); ap.add_argument('--kornik-words', default='t37_global/zoom_kornik_register.npz'); ap.add_argument('--out', default='t37_global'); a = ap.parse_args()
    t0 = time.time(); rs = np.random.default_rng(13); model = load_model('register_frames')
    Rg = np.load('register_nodes.npz'); N = np.load('nodes_global.npz'); Xall = unit(N['X'].astype(np.float32)); wall = Rg['word'].astype(np.uint32); pool = Rg['pool']
    fitted2 = {c for (l, c) in model['frames'] if l == 3}   # the depth-2 cells with a fitted frame below them (at least 400 training nodes)
    sets = {}
    res = dict(depth1_cells={}, depth2_cells={}, sets={})
    for ref_name, ref_mask in (('pool', pool), ('all', np.ones(len(pool), bool))):
        Xp = Xall[ref_mask]; wp = wall[ref_mask]; h = (prefix_of(wp, 1) >> 3) & 1; dg = np.stack([(prefix_of(wp, 4) >> (4 * (3 - k))) & 15 for k in range(4)], 1); dg[:, 0] &= 7
        R1 = radii(Xp, prefix_ids(h, dg, 1), rs); R2 = radii(Xp, prefix_ids(h, dg, 2), rs)
        print(f'{ref_name}: {len(R1)} depth-1 cells with a radius (median r10 {np.median([v["r10"] for v in R1.values()]):.3f}), {len(R2)} depth-2 cells (median r10 {np.median([v["r10"] for v in R2.values()]):.3f}; {sum(c in fitted2 for c in R2)} with a fitted frame) ({time.time() - t0:.0f} s)', flush=True)
        if ref_name == 'pool': res['depth1_cells'] = {str(c): dict(n=int(len(v['idx'])), r10=round(v['r10'], 4)) for c, v in R1.items()}; res['depth2_cells'] = {str(c): dict(n=int(len(v['idx'])), r10=round(v['r10'], 4), fitted=bool(c in fitted2)) for c, v in R2.items()}
        # the pixel sets
        def run(name, X, words, labels):
            hh = (prefix_of(words, 1) >> 3) & 1; d = np.stack([(prefix_of(words, 4) >> (4 * (3 - k))) & 15 for k in range(4)], 1); d[:, 0] &= 7
            b1, n1, def1 = support(X, prefix_ids(hh, d, 1), R1, Xp); b2, n2, def2 = support(X, prefix_ids(hh, d, 2), R2, Xp)
            s = dict(depth1=summarise(b1, def1, labels), depth2=summarise(b2, def2, labels), nearest_cos_median_depth1=float(np.nanmedian(n1)), nearest_cos_median_depth2=float(np.nanmedian(n2)))
            res['sets'].setdefault(name, {})[ref_name] = s; print(f'  {name} [{ref_name}]: depth 1 in support {s["depth1"]["in_support"]:.3f} (cell defined {s["depth1"]["prefix_defined"]:.3f}); depth 2 {s["depth2"]["in_support"]:.3f} ({s["depth2"]["in_support_given_defined"]:.3f} where defined, {s["depth2"]["prefix_defined"]:.3f}) ({time.time() - t0:.0f} s)', flush=True)
            return b1, b2
        for reg in ('poland', 'central_valley', 'mato_grosso'):
            T = np.load(f't37_global/product_tile_{reg}.npz'); E = np.load(os.path.join(a.tiles_embed, f'tile_embed_{reg}.npz')); n = int(T['size'])
            X = unit(E['X'].reshape(-1, 64).astype(np.float32)); words = ((T['cls'].astype(np.uint32) << np.uint32(16)) | T['low'].astype(np.uint32)).reshape(-1)
            b1, b2 = run(f'tile_{reg}', X, words, T['wc'].reshape(-1)); sets[(reg, ref_name)] = (b1.reshape(n, n), b2.reshape(n, n))
        K = np.load(a.kornik); KW = np.load(a.kornik_words); nk = int(K['size'])
        b1, b2 = run('kornik', unit(K['X'].reshape(-1, 64).astype(np.float32)), KW['word'].astype(np.uint32), K['wc'].reshape(-1)); sets[('kornik', ref_name)] = (b1.reshape(nk, nk), b2.reshape(nk, nk))
        Rw = np.load(a.raw); W = np.load(a.words); assert np.array_equal(Rw['index'], W['index'])
        Xw = unit(Rw['X'].reshape(-1, 64).astype(np.float32)); ww = W['word'].reshape(-1).astype(np.uint32); lab = np.repeat(W['y'].astype(int), 100 * 100)
        run('t25_windows', Xw, ww, lab); del Xw
        for reg in ('Poland', 'Central Valley', 'Mato Grosso'):
            m = np.repeat(np.asarray(W['region']).astype(str) == reg, 100 * 100); X_r = unit(Rw['X'].reshape(-1, 64).astype(np.float32)[m]); run(f't25_windows_{reg}', X_r, ww[m], lab[m]); del X_r
    np.savez_compressed(os.path.join(a.out, 't18_support_tiles.npz'), **{f'{k[0]}_{k[1]}_depth1': v[0] for k, v in sets.items()}, **{f'{k[0]}_{k[1]}_depth2': v[1] for k, v in sets.items()})
    json.dump(res, open(os.path.join(a.out, 't18_support.json'), 'w'), indent=1); print('written', os.path.join(a.out, 't18_support.json'), f'({time.time() - t0:.0f} s)')

if __name__ == '__main__': main()
