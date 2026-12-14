#!/usr/bin/env python3
"""product_applications.py -- 41-landuse T28: the application demonstrations F1, F7 and the change maps of F4 (13 December 2026).
F1, the single band's size and query time, on the three tiles of the band (602,112 pixels): the bytes per pixel of the embedding
(64 float32), of the class (uint16) and of the word (uint32), raw and zlib-compressed; the time of a prefix query on the class band
(every pixel whose prefix at depth d is a given one) against a cosine query on the embeddings (every pixel within an angle of a
reference vector), the median of twenty runs. F7, the multi-resolution products: on each tile the register of the renormalised mean
embedding of 10 x 10 blocks (100 m; 44 x 44 blocks) and of 112 x 112 blocks (1.1 km; 4 x 4), encoded with the frames of record, read
against the majority prefix of the block's pixels at depths 1 and 2 (E7's statistic), with the class counts per resolution; the
products banked. F4's demonstration, the change maps: at four sites with documented forest loss (the Hansen loss year at a census node;
change_fetch.py), the embeddings of 2022, 2023 and 2024 encoded with the 2023 frames, the depth of the first changed digit per pixel
between consecutive years, read against the Hansen loss-year band: the rate of a change at depth <= 2 on the pixels lost in the year
against the pixels never lost (M9's ratio at the pixel). Writes <outdir>/product_applications.json, t28_products.npz (the 100 m and 1.1 km words per tile) and t28_change.npz (the
words of 2023 and 2024, the first-changed-digit depths, the loss year, the true colour as drawn and WorldCover per site).
Chart-grade [approx]; the counts exact.
Usage: python3 product_applications.py --tiles-embed t18_raw --change-dir t28_raw --out t37_global"""
import sys, os, json, time, zlib, argparse, numpy as np
from register import load_model, encode, unit, prefix_of, prefix_ids, word as word_of, class_str

SITES = [('mato_grosso_2023', 'Mato Grosso', 2023), ('mato_grosso_2024', 'Mato Grosso', 2024), ('poland_2023', 'Poland', 2023), ('central_valley_2023', 'Central Valley', 2023)]
TILES = [('poland', 'Poland'), ('central_valley', 'Central Valley'), ('mato_grosso', 'Mato Grosso')]

def majority(v):
    u, c = np.unique(v, return_counts=True); k = int(np.argmax(c)); return int(u[k]), float(c[k] / len(v))

def first_change_depth(w_a, w_b):
    """the depth (1..8) of the first digit that differs between two words; 0 when equal."""
    x = (w_a.astype(np.uint32) ^ w_b.astype(np.uint32)); d = np.zeros(len(x), np.int8)
    for k in range(8):
        m = (d == 0) & (((x >> np.uint32(28 - 4 * k)) & np.uint32(15)) != 0); d[m] = k + 1
    return d

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--tiles-embed', required=True); ap.add_argument('--change-dir', required=True); ap.add_argument('--out', default='t37_global'); a = ap.parse_args()
    t0 = time.time(); model = load_model('register_frames'); res = dict(F1={}, F7={}, F4={}); products = {}; change = {}
    # ---- F1 and F7 on the tiles
    Xs, Cs, Ws = [], [], []
    for stem, name in TILES:
        T = np.load(f't37_global/product_tile_{stem}.npz'); E = np.load(os.path.join(a.tiles_embed, f'tile_embed_{stem}.npz')); n = int(T['size'])
        X = unit(E['X'].reshape(-1, 64).astype(np.float32)); cls = T['cls'].astype(np.uint16); low = T['low'].astype(np.uint16); w = ((cls.astype(np.uint32) << np.uint32(16)) | low).reshape(-1)
        Xs.append(X); Cs.append(cls.reshape(-1)); Ws.append(w)
        # F7: the products at 100 m and 1.1 km
        f7 = {}
        for label, blk, nb in (('100m', 10, 44), ('1km', 112, 4)):
            m = nb * blk; Xb = X.reshape(n, n, 64)[:m, :m].reshape(nb, blk, nb, blk, 64).mean(axis=(1, 3)).reshape(-1, 64); wb = w.reshape(n, n)[:m, :m].reshape(nb, blk, nb, blk).transpose(0, 2, 1, 3).reshape(nb * nb, -1)
            _, _, wm = encode(model, unit(Xb).astype(np.float32)); agree = {}
            for depth in (1, 2):
                pm = prefix_of(wm, depth); maj = np.array([majority(prefix_of(row, depth))[0] for row in wb]); share = np.array([majority(prefix_of(row, depth))[1] for row in wb])
                agree[f'depth{depth}'] = dict(agree=float(np.mean(pm == maj)), majority_share_median=float(np.median(share)))
            f7[label] = dict(blocks=int(nb * nb), block_pixels=int(blk), classes=int(len(np.unique(prefix_of(wm, 4)))), **agree); products[f'{stem}_{label}'] = wm.reshape(nb, nb)
        f7['10m'] = dict(classes=int(len(np.unique(cls)))); res['F7'][name] = f7
        print(f'{name}: 10 m {f7["10m"]["classes"]} classes; 100 m {f7["100m"]["classes"]} classes, agree d1 {f7["100m"]["depth1"]["agree"]:.3f} d2 {f7["100m"]["depth2"]["agree"]:.3f}; 1.1 km {f7["1km"]["classes"]} classes, agree d1 {f7["1km"]["depth1"]["agree"]:.3f} d2 {f7["1km"]["depth2"]["agree"]:.3f} ({time.time() - t0:.0f} s)', flush=True)
    X = np.concatenate(Xs); cls = np.concatenate(Cs); w = np.concatenate(Ws); N = len(w)
    raw = dict(embedding_float32=64 * 4, class_uint16=2, word_uint32=4); comp = dict(embedding_float32=len(zlib.compress(X.astype(np.float32).tobytes(), 6)) / N, class_uint16=len(zlib.compress(cls.tobytes(), 6)) / N, word_uint32=len(zlib.compress(w.tobytes(), 6)) / N)
    def timeit(f, reps=20):
        ts = []
        for _ in range(reps): t = time.perf_counter(); f(); ts.append(time.perf_counter() - t)
        return float(np.median(ts))
    target = int(cls[len(cls) // 2]); q = {}
    for depth in (1, 2, 3, 4):
        sh = 16 - 4 * depth; pv = target >> sh; q[f'prefix_depth{depth}'] = timeit(lambda: ((cls >> sh) == pv).sum())
    ref = X[len(X) // 2]; q['cosine_scan'] = timeit(lambda: ((X @ ref) >= 0.95).sum())
    res['F1'] = dict(pixels=int(N), bytes_per_pixel_raw=raw, bytes_per_pixel_zlib={k: round(v, 3) for k, v in comp.items()}, query_seconds=q, query_seconds_per_million={k: v / N * 1e6 for k, v in q.items()})
    print(f'F1: {N:,} pixels; raw bytes/pixel {raw}; zlib {{{", ".join(f"{k} {v:.2f}" for k, v in comp.items())}}}; queries ' + ', '.join(f'{k} {v * 1e3:.2f} ms' for k, v in q.items()), flush=True)
    # ---- F4: the change maps at the documented sites
    for stem, region, year in SITES:
        Z = np.load(os.path.join(a.change_dir, f'change_{stem}.npz')); n = int(Z['size']); loss = Z['lossyear'].reshape(-1).astype(int)
        words = {}
        for y in (2022, 2023, 2024): _, _, words[y] = encode(model, unit(Z[f'X{y}'].reshape(-1, 64).astype(np.float32)))
        d23 = first_change_depth(words[2022], words[2023]); d24 = first_change_depth(words[2023], words[2024]); change[f'{stem}_d23'] = d23.reshape(n, n); change[f'{stem}_d24'] = d24.reshape(n, n); change[f'{stem}_loss'] = Z['lossyear']
        for y in (2023, 2024): change[f'{stem}_w{y}'] = words[y].reshape(n, n)
        change[f'{stem}_s2'] = np.round(np.clip((Z['s2'] - 0.01) / 0.19, 0, 1) ** (1 / 1.5) * 255).astype(np.uint8); change[f'{stem}_wc'] = Z['wc']   # the true colour as drawn, banked for the figure
        lost = loss == (year - 2000); never = loss == 0; d = d23 if year == 2023 else d24
        shallow = lambda m: float(np.mean((d[m] >= 1) & (d[m] <= 2))); anyc = lambda m: float(np.mean(d[m] >= 1))
        s = dict(region=region, loss_year=year, pixels=int(n * n), lost=int(lost.sum()), never_lost=int(never.sum()), change_depth_le2_lost=shallow(lost), change_depth_le2_never=shallow(never),
                 ratio=shallow(lost) / max(shallow(never), 1e-9), any_change_lost=anyc(lost), any_change_never=anyc(never), first_digit_change_lost=float(np.mean(d[lost] == 1)), first_digit_change_never=float(np.mean(d[never] == 1)),
                 depth_hist_lost=[int(np.sum(d[lost] == k)) for k in range(9)], depth_hist_never=[int(np.sum(d[never] == k)) for k in range(9)],
                 other_transition=dict(change_depth_le2_lost=shallow(lost) if False else float(np.mean(((d24 if year == 2023 else d23)[lost] >= 1) & ((d24 if year == 2023 else d23)[lost] <= 2)))))
        res['F4'][stem] = s
        print(f'{stem}: {s["lost"]:,} pixels lost in {year}, {s["never_lost"]:,} never; a change at depth <= 2 across the loss year on {s["change_depth_le2_lost"]:.3f} of them against {s["change_depth_le2_never"]:.3f} of the never-lost ({s["ratio"]:.1f}x); any change {s["any_change_lost"]:.3f} / {s["any_change_never"]:.3f}; the first digit {s["first_digit_change_lost"]:.3f} / {s["first_digit_change_never"]:.3f} ({time.time() - t0:.0f} s)', flush=True)
    os.makedirs(a.out, exist_ok=True); np.savez_compressed(os.path.join(a.out, 't28_products.npz'), **products); np.savez_compressed(os.path.join(a.out, 't28_change.npz'), **change)
    json.dump(res, open(os.path.join(a.out, 'product_applications.json'), 'w'), indent=1); print('written', os.path.join(a.out, 'product_applications.json'), f'({time.time() - t0:.0f} s)')

if __name__ == '__main__': main()
