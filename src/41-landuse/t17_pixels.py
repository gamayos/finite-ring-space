#!/usr/bin/env python3
"""t17_pixels.py -- 41-landuse T17, protocol M11 on the test regions' pixels: prefix purity and the ring property of the register of
record on 10 m pixels. The pixels are the 203 aggregation windows of T25 (100 x 100 pixels around census nodes of the three test regions;
the words banked in t25_regions_words.npz, the embeddings in the raw windows) and the Kornik window (zoom_kornik.npz, its words in
t37_global/zoom_kornik_register.npz). The frames of record are fitted on the census outside the test regions (S2), so every pixel here
is held out. Purity: for 20,000 probe pixels (seed 13) the fraction of the ten nearest pixels by cosine sharing the probe's prefix at
depth 1 (the first hexadecimal digit), at depth 2 (exact, and within one sector where the L2 cell is a ring), at depths 3 and 4; the
neighbours taken among the pixels of the other windows (each window a block of 1 km: the analogue of the block rule S4 at 10 m, no
neighbour from the probe's own window), and beside it among all pixels. Pass: >= 0.85 within one sector at depth 2. Ring property:
on every ring prefix with two thirds of its sectors populated by at least 40 pixels, Spearman <= -0.9 between the sector distance and
the mean cosine of the sector centroids (register_metrics.ring_property). Writes <outdir>/t17_pixels.json. Chart-grade [approx].
Usage: python3 t17_pixels.py --raw t25_raw/t25_windows_raw.npz --words t25_regions_words.npz --kornik zoom_kornik.npz
                              --kornik-words t37_global/zoom_kornik_register.npz --frames register_frames --out t37_global"""
import sys, os, json, time, argparse, numpy as np
from register import load_model, unit, prefix_of, prefix_ids, B1, B
from register_metrics import ring_property, level_cells
from class_frames import MIN_SECTOR

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--raw', required=True); ap.add_argument('--words', required=True); ap.add_argument('--kornik', required=True)
    ap.add_argument('--kornik-words', required=True); ap.add_argument('--frames', default='register_frames'); ap.add_argument('--out', default='t37_global'); ap.add_argument('--probes', type=int, default=20000)
    a = ap.parse_args(); t0 = time.time(); model = load_model(a.frames)
    R = np.load(a.raw); W = np.load(a.words); assert np.array_equal(R['index'], W['index'])
    K = np.load(a.kornik); KW = np.load(a.kornik_words); nk = int(K['size'])
    X = np.concatenate([unit(R['X'].reshape(-1, 64).astype(np.float32)), unit(K['X'].reshape(-1, 64).astype(np.float32))]); nR = len(R['index']); region_R = np.asarray(R['region']).astype(str); del R
    w = np.concatenate([W['word'].reshape(-1).astype(np.uint32), KW['word'].astype(np.uint32)])
    win = np.concatenate([np.repeat(np.arange(nR), 100 * 100), np.full(nk * nk, nR)])
    region = np.concatenate([np.repeat(region_R, 100 * 100), np.full(nk * nk, 'Poland')])
    n = len(X); print(f'{n:,} pixels in {win.max() + 1} windows ({time.time() - t0:.0f} s)', flush=True)
    pre = {k: prefix_of(w, k).astype(np.int64) for k in range(1, 5)}; h = (pre[1] >> 3) & 1; dg = np.stack([(pre[4] >> (4 * (3 - k))) & 15 for k in range(4)], 1); dg[:, 0] &= 7
    ids = {l: prefix_ids(h, dg, l) for l in range(0, 4)}   # the frames' prefix ids (register.prefix_ids: the hemisphere times 16 at every level), level 0 the hemisphere
    rs = np.random.default_rng(13); probes = np.sort(rs.choice(n, a.probes, replace=False))
    k = 10; N_all = np.empty((len(probes), k), np.int64); N_oth = np.empty((len(probes), k), np.int64); CH = 40   # 40 probes a chunk: S is 40 x 2.1 M float32 (340 MB)
    for s in range(0, len(probes), CH):
        P = probes[s:s + CH]; S = X[P] @ X.T; S[np.arange(len(P)), P] = -2.0
        N_all[s:s + CH] = np.argpartition(S, -k, axis=1)[:, -k:]
        for i, p_ in enumerate(P): S[i, win == win[p_]] = -2.0
        N_oth[s:s + CH] = np.argpartition(S, -k, axis=1)[:, -k:]; del S
        if s % 2000 == 0: print(f'  probes {s}/{len(probes)} ({time.time() - t0:.0f} s)', flush=True)
    res = dict(pixels=int(n), windows=int(win.max() + 1), probes=int(len(probes)), regions={r: int((region == r).sum()) for r in np.unique(region)})
    for name, N in (('other_windows', N_oth), ('all_pixels', N_all)):
        same = {f'depth_{d}': float(np.mean(pre[d][N] == pre[d][probes][:, None])) for d in range(1, 5)}
        within = np.zeros(N.shape, bool)
        for c, fr in level_cells(model, 2):
            pm = ids[1][probes] == c
            if not pm.any(): continue
            dp = dg[probes[pm], 1][:, None]; dn = dg[N[pm], 1]; samep = ids[1][N[pm]] == c
            if fr['ring']: dd = np.abs(dn - dp); within[pm] = samep & ((dd <= 1) if fr['arc'] else (np.minimum(dd, B - dd) <= 1))
            else: within[pm] = samep & (dn == dp)
        same['depth_2_within1'] = float(within.mean()); res[f'purity_{name}'] = same
        byreg = {}
        for r in np.unique(region):
            m = region[probes] == r; byreg[r] = dict(probes=int(m.sum()), depth_2_within1=float(within[m].mean()), **{f'depth_{d}': float(np.mean(pre[d][N[m]] == pre[d][probes[m]][:, None])) for d in range(1, 5)})
        res[f'purity_{name}_by_region'] = byreg
        print(f'{name}: ' + ', '.join(f'{kk} {v:.3f}' for kk, v in same.items()), flush=True)
    res['pass_purity'] = bool(res['purity_other_windows']['depth_2_within1'] >= 0.85)
    rings = {}
    for level in (1, 2, 3, 4):
        nsec = B1 if level == 1 else B
        for c, fr in level_cells(model, level):
            if not fr['ring']: continue
            m = ids[level - 1] == c
            if m.sum() >= MIN_SECTOR: rings[f'L{level}|{c}'] = dict(level=level, prefix=int(c), arc=bool(fr['arc']), n=int(m.sum()), **ring_property(X[m], dg[m, level - 1], fr['arc'], nsec))
    tested = [r for r in rings.values() if r.get('tested')]
    res.update(rings=rings, rings_present=len(rings), rings_tested=len(tested), rings_passed=int(sum(r['passed'] for r in tested)))
    print(f'ring property: {len(rings)} ring prefixes with pixels, {len(tested)} tested (two thirds of the sectors populated), {res["rings_passed"]} passed; ' +
          '; '.join(f"{kk}: {r['populated']} sectors, rho {r.get('spearman')}" for kk, r in rings.items() if r.get('tested')), flush=True)
    os.makedirs(a.out, exist_ok=True); json.dump(res, open(os.path.join(a.out, 't17_pixels.json'), 'w'), indent=1); print('written', os.path.join(a.out, 't17_pixels.json'), f'({time.time() - t0:.0f} s)')

if __name__ == '__main__': main()
