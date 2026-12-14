"""t15_identity.py -- T15 of the 41-landuse blueprint, the identity test (hypothesis Y2): the annual step is the identity on a ring for
stable cover, up to the floor, and a change of residue is a change of content; the alternative it excludes is a uniform rotation of
the ring (one multiplier for every sector).  The 2022, 2023 and 2024 embeddings at the census nodes are encoded with the frames of
record (T12; L2, L3 and the tail); per class and level, the distribution of the digit change 2022 -> 2024 conditioned on the 2023
digit on stable cover, the fraction unchanged across the three years, the circular mean and resultant of the change on ring levels
(a rotation would put the mean at a constant k != 0 with a high resultant; the identity at 0), and the same at the Hansen loss
sites of 2023 (a change of content).  Stable cover (protocol S3): WorldCover 2020 = 2021 label, no Hansen loss 2019-2024, and equal
Dynamic World annual modes 2022-2024 -- the third term waits for the exports of D29-a; this run uses the first two terms and is a
REHEARSAL, not confirmatory (its numbers land nowhere until the exports are read).  Chart-grade [approx].
Usage: python3 t15_identity.py --nodes nodes_global.npz --y2022 census_03_2022.npz --y2024 census_03_2024.npz --frames sector_frames_global.npz
       --ext external_table.npz --t30 <dir of t30_external.py> --out t15_global"""
import argparse, json, os, sys, time
import numpy as np
from design import B2, B3, K_TAIL   # D37-a

NAMES = {10: 'tree', 20: 'shrub', 30: 'grass', 40: 'crop', 50: 'built', 60: 'bare', 70: 'snow', 80: 'water', 90: 'wetland', 100: 'moss'}
def key(lon, lat): return np.round(lon, 6) * 1000 + np.round(lat, 6) / 1000
def nidx(lon, lat):
    """the census grid node (i, j) = (round((lon - 0.1)/0.2), round((lat - 0.1)/0.2)), the key census_read_global.py merges by."""
    return np.round((np.asarray(lon) - 0.1) / 0.2).astype(np.int64) * 100000 + np.round((np.asarray(lat) - 0.1) / 0.2).astype(np.int64)
def match(lon, lat, lon2, lat2):
    """row of (lon2, lat2) at the same grid node as (lon, lat); the banked Americas nodes of 2023 carry a sub-pixel jitter of up to
    0.0008 degrees against the 2022/2024 assets (the same 0.2-degree node, a 10 m pixel up to 90 m away), so the match is by node, not by
    coordinate (the first run of 11 December matched by a rounded-coordinate key with a loose tolerance and paired the Americas nodes
    with nodes of the same longitude and another latitude -- the 'defect' of decision D31 was this matching, not the data)."""
    k2 = nidx(lon2, lat2); pos = {int(v): i for i, v in enumerate(k2)}; hit = np.array([pos.get(int(v), -1) for v in nidx(lon, lat)])
    return np.where(hit >= 0, hit, 0), hit >= 0

def main():
    ap = argparse.ArgumentParser()
    for k in ('nodes', 'y2022', 'y2024', 'frames', 'ext', 't30', 'out'): ap.add_argument('--' + k, required=True)
    ap.add_argument('--src', type=int, default=None, help='restrict to one census source (0 the banked Americas census, jittered pixels; 1 the global census, exact pixels)'); a = ap.parse_args(); os.makedirs(a.out, exist_ok=True); t0 = time.time()
    sys.path.insert(0, a.t30); from t30_external import record_frames, nearest
    N = np.load(a.nodes); X23 = N['X'].astype(np.float32); y = N['y']; lon = N['lon']; lat = N['lat']; n = len(y)
    A = np.load(a.y2022); B = np.load(a.y2024)
    ia, oka = match(lon, lat, A['lon'], A['lat']); ib, okb = match(lon, lat, B['lon'], B['lat']); ok3 = oka & okb
    X22 = A['X'][ia].astype(np.float32); X24 = B['X'][ib].astype(np.float32)
    E = np.load(a.ext); ie, oke = match(lon, lat, E['lon'], E['lat']); assert oke.all()
    wc20 = E['wc2020'][ie]; loss = E['loss13'][ie]   # Hansen v1.13: loss year 1..24 (2001..2024), 0 none
    if a.src is not None: ok3 &= (N['src'] == a.src)   # src 1: the global census, the same 10 m pixel in the three years; src 0: the banked Americas, the same node, a pixel up to 90 m away in 2022 and 2024
    stable = ok3 & (wc20 == y) & ~((loss >= 19) & (loss <= 24))
    changed = ok3 & (loss == 23)
    fr = record_frames(a.frames); f = np.load(a.frames)
    print(f'nodes {n}; with 2022 and 2024 {ok3.sum()}; stable (provisional, two of three terms) {stable.sum()}; Hansen loss 2023 {changed.sum()}', flush=True)
    res = dict(provisional=True, src=a.src, n=int(n), n_three_years=int(ok3.sum()), n_stable=int(stable.sum()), n_loss2023=int(changed.sum()), classes={})
    for cls, F in fr.items():
        tail = f[f'tail_{cls}']
        def enc(X):
            L2, L3, _ = F.encode(X); R = X - F.mu; Z = R @ F.comp.T; R2 = R - Z @ F.comp; Z2 = R2 @ F.comp2.T; R3 = R2 - Z2 @ F.comp2
            return L2, L3, nearest(R3, tail)
        out = {}
        for pop, m in (('stable', stable & (y == cls)), ('loss2023', changed & (y == cls))):
            if m.sum() < 40: out[pop] = dict(n=int(m.sum())); continue
            d22 = enc(X22[m]); d23 = enc(X23[m]); d24 = enc(X24[m]); e = dict(n=int(m.sum()))
            for lev, (a2, a3, a4, B_, ring) in {'L2': (d22[0], d23[0], d24[0], B2, F.ring), 'L3': (d22[1], d23[1], d24[1], B3, F.ring2), 'tail': (d22[2], d23[2], d24[2], K_TAIL, False)}.items():
                same3 = (a2 == a3) & (a3 == a4); same24 = a2 == a4
                r = dict(unchanged_3y=float(same3.mean()), unchanged_22_24=float(same24.mean()), unchanged_22_23=float((a2 == a3).mean()), unchanged_23_24=float((a3 == a4).mean()), ring=bool(ring))
                if ring:
                    dlt = (a4 - a2) % B_; th = dlt / B_ * 2 * np.pi; z = np.mean(np.exp(1j * th))
                    r['delta_mean_sectors'] = round(float(np.angle(z) / (2*np.pi) * B_), 3); r['delta_resultant'] = round(float(abs(z)), 3)
                    hist = np.bincount(dlt, minlength=B_); r['delta_hist'] = hist.tolist(); r['delta_mode'] = int(hist.argmax())
                    r['within_one'] = float(((dlt == 0) | (dlt == 1) | (dlt == B_ - 1)).mean())
                    # conditioned on the 2023 digit: the fraction unchanged per sector (identity: high in every sector; rotation: low in every sector)
                    r['unchanged_by_2023_digit'] = [round(float(same24[a3 == k].mean()), 3) if (a3 == k).sum() >= 40 else None for k in range(B_)]
                e[lev] = r
            out[pop] = e
        res['classes'][NAMES[cls]] = out
        s = out['stable']; c = out['loss2023']
        print(f"{NAMES[cls]:8s} stable n={s['n']:6d} " + (' '.join(f"{lev}: {s[lev]['unchanged_3y']:.3f}/{s[lev]['unchanged_22_24']:.3f}" + (f" d={s[lev]['delta_mean_sectors']:+.2f} R={s[lev]['delta_resultant']:.2f} w1={s[lev]['within_one']:.3f}" if s[lev]['ring'] else '') for lev in ('L2', 'L3', 'tail')) if 'L2' in s else '') + f" | loss2023 n={c['n']} " + (' '.join(f"{lev}: {c[lev]['unchanged_22_24']:.3f}" for lev in ('L2', 'L3', 'tail')) if 'L2' in c else ''), flush=True)
    json.dump(res, open(os.path.join(a.out, 't15_identity_rehearsal.json'), 'w'), indent=1, default=lambda o: o.item() if hasattr(o, 'item') else str(o))
    print(f'[{time.time()-t0:.0f} s] written {a.out}/t15_identity_rehearsal.json (REHEARSAL: stable cover without the Dynamic World term)')

if __name__ == '__main__': main()
