"""sectors.py -- T12 of the 41-landuse blueprint, executed under the frozen validation protocol
(reports/validation-design.md): the sector design on the global census.  Per WorldCover class, the frame of
record under R1-R5 on the labelled census nodes outside the three test regions (protocol F3: the regions are
pure hold-out), the arc-or-circle status and the origin of rule R3 (Def. 3.3 of the paper), the twelve sectors
at L2 and L3, the sector width in collision radii, the sector occupancy; then the two statistics of M11 read on
the census nodes under the block rule S4 (0.5-degree blocks, 70 % of blocks train the frames, 30 % are
evaluated, seed 13, five repetitions, mean reported): the prefix purity of the ten nearest 64-D neighbours
(cosine) and the ring property (Spearman of mean sector-centroid cosine against sector distance 1-6).
Sector distance follows the design: cyclic on a circle, interval on an arc (the cyclic reading on arcs is
reported as a diagnostic).  Chart-grade [approx]; deterministic (seed 13).

Usage: python3 sectors.py <nodes.npz> <outdir> [--probes N]
  nodes.npz: X (n x 64), y (WorldCover code), lon, lat.
Outputs: <outdir>/sector_frames_global.npz (the frame data of record: per class mu, comp (4), comp2 (2), tail (32), meta,
  and the k-means centres km2 / km3 of an unordered level, empty where the level is a ring), <outdir>/t12_results.json, printed tables.
Revision 9 December 2026: R4's fallback at L3 (k-means at B3 = 12 where the second level is unordered) added to class_frames.py.
"""
import numpy as np, json, sys, os, time
from scipy.stats import spearmanr
from class_frames import fit_frame, encode, support_gap, names, THETA, B2, B3, MIN_TRAIN, MIN_SECTOR, SEED

REGIONS = {  # D8 of 14 September; bounding boxes (the Central Valley box is wider than the eighteen counties)
    'Poland': (14.1, 24.2, 49.0, 54.9),
    'Central Valley': (-123.1, -117.6, 34.8, 41.2),
    'Mato Grosso': (-56.0, -53.0, -12.0, -9.0)}
LAND = (10, 20, 30, 40, 50, 60, 80, 90, 95)   # land classes of the width report (snow and moss reported too)

def in_regions(lon, lat):
    m = np.zeros(len(lon), bool); per = {}
    for k, (x0, x1, y0, y1) in REGIONS.items():
        r = (lon >= x0) & (lon <= x1) & (lat >= y0) & (lat <= y1); per[k] = int(r.sum()); m |= r
    return m, per

def support_bins(th, bins=36):
    h = np.histogram(th % (2*np.pi), bins=bins, range=(0, 2*np.pi))[0]
    return int((h > max(3, 0.002*len(th))).sum())

def sector_distance(i, j, arc, B=B2):
    d = np.abs(i - j)
    return d if arc else np.minimum(d, B - d)

MIN_POP = -(-2 * B2 // 3)   # the ring-property test needs two thirds of the sectors populated: 8 of 12 (D4), 7 of 10 (D-9)
DMAX = B2 // 2              # sector distances 1..B/2: 1..6 at twelve, 1..5 at ten

def ring_property(Xc, L, arc, B=B2, min_sector=MIN_SECTOR):
    """mean cosine between unit sector centroids at sector distance 1..B/2; Spearman over those distances."""
    C, occ = [], []
    for k in range(B):
        mk = L == k
        if mk.sum() >= min_sector:
            v = Xc[mk].mean(0); C.append(v / np.linalg.norm(v)); occ.append(k)
    out = dict(populated=len(occ), sectors=occ)
    if len(occ) < 2: return out
    C = np.array(C); occ = np.array(occ); G = C @ C.T
    for tag, a in (('design', arc), ('cyclic', False)):
        prof = []
        for d in range(1, DMAX + 1):
            vals = [G[i, j] for i in range(len(occ)) for j in range(i+1, len(occ)) if sector_distance(occ[i], occ[j], a, B) == d]
            prof.append(float(np.mean(vals)) if vals else None)
        have = [(d, v) for d, v in zip(range(1, DMAX + 1), prof) if v is not None]
        rho = float(spearmanr([d for d, _ in have], [v for _, v in have]).statistic) if len(have) >= 3 else None
        out[tag] = dict(profile=prof, spearman=rho, distances=len(have))
    return out

def topk_neighbours(X, probes, k=10, block=400):
    """indices of the k nearest nodes by cosine (X unit-normalised), the probe itself excluded."""
    out = np.empty((len(probes), k), dtype=np.int64)
    for a in range(0, len(probes), block):
        P = probes[a:a+block]; S = X[P] @ X.T
        S[np.arange(len(P)), P] = -2.0
        part = np.argpartition(-S, k, axis=1)[:, :k]
        ps = np.take_along_axis(S, part, 1); order = np.argsort(-ps, axis=1)
        out[a:a+block] = np.take_along_axis(part, order, 1)
    return out

def within_one(Li, Lj, arc, ring):
    """same sector or an adjacent one; interval adjacency on an arc, cyclic on a circle; exact match for a fallback digit."""
    if not ring: return Li == Lj
    d = np.abs(Li - Lj)
    return (d <= 1) if arc else (np.minimum(d, B2 - d) <= 1)

def digits(frames, X, y):
    """L2, L3 and the ring/arc flags per node under the given frames; -1 where the class has no frame."""
    L2 = np.full(len(X), -1); L3 = np.full(len(X), -1)
    for cls, fr in frames.items():
        m = y == cls
        if m.sum() == 0: continue
        a, _, b, _ = encode(fr, X[m]); L2[m] = a; L3[m] = b
    return L2, L3

def purity(X, y, L2, L3, frames, probes, N):
    same1 = y[N] == y[probes][:, None]
    ex2 = same1 & (L2[N] == L2[probes][:, None]); ex3 = ex2 & (L3[N] == L3[probes][:, None])
    adj2 = np.zeros_like(same1)
    for cls, fr in frames.items():
        pm = y[probes] == cls
        if pm.sum() == 0: continue
        adj2[pm] = same1[pm] & within_one(L2[N][pm], L2[probes][pm][:, None], fr['arc'], fr['ring'])
    per = {}
    for cls in frames:
        pm = y[probes] == cls
        if pm.sum() >= 100:
            per[int(cls)] = dict(n=int(pm.sum()), L1=float(same1[pm].mean()), L2=float(ex2[pm].mean()), L2_within1=float(adj2[pm].mean()), L3=float(ex3[pm].mean()))
    return dict(n=int(len(probes)), L1=float(same1.mean()), L2=float(ex2.mean()), L2_within1=float(adj2.mean()), L3=float(ex3.mean()), per_class=per)

def frame_row(fr, Xc, lab):
    L2, th, L3, _ = encode(fr, Xc)
    occ = np.bincount(L2[L2 >= 0], minlength=B2).tolist() if fr['ring'] else np.bincount(L2, minlength=B2).tolist()
    occ3 = np.bincount(L3, minlength=B3).tolist()
    pop = int(sum(c >= MIN_SECTOR for c in occ)); pop3 = int(sum(c >= MIN_SECTOR for c in occ3))
    return dict(n=int(len(Xc)), ring=fr['ring'], excess=round(fr['ladder'][0][2] - fr['ladder'][0][3], 3), m=int(fr['ladder'][0][1]),
                var=round(fr['var'], 3), arc=fr['arc'], gap_deg=round(fr['gap_deg']), support=support_bins(th),
                origin_deg=round(float(np.degrees(fr['origin']) % 360), 1), amp=round(fr['amp'], 3), cells=round(fr['cells']),
                width_cr=round(2*np.pi/B2 * fr['amp'] / THETA, 1), occupancy=occ, populated=pop,
                ring2=fr['ring2'], excess2=round(fr['ladder2'][0][2] - fr['ladder2'][0][3], 3), arc2=fr['arc2'], gap2_deg=None,
                origin2_deg=round(float(np.degrees(fr['origin2']) % 360), 1), var2=round(fr['var2'], 3), occupancy3=occ3, populated3=pop3), L2, L3

def run(nodes_path, outdir, nprobes=20000):
    t0 = time.time(); os.makedirs(outdir, exist_ok=True)
    d = np.load(nodes_path, allow_pickle=True); X = d['X'] / np.linalg.norm(d['X'], axis=1, keepdims=True); X = X.astype(np.float32)
    y = d['y'].astype(int); lon = d['lon']; lat = d['lat']; n = len(X)
    held, per_region = in_regions(lon, lat); pool = ~held
    print(f'nodes {n}; test-region nodes excluded from every fit: {int(held.sum())} {per_region}; fit pool {int(pool.sum())}')
    rs = np.random.RandomState(SEED); res = dict(n=n, held_out=per_region, pool=int(pool.sum()), design={}, ring_design={}, ring_design_L3={}, splits=[])
    # --- the design: one frame of record per class on the pool
    frames = {}; L2 = np.full(n, -1); L3 = np.full(n, -1)
    print('\n=== the design (frame of record per class, pool outside the test regions) ===')
    print(f'class       n  ring excess  m   var  arc  gap sup  origin   amp cells width | occupancy of the {B2} sectors (pop) | L3 ring excess arc')
    for cls in np.unique(y):
        m = pool & (y == cls)
        if m.sum() < MIN_TRAIN: continue
        fr = fit_frame(X[m], rs); frames[int(cls)] = fr
        row, a, b = frame_row(fr, X[y == cls], names[cls]); L2[y == cls] = a; L3[y == cls] = b
        res['design'][int(cls)] = row
        print(f"{names[cls]:9s} {row['n']:6d}  {str(row['ring'])[0]}  {row['excess']:5.2f} {row['m']:2d} {row['var']:.2f}   {str(row['arc'])[0]} {row['gap_deg']:4d} {row['support']:3d} {row['origin_deg']:6.1f} {row['amp']:.3f} {row['cells']:5d} {row['width_cr']:5.1f} | {' '.join(f'{c:5d}' for c in row['occupancy'])} ({row['populated']:2d}) | {str(row['ring2'])[0]} {row['excess2']:5.2f} {str(row['arc2'])[0]}")
    np.savez(os.path.join(outdir, 'sector_frames_global.npz'),
             **{f'{k}_{cls}': v for cls, fr in frames.items() for k, v in (('mu', fr['mu']), ('comp', fr['comp']), ('comp2', fr['comp2']), ('tail', fr['tail']),
                ('meta', np.array([fr['ring'], fr['arc'], fr['origin'], fr['ring2'], fr['arc2'], fr['origin2'], fr['amp']])),
                ('km2', fr['km2'].cluster_centers_ if fr['km2'] is not None else np.zeros((0, 64))),
                ('km3', fr['km3'].cluster_centers_ if fr['km3'] is not None else np.zeros((0, 64))))})
    # --- the ring property on the design frame, every class with >= MIN_POP populated sectors (two thirds)
    print(f'\n=== ring property on the design frame (mean sector-centroid cosine at sector distance 1..{DMAX}; Spearman; design distance | cyclic diagnostic) ===')
    for cls, fr in frames.items():
        m = y == cls
        rp = ring_property(X[m], L2[m], fr['arc']); res['ring_design'][cls] = rp
        rp3 = ring_property(X[m], L3[m], fr['arc2']); res['ring_design_L3'][cls] = rp3
        if 'design' in rp:
            pr = ' '.join(f'{v:5.2f}' if v is not None else '   --' for v in rp['design']['profile'])
            rho = rp['design']['spearman']; flag = ('PASS' if rho <= -0.9 else 'FAIL') if (rp['populated'] >= MIN_POP and rho is not None) else f'n/a (< {MIN_POP} populated)' if rp['populated'] < MIN_POP else '-'
            cyc = rp['cyclic']['spearman']
            print(f"{names[cls]:9s} {'arc' if fr['arc'] else 'circle':6s} pop {rp['populated']:2d}: {pr} | rho {rho if rho is None else round(rho,3)} {flag} | cyclic rho {cyc if cyc is None else round(cyc,3)} | L3 pop {rp3['populated']:2d} rho {rp3.get('design',{}).get('spearman')}")
    print(f'[{time.time()-t0:.0f} s]')
    # --- S4 block splits: 0.5-degree blocks, 70/30, seed 13, five repetitions
    blocks = (np.floor(lon / 0.5).astype(int) + 1000) * 10000 + (np.floor(lat / 0.5).astype(int) + 1000)
    ub = np.unique(blocks); rs = np.random.RandomState(SEED)
    print(f'\n=== S4 block splits on the census nodes: {len(ub)} blocks of 0.5 degrees, 70 % train the frames, 30 % evaluated, five repetitions ===')
    for rep in range(5):
        perm = rs.permutation(ub); ntr = int(round(0.7 * len(ub))); trb = set(perm[:ntr].tolist())
        intr = np.isin(blocks, perm[:ntr]); tr = intr & pool; ev = ~intr
        fr_rep = {}
        for cls in np.unique(y):
            m = tr & (y == cls)
            if m.sum() >= MIN_TRAIN: fr_rep[int(cls)] = fit_frame(X[m], rs)
        L2r, L3r = digits(fr_rep, X, y)
        cand = np.flatnonzero(ev & (L2r >= 0)); probes = np.sort(rs.choice(cand, min(nprobes, len(cand)), replace=False))
        N = topk_neighbours(X, probes)
        pur = purity(X, y, L2r, L3r, fr_rep, probes, N)
        rings = {}
        for cls, fr in fr_rep.items():
            m = ev & (y == cls)
            if m.sum() >= MIN_SECTOR: rings[cls] = dict(ring=fr['ring'], arc=fr['arc'], **ring_property(X[m], L2r[m], fr['arc']))
        res['splits'].append(dict(rep=rep, train_blocks=ntr, eval_blocks=len(ub) - ntr, train_nodes=int(tr.sum()), eval_nodes=int(ev.sum()), purity=pur, rings=rings))
        rp = ' '.join(f"{names[c]}:{r['design']['spearman']:.2f}" for c, r in rings.items() if 'design' in r and r['design']['spearman'] is not None and r['populated'] >= MIN_POP)
        print(f"rep {rep}: train {int(tr.sum())} eval {int(ev.sum())} probes {pur['n']} | purity L1 {pur['L1']:.3f} L1.L2 {pur['L2']:.3f} (within one {pur['L2_within1']:.3f}) L1.L2.L3 {pur['L3']:.3f} | ring rho (>= {MIN_POP} populated): {rp} [{time.time()-t0:.0f} s]")
    # --- means over the repetitions
    keys = ('L1', 'L2', 'L2_within1', 'L3'); mean_pur = {k: float(np.mean([s['purity'][k] for s in res['splits']])) for k in keys}
    res['purity_mean'] = mean_pur
    print(f"\nmean purity over five repetitions: L1 {mean_pur['L1']:.3f} | L1.L2 {mean_pur['L2']:.3f} (within one sector {mean_pur['L2_within1']:.3f}) | L1.L2.L3 {mean_pur['L3']:.3f}  -- M11 purity threshold 0.85 within one: {'PASS' if mean_pur['L2_within1'] >= 0.85 else 'FAIL'}")
    per = {}
    for cls in frames:
        vals = [s['purity']['per_class'][cls] for s in res['splits'] if cls in s['purity']['per_class']]
        if vals: per[cls] = {k: float(np.mean([v[k] for v in vals])) for k in keys}
    res['purity_mean_per_class'] = per
    print('per class (mean): ' + '; '.join(f"{names[c]} {v['L2']:.2f}/{v['L2_within1']:.2f}" for c, v in per.items()))
    ring_mean = {}
    for cls in frames:
        rhos = [s['rings'][cls]['design']['spearman'] for s in res['splits'] if cls in s['rings'] and 'design' in s['rings'][cls] and s['rings'][cls]['design']['spearman'] is not None and s['rings'][cls]['populated'] >= MIN_POP]
        pops = [s['rings'][cls]['populated'] for s in res['splits'] if cls in s['rings']]
        ring_mean[cls] = dict(spearman_mean=float(np.mean(rhos)) if rhos else None, reps=len(rhos), populated=pops)
    res['ring_mean'] = ring_mean
    print(f'ring property, mean Spearman over the repetitions with >= {MIN_POP} populated sectors: ' + '; '.join(f"{names[c]} {v['spearman_mean']:.3f} ({v['reps']} reps, pop {min(v['populated'])}-{max(v['populated'])}) {'PASS' if v['spearman_mean'] <= -0.9 else 'FAIL'}" for c, v in ring_mean.items() if v['spearman_mean'] is not None))
    print('not tested (fewer than 8 populated sectors): ' + ', '.join(f"{names[c]} (pop {min(v['populated'])}-{max(v['populated'])})" for c, v in ring_mean.items() if v['spearman_mean'] is None and v['populated']))
    json.dump(res, open(os.path.join(outdir, 't12_results.json'), 'w'), indent=1, default=str)
    print(f'[{time.time()-t0:.0f} s] written {outdir}/t12_results.json, sector_frames_global.npz')
    return res

if __name__ == '__main__':
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    npr = int(sys.argv[sys.argv.index('--probes') + 1]) if '--probes' in sys.argv else 20000
    run(args[0] if args else 'census_03.npz', args[1] if len(args) > 1 else 't12_global', npr)
