"""class_frames.py -- T11 of the 41-landuse blueprint, executed under the frozen validation protocol
(reports/validation-design.md, SHA-256 70eecbb0...60f9e): per WorldCover class, the frame-fitting rule
R1-R7 on the training nodes of each continental fold (S1), and the leave-one-continent-out metrics
M1 (sector -> |latitude| coherence, permutation null, 2-degree block bootstrap) and M2 (frame agreement).
M3 (Koppen) waits on the external table (T29).  Chart-grade [approx]; deterministic (seed 13).

Usage: python3 class_frames.py <nodes.npz> <outdir> [--balanced]
  nodes.npz: X (n x 64), y (WorldCover code), lon, lat, src (0 = tiles, 1 = census).
  --balanced: report-only variant of R1 (training continents equalised per class); never the rule of record.
Outputs: <outdir>/frames_<fold>.npz, <outdir>/t11_results.json, printed tables.
"""
import numpy as np, math, json, sys, os
from sklearn.decomposition import PCA
from sklearn.cluster import KMeans

SEED = 13; THETA = 0.021; B2 = 12; B3 = 12; K_TAIL = 32; MIN_TRAIN = 400; MIN_SECTOR = 40; EXCESS_RING = 0.30
names = {10:'tree',20:'shrub',30:'grass',40:'crop',50:'built',60:'bare',70:'snow',80:'water',90:'wetland',95:'mangrove',100:'moss'}
THRESH_CLASSES = (10, 30, 60, 80)          # M1: tree, grass, bare, water carry thresholds; M2: tree, grass, bare, crop
M2_CLASSES = (10, 30, 60, 40)

def continent(lon, lat):
    """Fixed rule of record (deviation D-1 of the protocol log: Natural Earth polygons not reachable offline)."""
    lon = np.asarray(lon); lat = np.asarray(lat); c = np.full(len(lon), 'Asia', dtype=object)
    na = (lon < -30) & ((lat > 15) | ((lat > 7) & (lon < -77))) | ((lon > -75) & (lon < -10) & (lat > 58))   # incl. Greenland
    sa = (lon < -30) & ~na & (lat > -60)
    eu = ((lon >= -25) & (lon < 40) & (lat > 35.5)) | ((lon >= 40) & (lon < 60) & (lat > 42))
    eu &= ~((lon > 26) & (lat < 42) & (lon < 45))                                                          # Turkey -> Asia
    eu &= ~((lon >= 7) & (lon < 12) & (lat < 37.5))                                                        # Tunisia -> Africa
    af = ((lon >= -18) & (lon < 35) & (lat <= 35.5) & (lat > -36)) | ((lon >= 7) & (lon < 12) & (lat < 37.5) & (lat > 30)) \
         | ((lon >= 35) & (lon < 52) & (lat < 15) & (lat > -36))
    oc = ((lon > 110) & (lat < -10)) | ((lon > 130) & (lat < 0)) | ((lon < -168) & (lat < 0))
    c[af] = 'Africa'; c[eu] = 'Europe'; c[oc] = 'Oceania'; c[na] = 'North America'; c[sa] = 'South America'
    c[lat < -60] = 'Antarctica'
    return c

def ph(Z, j=0): return np.arctan2(Z[:, 2*j+1], Z[:, 2*j])
def resultant(a): return abs(np.mean(np.exp(1j*a)))

def ladder(Z, rs):
    th0 = ph(Z, 0); perm = rs.permutation(len(Z)); out = []
    for k in range(1, min(4, Z.shape[1]//2)):
        best = max([(resultant(ph(Z, k) - m*th0), m) for m in range(-6, 7) if m != 0])
        null = resultant(ph(Z, k) - best[1]*th0[perm])
        out.append((k, best[1], float(best[0]), float(null)))
    return out

def support_gap(th, bins=36):
    h = np.histogram(th % (2*np.pi), bins=bins, range=(0, 2*np.pi))[0]
    occ = h > max(3, 0.002*len(th)); e = np.concatenate([~occ, ~occ]); best = run = 0; end = 0
    for i, v in enumerate(e):
        run = run + 1 if v else 0
        if run > best: best, end = run, i
    best = min(best, bins); gap_end_bin = (end + 1) % bins
    return best * (360 / bins), gap_end_bin * (2*np.pi / bins)

def fit_frame(Xc, rs):
    """R1-R5 on the training nodes of one class."""
    mu = Xc.mean(0); R = Xc - mu
    p = PCA(8, random_state=SEED).fit(R); Z = p.transform(R)
    lad = ladder(Z, rs); ring = (lad[0][2] - lad[0][3]) >= EXCESS_RING
    th = ph(Z, 0); gap_deg, gap_end = support_gap(th)
    arc = gap_deg > 60
    origin = gap_end if arc else (np.angle(np.mean(np.exp(1j*th))) - np.pi/B2)
    # second ring on the residual after planes 0-1 (components 0..3)
    R2 = R - Z[:, :4] @ p.components_[:4]
    p2 = PCA(4, random_state=SEED).fit(R2); Z2 = p2.transform(R2); lad2 = ladder(Z2, rs)
    ring2 = (lad2[0][2] - lad2[0][3]) >= EXCESS_RING
    th2 = ph(Z2, 0); gap2, gap_end2 = support_gap(th2); arc2 = gap2 > 60
    origin2 = gap_end2 if arc2 else (np.angle(np.mean(np.exp(1j*th2))) - np.pi/B3)
    R3 = R2 - Z2[:, :2] @ p2.components_[:2]
    sub = rs.choice(len(R3), min(len(R3), 8000), replace=False)
    km = KMeans(n_clusters=K_TAIL, n_init=2, random_state=SEED).fit(R3[sub])
    amp = float(np.hypot(Z[:, 0], Z[:, 1]).mean())
    # unordered fallback digits (k-means at the same branching) for levels declared not rings
    km2 = KMeans(n_clusters=B2, n_init=2, random_state=SEED).fit(R[sub]) if not ring else None
    km3 = KMeans(n_clusters=B3, n_init=2, random_state=SEED).fit(R2[sub]) if not ring2 else None   # R4: the same criterion and fallback at L3 (added 9 Dec 2026, T12)
    return dict(mu=mu, comp=p.components_[:4], ring=bool(ring), ladder=lad, arc=bool(arc), gap_deg=float(gap_deg), origin=float(origin),
                var=float(p.explained_variance_ratio_[:2].sum()), amp=amp, cells=float(2*np.pi*amp/THETA),
                comp2=p2.components_[:2], ring2=bool(ring2), ladder2=lad2, arc2=bool(arc2), origin2=float(origin2),
                var2=float(p2.explained_variance_ratio_[:2].sum()), tail=km.cluster_centers_, km2=km2, km3=km3)

def encode(fr, Xc):
    R = Xc - fr['mu']; Z = R @ fr['comp'].T
    th = np.arctan2(Z[:, 1], Z[:, 0])
    L2 = np.floor(((th - fr['origin']) % (2*np.pi)) / (2*np.pi) * B2).astype(int) if fr['ring'] else fr['km2'].predict(R)
    R2 = R - Z @ fr['comp']; Z2 = R2 @ fr['comp2'].T; th2 = np.arctan2(Z2[:, 1], Z2[:, 0])
    L3 = np.floor(((th2 - fr['origin2']) % (2*np.pi)) / (2*np.pi) * B3).astype(int) if (fr['ring2'] or fr.get('km3') is None) else fr['km3'].predict(R2)
    R3 = R2 - Z2 @ fr['comp2']; tail = np.argmin(((R3[:, None, :] - fr['tail'][None, :, :])**2).sum(-1), axis=1) if len(R3) < 20000 else \
        np.concatenate([np.argmin(((R3[a:a+5000, None, :] - fr['tail'][None, :, :])**2).sum(-1), axis=1) for a in range(0, len(R3), 5000)])
    return L2, th, L3, tail

def m1(L2_tr, lat_tr, L2_te, lat_te, rs, nboot=500, nperm=1000, blocks_te=None):
    """sector -> median |lat| on held-out against training; r, mean |delta|, permutation percentile, block bootstrap CI."""
    def curves(L2a, la, L2b, lb):
        ra, rb = [], []
        for k in range(B2):
            a = L2a == k; b = L2b == k
            if a.sum() >= MIN_SECTOR and b.sum() >= MIN_SECTOR: ra.append(np.median(np.abs(la[a]))); rb.append(np.median(np.abs(lb[b])))
        return np.array(ra), np.array(rb)
    ra, rb = curves(L2_tr, lat_tr, L2_te, lat_te)
    if len(ra) < 3: return dict(sectors=int(len(ra)))
    r = float(np.corrcoef(ra, rb)[0, 1]); dl = float(np.mean(np.abs(ra - rb)))
    perm_r = []
    for _ in range(nperm):
        Lp = rs.permutation(L2_te); pa, pb = curves(L2_tr, lat_tr, Lp, lat_te)
        perm_r.append(np.corrcoef(pa, pb)[0, 1] if len(pa) >= 3 else np.nan)
    perm_r = np.array(perm_r); pct = float(np.nanmean(perm_r < r))
    boot = []
    if blocks_te is not None:
        ub = np.unique(blocks_te); order = np.argsort(blocks_te, kind='stable'); sb = blocks_te[order]
        starts = np.searchsorted(sb, ub); ends = np.searchsorted(sb, ub, side='right'); groups = {b: order[s:e] for b, s, e in zip(ub, starts, ends)}
        for _ in range(nboot):
            pick = rs.choice(ub, len(ub), replace=True); idx = np.concatenate([groups[b] for b in pick])
            ba, bb = curves(L2_tr, lat_tr, L2_te[idx], lat_te[idx])
            if len(ba) >= 3: boot.append(np.corrcoef(ba, bb)[0, 1])
    ci = (float(np.percentile(boot, 5)), float(np.percentile(boot, 95))) if len(boot) > 50 else None
    return dict(sectors=int(len(ra)), r=r, dlat=dl, perm_pct=pct, ci=ci, curve_train=ra.tolist(), curve_test=rb.tolist())

def m2(fr_train, Xte, rs):
    """frame agreement: phase of the training frame against the phase of a frame fitted on the held-out continent alone."""
    if len(Xte) < MIN_TRAIN: return None
    fr_te = fit_frame(Xte, rs)
    _, th_tr, _, _ = encode(fr_train, Xte); _, th_te, _, _ = encode(fr_te, Xte)
    agree = max(resultant(th_tr - s*th_te) for s in (1, -1)); null = resultant(th_tr - th_te[rs.permutation(len(th_te))])
    return dict(agree=float(agree), null=float(null), ring_te=fr_te['ring'])

def balanced_subset(mtr, cont, rs):
    """Report-only variant (not R1): equalise the training continents of a class -- every continent with more nodes
    than the median per-continent count (over continents with >= 100 nodes) is subsampled to that median."""
    idx = np.flatnonzero(mtr); cs = cont[idx]; u, k = np.unique(cs, return_counts=True)
    big = k[k >= 100]; q = int(np.median(big)) if len(big) else len(idx); keep = []
    for c, n in zip(u, k):
        ii = idx[cs == c]; keep.append(ii if n <= q else rs.choice(ii, q, replace=False))
    m = np.zeros_like(mtr); m[np.concatenate(keep)] = True; return m

def run(nodes_path, outdir, balance=False):
    d = np.load(nodes_path, allow_pickle=True); X = d['X'] / np.linalg.norm(d['X'], axis=1, keepdims=True); y = d['y'].astype(int)
    lon = d['lon']; lat = d['lat']; src = d['src']; cont = continent(lon, lat); os.makedirs(outdir, exist_ok=True)
    blocks = (np.floor(lon / 2).astype(int) * 1000 + np.floor(lat / 2).astype(int))
    rs = np.random.RandomState(SEED); results = {}
    folds = [c for c in ['North America', 'South America', 'Europe', 'Africa', 'Asia', 'Oceania'] if (cont == c).sum() > 0]
    print('nodes', len(X), '| per continent:', {c: int((cont == c).sum()) for c in folds}, '| balanced training (report-only)' if balance else '| protocol R1')
    for fold in folds:
        te = cont == fold; tr = ~te & (cont != 'Antarctica'); results[fold] = {}
        frames = {}
        for cls in np.unique(y):
            mtr = tr & (y == cls); mte = te & (y == cls)
            if mtr.sum() < MIN_TRAIN: continue
            mfit = balanced_subset(mtr, cont, rs) if balance else mtr
            fr = fit_frame(X[mfit], rs); frames[cls] = fr
            row = dict(n_train=int(mtr.sum()), n_test=int(mte.sum()), ring=fr['ring'], excess=round(fr['ladder'][0][2] - fr['ladder'][0][3], 3),
                       m=fr['ladder'][0][1], var=round(fr['var'], 3), arc=fr['arc'], gap_deg=round(fr['gap_deg']), cells=round(fr['cells']),
                       ring2=fr['ring2'], excess2=round(fr['ladder2'][0][2] - fr['ladder2'][0][3], 3))
            if mte.sum() >= MIN_TRAIN:
                L2tr, _, _, _ = encode(fr, X[mtr]); L2te, _, _, _ = encode(fr, X[mte])
                row['M1'] = m1(L2tr, lat[mtr], L2te, lat[mte], rs, blocks_te=blocks[mte])
                row['M2'] = m2(fr, X[mte], rs)
            results[fold][int(cls)] = row
        np.savez(os.path.join(outdir, f'frames_{fold.replace(" ", "_")}.npz'),
                 **{f'{k}_{cls}': v for cls, fr in frames.items() for k, v in (('mu', fr['mu']), ('comp', fr['comp']), ('comp2', fr['comp2']), ('tail', fr['tail']),
                    ('meta', np.array([fr['ring'], fr['arc'], fr['origin'], fr['ring2'], fr['arc2'], fr['origin2'], fr['amp']])))})
        # print the fold table
        print(f'\n=== fold: held-out {fold} ===')
        print('class     n_tr   n_te  ring excess  var  arc gap  cells | M1 sectors r     |dlat| perm%  CI          | M2 agree null')
        for cls, row in results[fold].items():
            m1r = row.get('M1', {}); m2r = row.get('M2') or {}
            s1 = f"{m1r.get('sectors','-'):>3} {m1r.get('r', float('nan')):5.2f} {m1r.get('dlat', float('nan')):5.1f} {100*m1r.get('perm_pct', float('nan')):5.1f} {str([round(x,2) for x in m1r['ci']]) if m1r.get('ci') else '-':12s}" if m1r else ' (n_te < 400)'
            s2 = f"{m2r.get('agree', float('nan')):5.2f} {m2r.get('null', float('nan')):5.2f}" if m2r else ''
            flag = ''
            if m1r.get('r') is not None and cls in THRESH_CLASSES and m1r.get('sectors', 0) >= 4:
                flag = ' PASS' if (m1r['r'] >= 0.8 and m1r['dlat'] <= 10) else ' FAIL'
            print(f"{names[cls]:9s} {row['n_train']:6d} {row['n_test']:6d}  {str(row['ring'])[0]}  {row['excess']:5.2f} {row['var']:.2f}  {str(row['arc'])[0]} {row['gap_deg']:4d} {row['cells']:4d} | {s1} | {s2}{flag}")
    json.dump(results, open(os.path.join(outdir, 't11_results.json'), 'w'), indent=1, default=str)
    return results

if __name__ == '__main__':
    run(sys.argv[1] if len(sys.argv) > 1 else 'nodes.npz', sys.argv[2] if len(sys.argv) > 2 else 't11_out', balance='--balanced' in sys.argv)
