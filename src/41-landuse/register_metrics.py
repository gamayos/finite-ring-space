#!/usr/bin/env python3
"""register_metrics.py -- T37-C2 of the 41-landuse blueprint (12 December 2026; protocol deviation D-10): the protocol's metrics per
level of the register on the folds of register_folds.py and on the frames of record of register_fit.py.
  M15 per prefix cell and held-out continent (S1): the training pool's coverage of the held-out population of the prefix (the median
      nearest cosine, the fraction within the training 10-NN radius; out of support below 0.10; deviation D-7).
  M1 per ring prefix (the biome rings; the L2 rings) and held-out continent: the per-sector median |latitude| on the held-out
      continent against the training folds (sectors with >= 40 nodes on both), Pearson r >= 0.8 and mean |delta| <= 10 degrees on
      every continent with >= 4 populated sectors; the permutation null (1,000 draws), the 2-degree block bootstrap (500 draws).
  M2 per ring prefix and held-out continent: the resultant of theta_train - s theta_heldout over the held-out nodes of the prefix,
      theta_heldout from a frame fitted on those nodes alone (the residual entering the level under the training frames), >= 0.6.
  M3 per level (the biome digit within the hemisphere; L2 within its prefix) and held-out continent: I(digit; Koeppen) / H(Koeppen |
      prefix) >= 0.6 per continent within support (D-8); every populated sector with a dominant Koeppen group at share >= 0.5; parity
      (0.9) with k-means at the same branching on the training residuals of the prefix; the adjacency test on ring prefixes
      (A-C, C-D, D-E, B-C at smaller sector distance, one-sided Mann-Whitney, p < 0.01); the same statistics against the RESOLVE biome,
      report-only.
  M11 under the block rule (S4, five repetitions): the fraction of a probe's ten nearest 64-D neighbours (among all nodes) sharing its
      prefix at depth 1, at depth 2 (exact, and within +-1 sector where L2 is a ring), at depths 3 and 4; pass >= 0.85 within +-1 at
      depth 2; the ring property on every ring prefix with two thirds of its sectors populated (6 of 8, 11 of 16) on the evaluated
      nodes: Spearman <= -0.9 between the sector distance 1..B/2 (cyclic on a circle, interval on an arc) and the mean centroid cosine.
  M16 on the frames of record, per ring prefix: the harmonic share h of the sector Gram (sectors with >= 20 nodes) of the normalised
      residual entering the level, against a Gaussian control of the same mean and covariance, normalised, the same n, the rule applied
      (the construction of T33 per prefix); the report line h >= 0.05 on the field and <= 0.02 on the control.
Usage: python3 register_metrics.py <nodes_global.npz> <external_table.npz> <external_resolve.npz> <folds dir> <register_nodes.npz>
       <register_frames stem> <outdir> [--only M1,M2,...]. [APPROX] (float32, seed 13); deterministic."""
import sys, os, json, time, numpy as np
from scipy.stats import spearmanr, mannwhitneyu
from sklearn.cluster import KMeans
from register import load_model, encode, fit_level, read_level, prefix_ids, prefix_of, class_of, unit, B1, B, CLASS_DEPTH, HEMI
from class_frames import continent, resultant, ph, SEED, MIN_TRAIN, MIN_SECTOR
from sectors import in_regions, topk_neighbours
CONTINENTS = ('North America', 'South America', 'Europe', 'Africa', 'Asia', 'Oceania')
GROUP = np.array([-1] + [0]*3 + [1]*4 + [2]*9 + [3]*12 + [4]*2); GNAME = 'ABCDE'; ADJ = {(0, 2), (2, 3), (3, 4), (1, 2)}
t0 = time.time()
def log(*a): print(f'[{time.time()-t0:6.0f} s]', *a, flush=True)
def nidx(lon, lat): return np.round((np.asarray(lon) - 0.1) / 0.2).astype(np.int64) * 100000 + np.round((np.asarray(lat) - 0.1) / 0.2).astype(np.int64)
def entropy(c):
    c = np.asarray(c, float); p = c[c > 0] / c.sum(); return float(-(p * np.log2(p)).sum())
def mi_ratio(sec, ref):
    s = np.unique(sec, return_inverse=True)[1]; k = np.unique(ref, return_inverse=True)[1]
    J = np.zeros((s.max() + 1, k.max() + 1)); np.add.at(J, (s, k), 1)
    Hs, Hk, Hj = entropy(J.sum(1)), entropy(J.sum(0)), entropy(J.ravel())
    return ((Hs + Hk - Hj) / Hk if Hk > 0 else float('nan')), Hk
def dominance(sec, kop, nsec):
    out = []
    for j in range(nsec):
        m = sec == j
        if m.sum() >= MIN_SECTOR:
            cnt = np.bincount(GROUP[kop[m]], minlength=5); out.append((j, int(m.sum()), int(cnt.argmax()), float(cnt.max() / cnt.sum())))
    return out
def adjacency(dom, arc, nsec):
    d_adj, d_non = [], []
    for a in range(len(dom)):
        for b in range(a + 1, len(dom)):
            (i, _, gi, _), (j, _, gj, _) = dom[a], dom[b]
            if gi == gj: continue
            d = abs(i - j); d = d if arc else min(d, nsec - d)
            (d_adj if (min(gi, gj), max(gi, gj)) in ADJ else d_non).append(d)
    if len(d_adj) >= 3 and len(d_non) >= 3:
        return dict(n_adj=len(d_adj), n_non=len(d_non), mean_adj=float(np.mean(d_adj)), mean_non=float(np.mean(d_non)), p=float(mannwhitneyu(d_adj, d_non, alternative='less').pvalue))
    return dict(n_adj=len(d_adj), n_non=len(d_non), p=None)
def nearest_cos(Q, P, block=2000):
    out = np.empty(len(Q), np.float32)
    for s in range(0, len(Q), block): out[s:s + block] = (Q[s:s + block] @ P.T).max(1)
    return out
def tenth_cos(P, m=5000, block=1000):
    Q = P[:m]; out = np.empty(len(Q), np.float32)
    for s in range(0, len(Q), block):
        D = Q[s:s + block] @ P.T; r = np.arange(D.shape[0]) + s; D[np.arange(D.shape[0]), r] = -2.0
        out[s:s + block] = -np.partition(-D, 9, axis=1)[:, 9]
    return out
def curves(La, la, Lb, lb, nsec):
    ra, rb = [], []
    for k in range(nsec):
        a = La == k; b = Lb == k
        if a.sum() >= MIN_SECTOR and b.sum() >= MIN_SECTOR: ra.append(np.median(np.abs(la[a]))); rb.append(np.median(np.abs(lb[b])))
    return np.array(ra), np.array(rb)
def m1(L_tr, lat_tr, L_te, lat_te, nsec, rs, blocks_te, nboot=500, nperm=1000):
    ra, rb = curves(L_tr, lat_tr, L_te, lat_te, nsec)
    if len(ra) < 3: return dict(sectors=int(len(ra)))
    r = float(np.corrcoef(ra, rb)[0, 1]); dl = float(np.mean(np.abs(ra - rb))); perm_r = []
    for _ in range(nperm):
        pa, pb = curves(L_tr, lat_tr, rs.permutation(L_te), lat_te, nsec); perm_r.append(np.corrcoef(pa, pb)[0, 1] if len(pa) >= 3 else np.nan)
    pct = float(np.nanmean(np.array(perm_r) < r)); boot = []
    ub = np.unique(blocks_te); order = np.argsort(blocks_te, kind='stable'); sb = blocks_te[order]
    starts = np.searchsorted(sb, ub); ends = np.searchsorted(sb, ub, side='right'); groups = {b: order[s:e] for b, s, e in zip(ub, starts, ends)}
    for _ in range(nboot):
        idx = np.concatenate([groups[b] for b in rs.choice(ub, len(ub), replace=True)]); ba, bb = curves(L_tr, lat_tr, L_te[idx], lat_te[idx], nsec)
        if len(ba) >= 3: boot.append(np.corrcoef(ba, bb)[0, 1])
    ci = (float(np.percentile(boot, 5)), float(np.percentile(boot, 95))) if len(boot) > 50 else None
    return dict(sectors=int(len(ra)), r=r, dlat=dl, perm_pct=pct, ci=ci, curve_train=ra.tolist(), curve_test=rb.tolist(), passed=bool(len(ra) >= 4 and r >= 0.8 and dl <= 10))
def sector_distance(i, j, arc, nsec):
    d = np.abs(i - j); return d if arc else np.minimum(d, nsec - d)
def ring_property(Xc, L, arc, nsec):
    C, occ = [], []
    for k in range(nsec):
        mk = L == k
        if mk.sum() >= MIN_SECTOR: v = Xc[mk].mean(0); C.append(v / np.linalg.norm(v)); occ.append(k)
    out = dict(populated=len(occ), sectors=occ, needed=-(-2 * nsec // 3))
    if len(occ) < 2: return out
    C = np.array(C); occ = np.array(occ); G = C @ C.T; prof = []
    for d in range(1, nsec // 2 + 1):
        vals = [G[i, j] for i in range(len(occ)) for j in range(i + 1, len(occ)) if sector_distance(occ[i], occ[j], arc, nsec) == d]
        prof.append(float(np.mean(vals)) if vals else None)
    have = [(d, v) for d, v in zip(range(1, nsec // 2 + 1), prof) if v is not None]
    rho = float(spearmanr([d for d, _ in have], [v for _, v in have]).statistic) if len(have) >= 3 else None
    out.update(profile=prof, spearman=rho, tested=bool(len(occ) >= out['needed'] and rho is not None), passed=bool(len(occ) >= out['needed'] and rho is not None and rho <= -0.9)); return out
def gram_h(Xu, sec, nsec, min_occ=20):
    occ = np.array([(sec == s).sum() for s in range(nsec)]); idx = np.flatnonzero(occ >= min_occ)
    if len(idx) < 4: return dict(sectors=int(len(idx)), h=None)
    cen = np.array([Xu[sec == s].mean(0) if occ[s] else np.zeros(Xu.shape[1]) for s in range(nsec)]); cn = cen / np.maximum(np.linalg.norm(cen, axis=1, keepdims=True), 1e-12); G = cn @ cn.T
    pairs = [(s, t) for s in idx for t in idx if s != t]; dist = np.array([min((s - t) % nsec, (t - s) % nsec) for s, t in pairs]); val = np.array([G[s, t] for s, t in pairs])
    g = np.array([val[dist == k].mean() if (dist == k).any() else np.nan for k in range(1, nsec // 2 + 1)])
    prof = np.array([1.0] + [np.nan_to_num(g[min(k, nsec - k) - 1], nan=0.0) for k in range(1, nsec)])
    lam = np.maximum(np.real(np.fft.fft(prof)), 0); share = (lam / lam.sum())[:nsec // 2 + 1]
    return dict(sectors=int(len(idx)), shares=[float(x) for x in share], h=float((share[2] + share[3]) / (1 - share[0])) if 1 - share[0] > 1e-9 else None)

def level_cells(model, level):
    """the fitted prefixes of a level: (prefix id, frame)."""
    return [(c, fr) for (l, c), fr in model['frames'].items() if l == level]

def main():
    nodes, ext_path, res_path, folds, reg_path, frames_stem, outdir = sys.argv[1:8]; only = sys.argv[sys.argv.index('--only') + 1].split(',') if '--only' in sys.argv else ['M15', 'M1', 'M2', 'M3', 'M11', 'M16']
    os.makedirs(outdir, exist_ok=True); out_path = os.path.join(outdir, 'register_metrics.json'); res = json.load(open(out_path)) if os.path.exists(out_path) else {}
    d = np.load(nodes); X = unit(d['X'].astype(np.float32)); y = d['y'].astype(int); lon = d['lon']; lat = d['lat']; n = len(X)
    held, _ = in_regions(lon, lat); pool = ~held; cont = continent(lon, lat); rs = np.random.RandomState(SEED)
    E = np.load(ext_path); pos = {int(v): i for i, v in enumerate(nidx(E['lon'], E['lat']))}; ie = np.array([pos.get(int(v), -1) for v in nidx(lon, lat)]); has = ie >= 0
    kop = np.full(n, -1); kop[has] = E['koppen'][ie[has]]; Rb = np.load(res_path); bio = np.full(n, -1); bio[has] = Rb['biome'][ie[has]]
    blocks2 = (np.floor(lon / 2.0).astype(int) + 1000) * 10000 + (np.floor(lat / 2.0).astype(int) + 1000)
    log(f'nodes {n}; Koeppen at {np.sum(kop > 0)}; RESOLVE biome at {np.sum(bio > 0)}')
    # ------------------------------------------------------------ S1: M15, M1, M2, M3 per fold
    if any(m in only for m in ('M15', 'M1', 'M2', 'M3')):
        for f in CONTINENTS:
            tag = f.replace(' ', '_'); fp = os.path.join(folds, f'fold_{tag}')
            model = load_model(fp + '_frames'); F = np.load(fp + '.npz'); ite = F['idx']; dg_te = F['digits'].astype(int); h_te = F['hemi'].astype(int)
            tr = pool & (cont != f) & (cont != 'Antarctica'); itr = np.flatnonzero(tr)
            h_tr, dg_tr, w_tr, R_tr = encode(model, X[itr], residuals=True)
            log(f'fold {f}: training {len(itr)} encoded, held out {len(ite)}')
            for level in (1, 2):
                nsec = B1 if level == 1 else B
                ids_tr = prefix_ids(h_tr, dg_tr, level - 1); ids_te = prefix_ids(h_te, dg_te, level - 1)
                for c, fr in level_cells(model, level):
                    mtr = ids_tr == c; mte = ids_te == c; key = f'{f}|L{level}|{c}'
                    name = (HEMI[c] if level == 1 else f'{HEMI[c >> 4]}{c & 15}')
                    if mte.sum() < MIN_TRAIN: continue
                    cell = res.get(key, dict(fold=f, level=level, prefix=int(c), name=name, ring=bool(fr['ring']), arc=bool(fr['arc']), n_train=int(mtr.sum()), n_test=int(mte.sum())))
                    if 'M15' in only and 'M15' not in cell:
                        a = itr[mtr]; b = ite[mte]
                        if len(a) > 30000: a = rs.choice(a, 30000, replace=False)
                        if len(b) > 10000: b = rs.choice(b, 10000, replace=False)
                        P = X[a]; r10 = float(np.median(tenth_cos(P))); near = nearest_cos(X[b], P); frac = float((near >= r10).mean())
                        cell['M15'] = dict(median_nearest_cos=float(np.median(near)), frac_within_10nn=frac, r10_cos=r10, support='in' if frac >= 0.10 else 'OUT')
                    dtr = dg_tr[mtr, level - 1]; dte = dg_te[mte, level - 1]
                    if 'M1' in only and 'M1' not in cell and fr['ring']:
                        cell['M1'] = m1(dtr, lat[itr[mtr]], dte, lat[ite[mte]], nsec, rs, blocks2[ite[mte]])
                    if 'M2' in only and 'M2' not in cell and fr['ring']:
                        Rte = F[f'res{level - 1}'][mte]; fr_te = fit_level(Rte, rs, nsec, lat[ite[mte]])
                        th_tr = ph((Rte - fr['mu']) @ fr['comp'].T); th_te = ph((Rte - fr_te['mu']) @ fr_te['comp'].T)
                        agree = max(resultant(th_tr - s * th_te) for s in (1, -1)); null = resultant(th_tr - th_te[rs.permutation(len(th_te))])
                        cell['M2'] = dict(agree=float(agree), null=float(null), ring_heldout=bool(fr_te['ring']), excess_heldout=float(fr_te['excess']), passed=bool(agree >= 0.6))
                    if 'M3' in only and 'M3' not in cell:
                        ok = kop[ite[mte]] > 0; sec = dte[ok]; kk = kop[ite[mte]][ok]
                        if ok.sum() >= MIN_TRAIN:
                            ratio, Hk = mi_ratio(sec, kk); dom = dominance(sec, kk, nsec)
                            nulls = [mi_ratio(rs.permutation(sec), kk)[0] for _ in range(200)]
                            Rtr = R_tr[level - 1][mtr]; sub = rs.choice(len(Rtr), min(len(Rtr), 8000), replace=False)
                            km = KMeans(n_clusters=nsec, n_init=2, random_state=SEED).fit(Rtr[sub] - Rtr[sub].mean(0)); mu = Rtr[sub].mean(0)
                            base = mi_ratio(km.predict(F[f'res{level - 1}'][mte][ok] - mu), kk)[0]
                            m3 = dict(n=int(ok.sum()), ratio=float(ratio), H_koppen=float(Hk), null_99=float(np.percentile(nulls, 99)), dominance=[(j, m, GNAME[g], round(s, 3)) for j, m, g, s in dom],
                                      all_dominant=bool(all(s >= 0.5 for _, _, _, s in dom) and len(dom) > 0), kmeans_ratio=float(base), parity=bool(ratio >= 0.9 * base),
                                      adjacency=adjacency(dom, fr['arc'], nsec) if fr['ring'] else None)
                            m3['passed'] = bool(ratio >= 0.6 and m3['all_dominant'] and m3['parity'])
                            okb = bio[ite[mte]] > 0
                            if okb.sum() >= MIN_TRAIN:
                                rb_, Hb = mi_ratio(dte[okb], bio[ite[mte]][okb]); m3['resolve_ratio'] = float(rb_); m3['H_resolve'] = float(Hb)
                                m3['resolve_kmeans_ratio'] = float(mi_ratio(km.predict(F[f'res{level - 1}'][mte][okb] - mu), bio[ite[mte]][okb])[0])
                            cell['M3'] = m3
                    res[key] = cell
                json.dump(res, open(out_path, 'w'), indent=1)
            log(f'fold {f}: cells {sum(1 for k in res if k.startswith(f + "|"))}')
    # ------------------------------------------------------------ S4: M11
    if 'M11' in only:
        for rep in range(5):
            key = f'S4|{rep}'
            if key in res: continue
            fp = os.path.join(folds, f'block_{rep}'); model = load_model(fp + '_frames'); Bk = np.load(fp + '.npz'); ev = Bk['eval']; dg = Bk['digits'].astype(int); h = Bk['hemi'].astype(int)
            cand = np.flatnonzero(ev); probes = np.sort(rs.choice(cand, min(20000, len(cand)), replace=False)); N = topk_neighbours(X, probes)
            pre = {k: prefix_ids(h, dg, k) for k in range(1, 5)}
            same = {f'depth_{k}': float(np.mean(pre[k][N] == pre[k][probes][:, None])) for k in range(1, 5)}
            ids1 = pre[1]; within = np.zeros(N.shape, bool)
            for c, fr in level_cells(model, 2):
                pm = ids1[probes] == c
                if not pm.any(): continue
                dp = dg[probes[pm], 1][:, None]; dn = dg[N[pm], 1]; samep = ids1[N[pm]] == c
                if fr['ring']:
                    dd = np.abs(dn - dp); within[pm] = samep & ((dd <= 1) if fr['arc'] else (np.minimum(dd, B - dd) <= 1))
                else: within[pm] = samep & (dn == dp)
            same['depth_2_within1'] = float(within.mean())
            rings = {}
            for level in (1, 2, 3, 4):
                nsec = B1 if level == 1 else B; ids = prefix_ids(h, dg, level - 1)
                for c, fr in level_cells(model, level):
                    if not fr['ring']: continue
                    m = ev & (ids == c)
                    if m.sum() >= MIN_SECTOR: rings[f'L{level}|{c}'] = dict(level=level, prefix=int(c), arc=bool(fr['arc']), n=int(m.sum()), **ring_property(X[m], dg[m, level - 1], fr['arc'], nsec))
            tested = [r for r in rings.values() if r.get('tested')]
            res[key] = dict(n_probes=int(len(probes)), purity=same, pass_purity=bool(same['depth_2_within1'] >= 0.85), rings=rings, rings_tested=len(tested), rings_passed=int(sum(r['passed'] for r in tested)))
            json.dump(res, open(out_path, 'w'), indent=1)
            log(f'block rep {rep}: purity {same}; ring property {res[key]["rings_passed"]} of {res[key]["rings_tested"]} tested rings pass')
    # ------------------------------------------------------------ the record: M16
    if 'M16' in only:
        model = load_model(frames_stem); Rg = np.load(reg_path); dg = Rg['digits'].astype(int); h = Rg['hemi'].astype(int)
        h_, dg_, w_, R = encode(model, X[pool], residuals=True); assert np.array_equal(dg_[:, :CLASS_DEPTH + 1], dg[pool][:, :CLASS_DEPTH + 1])
        ipool = np.flatnonzero(pool); m16 = {}
        for level in (1, 2, 3, 4):
            nsec = B1 if level == 1 else B; ids = prefix_ids(h_, dg_, level - 1)
            for c, fr in level_cells(model, level):
                if not fr['ring']: continue
                m = ids == c; Rc = R[level - 1][m]; sec = dg_[m, level - 1]
                field = gram_h(unit(Rc), sec, nsec)                      # the residual entering the level, normalised (T33: X at the first level, R2n below)
                mu = Rc.mean(0); sub = rs.choice(len(Rc), min(len(Rc), 20000), replace=False); cov = np.cov((Rc[sub] - mu).T)
                G = unit(rs.multivariate_normal(mu, cov, size=len(Rc)).astype(np.float32)); fr_g = fit_level(G, rs, nsec); sec_g, _ = read_level(fr_g, G)
                control = gram_h(G, sec_g, nsec)                          # the Gaussian control of the same mean and covariance, normalised, under the same rule
                m16[f'L{level}|{c}'] = dict(level=level, prefix=int(c), n=int(m.sum()), excess=float(fr['excess']), h=field['h'], sectors=field['sectors'], h_control=control['h'], ring_control=bool(fr_g['ring']), excess_control=float(fr_g['excess']), width_control=float(fr_g['width']),
                                            passed=bool(field['h'] is not None and control['h'] is not None and field['h'] >= 0.05 and control['h'] <= 0.02))
        res['M16'] = m16; json.dump(res, open(out_path, 'w'), indent=1)
        log(f'M16: {sum(v["passed"] for v in m16.values())} of {len(m16)} rings pass the report line; h field/control (ladder excess field/control) ' + ' '.join(f"{k}:{v['h']:.2f}/{v['h_control']:.2f} ({v['excess']:.2f}/{v['excess_control']:.2f})" for k, v in m16.items() if v['h'] is not None and v['h_control'] is not None))
    log('done')

if __name__ == '__main__':
    main()
