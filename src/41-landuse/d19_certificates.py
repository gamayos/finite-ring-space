"""d19_certificates.py -- decision D19 of the T33 report, resolved by a push (9 December 2026): what each seriation
certificate measures, on the census frames of record, for the six classes on which the ladder threshold (R2, plane-1
excess >= 0.30) and the spectrum certificate (M16, h >= 0.05 against a Gaussian control <= 0.02) disagree.
Three tests per class, all against the same frame of record (class_frames.fit_frame on the labelled census nodes outside
the three test regions, refitted in T12's order and seed):
  (i)   is h a statistic of order?  The field's twelve unit sector centroids (by phase) give the Gram G; h is recomputed
        with the sector order scrambled (2,000 random permutations) -- an order statistic falls under scrambling, a
        statistic of lumpiness does not; the same for the Gaussian control's Gram;
  (ii)  is h raised by lumps without order?  A four-component Gaussian mixture matched to the class (k-means K = 4 on the
        class, each component with its cluster's mean and covariance and weight; the same n; renormalised to the sphere),
        put through the same rule: its plane-1 excess and its h; and the same with twelve components;
  (iii) is the weak lock a pooling artefact?  The plane-1 excess refitted per continent (coordinate rule D-1 of the
        protocol, class_frames.continent) on the class's census nodes of that continent (>= 400 nodes), with the pooled
        excess and its permutation null (200 draws) beside it; the verdict count at the thresholds 0.20, 0.25, 0.30, 0.35.
Chart-grade [approx]; seed 13; deterministic.  Usage: python3 d19_certificates.py <nodes.npz> <t12 design json> [outdir]"""
import numpy as np, sys, json, os, time
from sklearn.cluster import KMeans
from class_frames import fit_frame, names, continent, MIN_TRAIN, SEED, EXCESS_RING, ph, resultant
from sectors import in_regions
from seriation_spectrum import gram_spectrum, sectors_of, L
from design import B2   # D37-a

def unit_centroids(Xu, sec, min_occ=20):
    occ = np.array([(sec == s).sum() for s in range(L)]); idx = np.flatnonzero(occ >= min_occ)
    C = np.array([Xu[sec == s].mean(0) for s in idx]); C /= np.linalg.norm(C, axis=1, keepdims=True)
    return C @ C.T, idx

def h_of_order(G, idx, order):
    """h of the Gram read with the populated sectors placed in the given cyclic order (a permutation of their positions)."""
    pos = {s: order[i] for i, s in enumerate(idx)}
    pairs = [(s, t) for s in idx for t in idx if s != t]
    dist = np.array([min((pos[s] - pos[t]) % L, (pos[t] - pos[s]) % L) for s, t in pairs]); val = np.array([G[i, j] for i, s in enumerate(idx) for j, t in enumerate(idx) if s != t])
    g = np.array([val[dist == k].mean() if (dist == k).any() else np.nan for k in range(1, L // 2 + 1)])
    prof = np.array([1.0] + [np.nan_to_num(g[min(k, L - k) - 1], nan=0.0) for k in range(1, L)])
    lam = np.maximum(np.real(np.fft.fft(prof)), 0); share = (lam / lam.sum())[:L // 2 + 1]
    return float((share[2] + share[3]) / (1 - share[0])) if 1 - share[0] > 1e-9 else float('nan')

def scramble_test(Xu, th, origin, rs, n_perm=2000):
    sec = sectors_of(th, origin); G, idx = unit_centroids(Xu, sec)
    h_field = h_of_order(G, idx, list(idx)); hs = []
    for _ in range(n_perm):
        hs.append(h_of_order(G, idx, list(rs.permutation(idx))))
    hs = np.array(hs)
    return dict(h=h_field, scrambled_median=float(np.median(hs)), scrambled_5_95=[float(np.percentile(hs, 5)), float(np.percentile(hs, 95))],
                percentile_of_field=float((hs < h_field).mean() * 100), populated=int(len(idx)))

def mixture_control(Xc, K, rs):
    sub = rs.choice(len(Xc), min(len(Xc), 40000), replace=False); km = KMeans(n_clusters=K, n_init=2, random_state=SEED).fit(Xc[sub])
    lab = km.predict(Xc); parts = []
    for k in range(K):
        m = lab == k; nk = int(m.sum())
        if nk < 70: continue
        parts.append(rs.multivariate_normal(Xc[m].mean(0), np.cov(Xc[m].T.astype(np.float64)), size=nk))
    G = np.concatenate(parts); G = (G / np.linalg.norm(G, axis=1, keepdims=True)).astype(np.float32)
    return G[rs.permutation(len(G))]

def ladder_null(Z, m, rs, n=200):
    th0 = ph(Z, 0); th1 = ph(Z, 1); obs = resultant(th1 - m * th0)
    null = np.array([resultant(th1 - m * th0[rs.permutation(len(Z))]) for _ in range(n)])
    return float(obs), float(null.mean()), float(null.std()), float(np.percentile(null, 99))

def excess_and_h(fr, X):
    R = X - fr['mu']; Z = R @ fr['comp'].T; th = np.arctan2(Z[:, 1], Z[:, 0])
    f = gram_spectrum(X, sectors_of(th, fr['origin']))
    return float(fr['ladder'][0][2] - fr['ladder'][0][3]), f.get('h', float('nan')), f.get('r2', float('nan')), th

def run(nodes_path, design_json, outdir='d19_global'):
    t0 = time.time(); os.makedirs(outdir, exist_ok=True)
    d = np.load(nodes_path, allow_pickle=True); X = (d['X'] / np.linalg.norm(d['X'], axis=1, keepdims=True)).astype(np.float32); y = d['y'].astype(int)
    lon, lat = d['lon'], d['lat']; held, _ = in_regions(lon, lat); pool = ~held; cont = continent(lon, lat)
    design = json.load(open(design_json))['design']; rs = np.random.RandomState(SEED); frames = {}
    for cls in np.unique(y):
        m = pool & (y == cls)
        if m.sum() >= MIN_TRAIN: frames[int(cls)] = fit_frame(X[m], rs)
    res = {}
    print('class      n   | (i) h field | scrambled median (5-95)  pct | ctrl h | ctrl scrambled | (ii) mix4: exc  h | mix12: exc  h | (iii) pooled exc (null mean, sd, p99) | per continent exc (n>=400) | verdicts @0.20/0.25/0.30/0.35')
    for cls, fr in frames.items():
        m = pool & (y == cls); Xc = X[m]; ex, hf, r2, th = excess_and_h(fr, Xc)
        assert abs(ex - design[str(cls)]['excess']) < 0.0051
        sc = scramble_test(Xc, th, fr['origin'], rs)
        # the Gaussian control, as in T33
        Gc = rs.multivariate_normal(Xc.mean(0), np.cov(Xc.T.astype(np.float64)), size=len(Xc)); Gc = (Gc / np.linalg.norm(Gc, axis=1, keepdims=True)).astype(np.float32)
        frc = fit_frame(Gc, rs); exc, hc, r2c, thc = excess_and_h(frc, Gc); scc = scramble_test(Gc, thc, frc['origin'], rs, 500)
        # (ii) mixture controls
        mix = {}
        for K in (4, B2):
            Gm = mixture_control(Xc, K, rs); frm = fit_frame(Gm, rs); exm, hm, r2m, _ = excess_and_h(frm, Gm); mix[K] = dict(excess=exm, h=hm, r2=r2m, n=int(len(Gm)))
        # (iii) the pooled null and the per-continent lock
        R = Xc - fr['mu']; Z = R @ fr['comp'].T   # the frame's four components; planes 0 and 1
        obs, nmean, nsd, n99 = ladder_null(Z, int(fr['ladder'][0][1]), rs)
        per = {}
        for c in ('Africa', 'Asia', 'Europe', 'North America', 'Oceania', 'South America'):
            mc = m & (cont == c)
            if mc.sum() >= MIN_TRAIN:
                frk = fit_frame(X[mc], rs); per[c] = dict(n=int(mc.sum()), excess=float(frk['ladder'][0][2] - frk['ladder'][0][3]), m=int(frk['ladder'][0][1]))
        verd = {t: int(sum(v['excess'] >= t for v in per.values())) for t in (0.20, 0.25, 0.30, 0.35)}
        res[cls] = dict(n=int(len(Xc)), ring=bool(fr['ring']), excess=ex, h=hf, r2=r2, scramble=sc, control=dict(excess=exc, h=hc, scramble=scc), mixture=mix,
                        ladder_null=dict(observed=obs, null_mean=nmean, null_sd=nsd, null_p99=n99, z=(obs - nmean) / nsd if nsd > 0 else None), per_continent=per, continents_locking=verd)
        pc = ' '.join(f"{c[:2]}:{v['excess']:.2f}" for c, v in per.items())
        print(f"{names[cls]:9s} {len(Xc):6d} | {hf:.3f} | {sc['scrambled_median']:.3f} ({sc['scrambled_5_95'][0]:.3f}-{sc['scrambled_5_95'][1]:.3f}) {sc['percentile_of_field']:4.0f} | {hc:.3f} | {scc['scrambled_median']:.3f} | {mix[4]['excess']:.3f} {mix[4]['h']:.3f} | {mix[B2]['excess']:.3f} {mix[B2]['h']:.3f} | {ex:.3f} ({nmean:.3f}, {nsd:.3f}, {n99:.3f}) | {pc} | {verd[0.2]}/{verd[0.25]}/{verd[0.3]}/{verd[0.35]} of {len(per)}  [{time.time()-t0:.0f} s]", flush=True)
    json.dump(res, open(os.path.join(outdir, 'd19_results.json'), 'w'), indent=1, default=str)
    print(f'[{time.time()-t0:.0f} s] written {outdir}/d19_results.json')

if __name__ == '__main__':
    a = sys.argv[1:]; run(a[0], a[1], a[2] if len(a) > 2 else 'd19_global')
