"""seriation_certificate.py -- T33 of the 41-landuse blueprint: the seriation certificate of the class rings.
Per WorldCover class, on the pooled frame of the frozen rule R1-R5 (class_frames.fit_frame), three report-only
certificates that the ring is a circular seriation of the class -- the frame rule itself is not changed:
  (i)   the Robinson property at L2: mean cosine between pixel pairs as a function of their phase distance on the
        class ring (18 bins of 10 degrees); Spearman against distance; permutation null of the phase (300 draws);
  (ii)  the harmonic ladder to plane 3 (Diaconis-Goel-Holmes signature: plane k locks to m*theta_0);
  (iii) agreement of the ring phase with an independent circular spectral seriation of the class: the phase of the
        two leading non-trivial eigenvectors of the normalised Laplacian of the symmetric 10-NN cosine graph on a
        6,000-node subsample -- resultant of the phase difference (max over orientation; a constant rotation does
        not change it) and the Jammalamadaka-Sarma circular correlation, each with a permutation null;
  (iv)  the Robinson property at L3 on the residual after planes 0-1, with the second ring's phase.
Usage: python3 seriation_certificate.py <nodes.npz> [outfile.json].  Chart-grade [approx]; seed 13."""
import numpy as np, sys, json
from scipy.stats import spearmanr
from sklearn.neighbors import NearestNeighbors
from class_frames import fit_frame, encode, names

def robinson(phase, cos, i, j, bins=18):
    dp = np.abs((phase[i] - phase[j] + np.pi) % (2*np.pi) - np.pi); b = np.minimum((dp / np.pi * bins).astype(int), bins - 1)
    mc = np.array([cos[b == k].mean() if (b == k).sum() > 50 else np.nan for k in range(bins)]); ok = ~np.isnan(mc)
    return mc, float(spearmanr(np.arange(bins)[ok], mc[ok])[0])

def circ_corr(a, b):
    """Jammalamadaka-Sarma circular correlation."""
    da = a - np.angle(np.mean(np.exp(1j*a))); db = b - np.angle(np.mean(np.exp(1j*b)))
    return float(np.sum(np.sin(da) * np.sin(db)) / np.sqrt(np.sum(np.sin(da)**2) * np.sum(np.sin(db)**2)))

def spectral_phase(Xs, k=10):
    nn = NearestNeighbors(n_neighbors=k + 1, metric='cosine').fit(Xs); dist, idx = nn.kneighbors(Xs)
    n = len(Xs); W = np.zeros((n, n))
    for a in range(n):
        for b in idx[a, 1:]: W[a, b] = 1.0; W[b, a] = 1.0
    d = W.sum(1); Dm = 1 / np.sqrt(np.maximum(d, 1e-9)); L = np.eye(n) - (W * Dm[:, None]) * Dm[None, :]
    w, V = np.linalg.eigh(L); V = V[:, np.argsort(w)][:, 1:3]
    return np.arctan2(V[:, 1], V[:, 0]), np.sort(w)[:4]

def run(path, out):
    d = np.load(path, allow_pickle=True); X = d['X'] / np.linalg.norm(d['X'], axis=1, keepdims=True); y = d['y'].astype(int)
    rs = np.random.RandomState(13); res = {}
    print('class    n     ring exc  ladder k:m,res(null)                    | (i) L2 Robinson rho (null 5-95%)  cos<10 / cos>170 | (iii) spectral: agree (null)  circ-corr (null) | (iv) L3 Robinson rho (null)')
    for cls in (10, 20, 30, 40, 50, 60, 80):
        m = np.flatnonzero(y == cls)
        if len(m) < 400: continue
        if len(m) > 40000: m = rs.choice(m, 40000, replace=False)
        Xc = X[m]; fr = fit_frame(Xc, rs); L2, th, L3, _ = encode(fr, Xc)
        i = rs.randint(0, len(Xc), 400000); j = rs.randint(0, len(Xc), 400000); ok = i != j; i, j = i[ok], j[ok]
        cos = (Xc[i] * Xc[j]).sum(1)
        mc, rho = robinson(th, cos, i, j); null = np.array([robinson(rs.permutation(th), cos, i, j)[1] for _ in range(300)])
        # L3: residual after planes 0-1, its own phase
        R = Xc - fr['mu']; Z = R @ fr['comp'].T; R2 = R - Z @ fr['comp']; Z2 = R2 @ fr['comp2'].T; th2 = np.arctan2(Z2[:, 1], Z2[:, 0])
        R2n = R2 / np.maximum(np.linalg.norm(R2, axis=1, keepdims=True), 1e-9); cos2 = (R2n[i] * R2n[j]).sum(1)
        mc2, rho2 = robinson(th2, cos2, i, j); null2 = np.array([robinson(rs.permutation(th2), cos2, i, j)[1] for _ in range(100)])
        # spectral seriation on a 6000-node subsample
        sub = rs.choice(len(Xc), min(6000, len(Xc)), replace=False); phi, ev = spectral_phase(Xc[sub]); ths = th[sub]
        agree = max(abs(np.mean(np.exp(1j*(ths - s*phi)))) for s in (1, -1)); cc = max(abs(circ_corr(ths, s*phi)) for s in (1, -1))
        pn = [rs.permutation(phi) for _ in range(200)]
        agree_null = np.percentile([max(abs(np.mean(np.exp(1j*(ths - s*p)))) for s in (1, -1)) for p in pn], 95)
        cc_null = np.percentile([max(abs(circ_corr(ths, s*p)) for s in (1, -1)) for p in pn], 95)
        lad = ' '.join(f'{k}:{mm:+d},{r:.2f}({n:.2f})' for k, mm, r, n in fr['ladder'])
        res[int(cls)] = dict(n=int(len(Xc)), ring=fr['ring'], excess=float(fr['ladder'][0][2] - fr['ladder'][0][3]), ladder=fr['ladder'],
                             robinson_L2=dict(rho=rho, null_5_95=[float(np.percentile(null, 5)), float(np.percentile(null, 95))], curve=mc.tolist()),
                             spectral=dict(agree=float(agree), agree_null95=float(agree_null), circ_corr=cc, circ_corr_null95=float(cc_null), laplacian_eigs=ev.tolist()),
                             robinson_L3=dict(rho=rho2, null_5_95=[float(np.percentile(null2, 5)), float(np.percentile(null2, 95))], curve=mc2.tolist(), ring2=fr['ring2']))
        print(f"{names[cls]:7s} {len(Xc):6d} {str(fr['ring'])[0]} {res[int(cls)]['excess']:.2f} {lad:40s} | {rho:+.2f} ({np.percentile(null,5):+.2f},{np.percentile(null,95):+.2f})  {mc[0]:.3f} / {mc[17]:.3f} | {agree:.2f} ({agree_null:.2f})  {cc:.2f} ({cc_null:.2f}) | {rho2:+.2f} ({np.percentile(null2,5):+.2f},{np.percentile(null2,95):+.2f}) ring2={str(fr['ring2'])[0]}", flush=True)
    json.dump(res, open(out, 'w'), indent=1, default=str)

if __name__ == '__main__':
    run(sys.argv[1] if len(sys.argv) > 1 else 'nodes_dev_labelled.npz', sys.argv[2] if len(sys.argv) > 2 else 'seriation_certificate.json')
