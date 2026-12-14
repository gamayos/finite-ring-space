"""seriation_spectrum.py -- T33 (second certificate, decision D3-a of 1 December 2026): the mode spectrum of the sector Gram.
Per WorldCover class, on the pooled frame of the frozen rule R1-R5 (class_frames.fit_frame; the rule is not changed): the ring
phase is cut into the B2 sectors of design.py (ten under D-9; twelve under D4), the unit sector centroids give the B2 x B2 Gram G of
cosines, and G is read on the cycle C_B2 as 9-system's states-and-modes duality (rows F3, F4: the modes of a cycle are the finite Fourier transform of its
states). Reported, per class and per ring level (L2, and L3 on the residual):
  (i)   the DFT shares s_k of the cyclic-distance profile g(d) of G, harmonics k = 0..6 -- the discriminating quantity is the
        harmonic share h = (s_2 + s_3)/(1 - s_0), the part of the non-constant spectrum beyond the fundamental: a seriated content
        has power there, a Gaussian cloud sectored by the angle of its top eigenplane has none (its sector centroids lie on a
        circle: the horseshoe); the normalisation by 1 - s_0 makes shallow rings (water, built) comparable with deep ones;
  (ii)  the circulant share R^2 of G (the fraction of its off-diagonal variance explained by g(d)) and the mode purity of G's top
        eigenvector pair against the DFT basis -- diagnostics of the ring's homogeneity, not evidence (the control is more circulant);
  (iii) the same for a Gaussian control of the class's mean and covariance, the same n and the same rule;
  (iv)  the occupancy per sector, with sectors below 20 nodes excluded from g(d) (arcs leave empty sectors).
Usage: python3 seriation_spectrum.py <nodes.npz> [outfile.json].  Chart-grade [approx]; seed 13; deterministic."""
import numpy as np, sys, json
from class_frames import fit_frame, encode, names, B2

L = B2
F = np.array([[np.exp(2j*np.pi*k*s/L) for s in range(L)] for k in range(L)]) / np.sqrt(L)

def gram_spectrum(Xu, sec, min_occ=20):
    occ = np.array([(sec == s).sum() for s in range(L)])
    cen = np.array([Xu[sec == s].mean(0) if occ[s] else np.zeros(Xu.shape[1]) for s in range(L)])
    cn = cen / np.maximum(np.linalg.norm(cen, axis=1, keepdims=True), 1e-12); G = cn @ cn.T
    idx = np.flatnonzero(occ >= min_occ)
    pairs = [(s, t) for s in idx for t in idx if s != t]
    if len(idx) < 4: return dict(occ=occ.tolist(), sectors=int(len(idx)), note='fewer than four populated sectors')
    dist = np.array([min((s - t) % L, (t - s) % L) for s, t in pairs]); val = np.array([G[s, t] for s, t in pairs])
    g = np.array([val[dist == k].mean() if (dist == k).any() else np.nan for k in range(1, L // 2 + 1)])
    pred = np.array([g[k - 1] for k in dist]); r2 = float(1 - np.nansum((val - pred) ** 2) / np.sum((val - val.mean()) ** 2))
    prof = np.array([1.0] + [np.nan_to_num(g[min(k, L - k) - 1], nan=0.0) for k in range(1, L)])
    lam = np.maximum(np.real(np.fft.fft(prof)), 0); share = (lam / lam.sum())[:L // 2 + 1]
    w, V = np.linalg.eigh(G); o = np.argsort(-w); V = V[:, o]
    pur = []
    for i in range(2):
        p = np.abs(F.conj() @ V[:, i]) ** 2; p /= p.sum()
        hs = np.array([p[0]] + [p[k] + (p[L - k] if k != L - k else 0) for k in range(1, L // 2 + 1)])
        pur.append([int(np.argmax(hs)), float(hs.max())])
    return dict(occ=occ.tolist(), sectors=int(len(idx)), profile=[float(x) for x in g], r2=r2,
                shares=[float(x) for x in share], s23=float(share[2] + share[3]),
                h=float((share[2] + share[3]) / (1 - share[0])) if 1 - share[0] > 1e-9 else float('nan'), purity=pur,
                monotone=bool(np.all(np.diff(g[~np.isnan(g)]) <= 1e-9)))

def sectors_of(theta, origin):
    return ((theta - origin) % (2 * np.pi) / (2 * np.pi) * L).astype(int) % L

def run(path, out):
    d = np.load(path, allow_pickle=True); X = d['X'] / np.linalg.norm(d['X'], axis=1, keepdims=True); y = d['y'].astype(int)
    rs = np.random.RandomState(13); res = {}
    print('class    n     | L2 field: s1 s2 s3  h    R2  purity | control: s1 s2 s3  h    R2 | L3 field h  control h')
    for cls in (10, 20, 30, 40, 50, 60, 80):
        m = np.flatnonzero(y == cls)
        if len(m) < 400: continue
        if len(m) > 40000: m = rs.choice(m, 40000, replace=False)
        Xc = X[m]; fr = fit_frame(Xc, rs)
        R = Xc - fr['mu']; Z = R @ fr['comp'].T; th = np.arctan2(Z[:, 1], Z[:, 0])
        R2 = R - Z @ fr['comp']; Z2 = R2 @ fr['comp2'].T; th2 = np.arctan2(Z2[:, 1], Z2[:, 0])
        R2n = R2 / np.maximum(np.linalg.norm(R2, axis=1, keepdims=True), 1e-9)
        f2 = gram_spectrum(Xc, sectors_of(th, fr['origin'])); f3 = gram_spectrum(R2n, sectors_of(th2, fr['origin2']))
        # Gaussian control: matched mean and covariance, the same n and the same rule
        Gc = rs.multivariate_normal(Xc.mean(0), np.cov(Xc.T), size=len(Xc)); Gc /= np.linalg.norm(Gc, axis=1, keepdims=True)
        frc = fit_frame(Gc, rs); Rc = Gc - frc['mu']; Zc = Rc @ frc['comp'].T; thc = np.arctan2(Zc[:, 1], Zc[:, 0])
        R2c = Rc - Zc @ frc['comp']; Z2c = R2c @ frc['comp2'].T; th2c = np.arctan2(Z2c[:, 1], Z2c[:, 0])
        R2cn = R2c / np.maximum(np.linalg.norm(R2c, axis=1, keepdims=True), 1e-9)
        c2 = gram_spectrum(Gc, sectors_of(thc, frc['origin'])); c3 = gram_spectrum(R2cn, sectors_of(th2c, frc['origin2']))
        res[int(cls)] = dict(n=int(len(Xc)), ring=fr['ring'], arc=fr['arc'], L2=f2, L3=f3, control_L2=c2, control_L3=c3)
        s = lambda r: f"{r['shares'][1]:.2f} {r['shares'][2]:.2f} {r['shares'][3]:.2f}  {r['h']:.2f}" if 'shares' in r else 'n/a'
        print(f"{names[cls]:7s} {len(Xc):6d} | {s(f2)}  {f2.get('r2', float('nan')):.2f}  {f2.get('purity', [[0, 0]])[0][1]:.2f} | {s(c2)}  {c2.get('r2', float('nan')):.2f} | {f3.get('h', float('nan')):.2f}  {c3.get('h', float('nan')):.2f}", flush=True)
    json.dump(res, open(out, 'w'), indent=1, default=str)

if __name__ == '__main__':
    run(sys.argv[1] if len(sys.argv) > 1 else 'nodes_dev_labelled.npz', sys.argv[2] if len(sys.argv) > 2 else 'seriation_spectrum.json')
