"""seriation_control.py -- the synthetic control for T33: a Gaussian cloud with each class's mean and covariance
(renormalised to the sphere), put through the same three certificates as seriation_certificate.py.  What a thread
has and an elongated blob lacks is what the certificate may claim."""
import numpy as np, sys
from seriation_certificate import robinson, circ_corr, spectral_phase
from class_frames import fit_frame, encode, names
d = np.load(sys.argv[1] if len(sys.argv) > 1 else 'nodes_dev_labelled.npz', allow_pickle=True)
X = d['X'] / np.linalg.norm(d['X'], axis=1, keepdims=True); y = d['y'].astype(int); rs = np.random.RandomState(13)
print('class   n     ring exc  ladder k:m,res(null)                    | L2 Robinson rho  cos<10 / cos>170 | spectral agree  circ-corr')
for cls in (10, 20, 30, 40, 50, 60, 80):
    m = np.flatnonzero(y == cls)
    if len(m) > 20000: m = rs.choice(m, 20000, replace=False)
    Xc = X[m]; G = rs.multivariate_normal(Xc.mean(0), np.cov(Xc.T), size=len(Xc)); G /= np.linalg.norm(G, axis=1, keepdims=True)
    fr = fit_frame(G, rs); _, th, _, _ = encode(fr, G)
    i = rs.randint(0, len(G), 300000); j = rs.randint(0, len(G), 300000); ok = i != j; i, j = i[ok], j[ok]
    mc, rho = robinson(th, (G[i] * G[j]).sum(1), i, j)
    sub = rs.choice(len(G), min(6000, len(G)), replace=False); phi, _ = spectral_phase(G[sub]); ths = th[sub]
    agree = max(abs(np.mean(np.exp(1j*(ths - s*phi)))) for s in (1, -1)); cc = max(abs(circ_corr(ths, s*phi)) for s in (1, -1))
    lad = ' '.join(f'{k}:{mm:+d},{r:.2f}({n:.2f})' for k, mm, r, n in fr['ladder'])
    print(f"{names[cls]:7s} {len(G):6d} {str(fr['ring'])[0]} {fr['ladder'][0][2]-fr['ladder'][0][3]:.2f} {lad:40s} | {rho:+.2f}  {mc[0]:.3f} / {mc[17]:.3f} | {agree:.2f}  {cc:.2f}", flush=True)
