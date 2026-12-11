"""seriation_check.py -- is the class ring a circular seriation of the class?  Per class (pooled dev frame):
(a) the Robinson property: mean cosine between node pairs as a function of their circular phase distance on the
ring (18 bins of 10 degrees); Spearman of mean cosine against distance (a thread gives a monotone decrease);
(b) the harmonic ladder up to plane 3 (Diaconis-Goel-Holmes signature: plane k locks to m*theta_0);
(c) the same Robinson curve for a random phase (null) and for a k-means-12 index ordered arbitrarily."""
import numpy as np, sys
from scipy.stats import spearmanr
from class_frames import fit_frame, encode, names
d = np.load(sys.argv[1] if len(sys.argv) > 1 else 'nodes_dev_labelled.npz', allow_pickle=True)
X = d['X'] / np.linalg.norm(d['X'], axis=1, keepdims=True); y = d['y'].astype(int)
rs = np.random.RandomState(13)
print('class   n      ring excess ladder(k:m,res,null)                 | Robinson: Spearman(meancos, dphase)  cos at 0-10 / 80-90 / 170-180 deg | null')
for cls in (10, 30, 40, 60, 80, 50, 20):
    m = y == cls; Xc = X[m]
    if m.sum() > 40000: Xc = Xc[rs.choice(len(Xc), 40000, replace=False)]
    fr = fit_frame(Xc, rs); _, th, _, _ = encode(fr, Xc)
    i = rs.randint(0, len(Xc), 400000); j = rs.randint(0, len(Xc), 400000); ok = i != j; i, j = i[ok], j[ok]
    cos = (Xc[i] * Xc[j]).sum(1)
    def curve(phase):
        dp = np.abs((phase[i] - phase[j] + np.pi) % (2*np.pi) - np.pi); b = np.minimum((dp / np.pi * 18).astype(int), 17)
        mc = np.array([cos[b == k].mean() if (b == k).sum() > 50 else np.nan for k in range(18)])
        ok2 = ~np.isnan(mc); return mc, spearmanr(np.arange(18)[ok2], mc[ok2])[0]
    mc, rho = curve(th); mcn, rhon = curve(rs.permutation(th))
    lad = ' '.join(f'{k}:{mm:+d},{r:.2f},{n:.2f}' for k, mm, r, n in fr['ladder'])
    print(f"{names[cls]:7s} {len(Xc):6d} {str(fr['ring'])[0]} {fr['ladder'][0][2]-fr['ladder'][0][3]:.2f}  {lad:38s} | {rho:+.2f}  {mc[0]:.3f} / {np.nanmean(mc[8:9]):.3f} / {mc[17]:.3f} | {rhon:+.2f}")
