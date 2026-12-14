"""tail_structure.py -- the fine-scale structure of the deployed field: PCA spectrum tail, per-axis
content in the tail against the floor, the correlation-integral count dimension d(theta) on the
sample, and the effective dimension of the residual left by the tower encoding."""
import numpy as np, math
from sklearn.decomposition import PCA
from design import merge_labels, load_census_02, NAMES   # D37-a (11 December 2026): ten classes, the census from its banked halves
d=np.load('sample_tiles.npz'); X=d['X']; y=merge_labels(d['y']); X/=np.linalg.norm(X,axis=1,keepdims=True); n=len(X)
pca=PCA(64).fit(X); ev=pca.explained_variance_ratio_; lam=pca.explained_variance_
print('PCA variance shares: top-4 %.3f, top-8 %.3f, top-16 %.3f, top-32 %.3f, 33-64 %.3f' % (ev[:4].sum(), ev[:8].sum(), ev[:16].sum(), ev[:32].sum(), ev[32:].sum()))
print('eigenvalue ratio lam_33/lam_64 = %.2f (flat tail if near 1); per-component std in the tail: %.4f to %.4f rad' % (lam[32]/lam[63], math.sqrt(lam[32]), math.sqrt(lam[63])))
print('total angular radius of the tail (components 33-64): %.4f rad = %.2f deg = %.1f collision radii (theta_eff = 0.021)' % (math.sqrt(lam[32:].sum()), math.degrees(math.sqrt(lam[32:].sum())), math.sqrt(lam[32:].sum())/0.021))
print('per-axis floor (paper E7/E14): 0.0019-0.0033; per-component tail std / floor: %.0f-%.0f' % (math.sqrt(lam[63])/0.0033, math.sqrt(lam[32])/0.0019))
# correlation integral on the sample (all pairs), count dimension d(theta) = dlnC/dln(theta)
rs=np.random.RandomState(13); idx=rs.choice(n, 12000, replace=False)
S=X[idx]@X[idx].T; iu=np.triu_indices(len(idx),1); ang=np.degrees(np.arccos(np.clip(S[iu],-1,1)))
ths=[2.29,2.86,3.44,4.58,5.73,6.88,10.31,15.47,20,30,45]
C=[np.mean(ang<=t) for t in ths]
print('correlation integral C(theta) and local count dimension on the tile sample (12,000 pixels, %.1e pairs):' % len(ang))
for (t1,c1),(t2,c2) in zip(zip(ths,C),zip(ths[1:],C[1:])):
    dd = math.log(c2/c1)/math.log(t2/t1) if c1>0 else float('nan')
    print('  %5.2f-%5.2f deg: pairs within %.2e -> %.2e, d = %s' % (t1,t2,c1,c2, f'{dd:4.1f}' if c1>0 else 'n/a (no pairs)'))
# the tower residual: effective isotropic dimension from the level-to-level decay of the median error (K=300)
med=[14.68,12.26,10.94,10.04,9.30,8.67,7.55]; L=[1,2,3,4,5,6,8]
for (l1,m1),(l2,m2) in zip(zip(L,med),zip(L[1:],med[1:])):
    f=(m2/m1)**(1/(l2-l1)); dim=-math.log(300)/math.log(f)
    print('  tower K=300 levels %d->%d: per-level shrink %.3f -> residual behaves as isotropic in d_eff = %.0f dimensions' % (l1,l2,f,dim))
