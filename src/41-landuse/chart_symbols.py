"""chart_symbols.py -- what a shared one-dimensional symbol means in 64-D: within-symbol cosine for
LDA-1, Fiedler-1 (diffusion) and codebook readings at 355 symbols, against 64-D nearest neighbours."""
import numpy as np, math
from sklearn.model_selection import train_test_split
from sklearn.discriminant_analysis import LinearDiscriminantAnalysis
from sklearn.cluster import KMeans
from sklearn.neighbors import NearestNeighbors
from scipy.sparse.linalg import eigsh
SEED=13
from design import merge_labels, load_census_02, NAMES   # D37-a (11 December 2026): ten classes, the census from its banked halves
d=np.load('sample_tiles.npz'); X=d['X']; y=merge_labels(d['y']); X/=np.linalg.norm(X,axis=1,keepdims=True); n=len(X)
itr,ite=train_test_split(np.arange(n),test_size=0.3,random_state=SEED,stratify=y)
rs=np.random.RandomState(SEED); idx=rs.choice(n,4000,replace=False)
S=X[idx]@X[idx].T; iu=np.triu_indices(len(idx),1); cosv=S[iu]; labsame=(y[idx][:,None]==y[idx][None,:])[iu]
nn=NearestNeighbors(n_neighbors=11,metric='cosine').fit(X); dd,_=nn.kneighbors(X[idx]); print(f'64-D 10-NN cosine: median {np.median(1-dd[:,1:]):.3f}; all-pairs median {np.median(cosv):.3f}; same-label fraction of 10-NN: ',end='')
_,N=nn.kneighbors(X[idx]); print(f'{np.mean(y[N[:,1:]]==y[idx][:,None]):.3f}')
def stat(name,sym):
    same=(sym[idx][:,None]==sym[idx][None,:])[iu]
    print(f'{name:28s} symbols {len(np.unique(sym)):4d}: merged-pair fraction {same.mean():.4f}, within-symbol cosine median {np.median(cosv[same]):.3f} (90% {np.quantile(cosv[same],0.9):.3f}), same-label {labsame[same].mean():.3f}')
M=355
lda=LinearDiscriminantAnalysis(n_components=1).fit(X[itr],y[itr]); s=lda.transform(X)[:,0]
stat('LDA-1 quantised', np.searchsorted(np.quantile(s,np.linspace(0,1,M+1)[1:-1]),s))
sub=np.random.RandomState(SEED).choice(n,6000,replace=False); Xs=X[sub]; Dd=1-Xs@Xs.T; eps=np.median(np.sort(Dd,axis=1)[:,20]); W=np.exp(-Dd/eps); np.fill_diagonal(W,0); dg=W.sum(1); Ls=W/np.sqrt(np.outer(dg,dg))
vals,vecs=eigsh(Ls,k=3,which='LA',tol=1e-6); o=np.argsort(-vals); psi=vecs[:,o][:,1]/np.sqrt(dg)
ext=np.zeros(n)
for a0 in range(0,n,2000):
    Wx=np.exp(-(1-X[a0:a0+2000]@Xs.T)/eps); ext[a0:a0+2000]=(Wx@psi)/Wx.sum(1)
stat('Fiedler-1 quantised', np.searchsorted(np.quantile(ext,np.linspace(0,1,M+1)[1:-1]),ext))
km=KMeans(n_clusters=M,n_init=2,random_state=SEED).fit(X[itr]); stat('codebook K=355', km.predict(X))
km=KMeans(n_clusters=70,n_init=2,random_state=SEED).fit(X[itr]); stat('codebook K=70', km.predict(X))
