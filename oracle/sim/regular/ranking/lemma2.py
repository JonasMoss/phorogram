"""Maximum of correlated quadratic forms. X_m = -(D_m - window mean)/sd for uniform-ish density f=1+1.6(x-1/2), m = m0+Tk in |k|<=2.5 m0^.75.
Compared with the maximum of as many independent normals. Also the empirical correlations. usage: lemma2.py m0 reps"""
import sys,numpy as np
m0=int(sys.argv[1]);reps=int(sys.argv[2]);rng=np.random.default_rng(5);F=lambda x:x+.8*(x*x-x);f2=1+2.56/12
w=int(2.5*m0**.75);ms=np.arange(m0-w,m0+w+1);E=[np.arange(m+1)/m for m in ms];ax=np.unique(np.concatenate(E))
idx=[np.searchsorted(ax,e) for e in E];sd=np.sqrt(np.diff(F(ax)));X=np.empty((reps,len(ms)))
for r in range(reps):
    W=np.r_[0,np.cumsum(rng.standard_normal(len(sd))*sd)]
    X[r]=[-m*((W[i][1:]-W[i][:-1])**2).sum()+m for m,i in zip(ms,idx)]
X-=X.mean(1,keepdims=True);X/=np.sqrt(2*f2*ms/3)
print("m0",m0,"grids",len(ms),"reps",reps,"variance range %.2f %.2f"%tuple(np.quantile(X.var(0),[.05,.95])))
C=np.corrcoef(X.T)
for T in(1,2,3,5,10,20):
    Y=X[:,::T];N=Y.shape[1];g=np.random.default_rng(1).standard_normal((20000//4,N)).max(1).mean()
    print("T=%2d N=%4d  E max %.3f (%.3f)  independent normals %.3f  sqrt(2 log N) %.3f  mean corr at distance T %.3f"%(T,N,Y.max(1).mean(),Y.max(1).std()/reps**.5,g,np.sqrt(2*np.log(N)),np.mean(np.diag(C,T))))
