# empirical residual correlation (after removing the mean over grids) between criterion noise and D, at m within 3% of m0=1000 spaced by 3
import sim,numpy as np
from rho import best,rho
d="beta22"
for d in("beta22","tent"):
    m0=1000; F,lo,hi,bd,R,A,r,n=sim.setup(d,m0); n=int(n); ms=np.arange(930,1071,3); e2=[np.arange(2*m+1)/(2*m) for m in ms]
    U=np.unique(np.round(np.concatenate(e2),13)); ix=[np.searchsorted(U,np.round(e,13)) for e in e2]; p=np.diff(F(U)); p/=p.sum(); C0=np.r_[0,np.cumsum(p)]; pj=[np.diff(C0[i[::2]]) for i in ix]
    b2,b4=best(2,1),best(4,3); rng=np.random.default_rng(1); X=[]
    for _ in range(500):
        C=np.r_[0,np.cumsum(rng.multinomial(n,p))]; N2=[np.diff(C[i]).astype(float) for i in ix]; N=[v[::2]+v[1::2] for v in N2]
        T0=np.array([m*(v@v) for m,v in zip(ms,N)])/n**2; T2=np.array([2*m*(v@v) for m,v in zip(ms,N2)])/n**2
        L=T0-2*np.array([m*(v@w) for m,v,w in zip(ms,N,pj)])/n
        S=lambda l:np.array([.5*m*((v[l:]-v[:-l])**2).sum() for m,v in zip(ms,N)])/n**2
        X.append([L,-T0,T0,T2-T0,S(1),2*b2[0]*S(1)+2*b2[1]*S(2),sum(2*b4[l]*S(l+1) for l in range(4))])
    X=np.array(X); X-=X.mean(0); X-=X.mean(2,keepdims=True); c=[(X[:,0]*X[:,i]).mean()/((X[:,0]**2).mean()*(X[:,i]**2).mean())**.5 for i in range(1,7)]
    th=[-(1+3*r)**-.5,(1+3*r)**-.5,-(1/6)/((2/3+.75*r)/3)**.5,rho(np.array([.5])),rho(b2),rho(b4)]
    print(d,"  ".join("%s %.3f / %.3f"%z for z in zip(["LSCV","energy","double bin","BCV","lag2","lag4a3"],c,th)))
