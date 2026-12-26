# own-grid spline: RSS of the histogram on a linear spline with round(m/k) cells, leverage-corrected; plus double-bin rule. bounded densities
import sim,sys,numpy as np
from rho import best
d,m0,reps,seed=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
F,lo,hi,bd,R,A,r,n=sim.setup(d,m0); g=np.sqrt(R*m0*np.log(m0))/n; n=int(round(n)); L3=n**(1/3)
ms=np.arange(max(2,int(np.ceil(L3/np.log(n)))),int(min(4*m0,L3*np.log(n)))+1) if m0<100 else np.arange(int(m0-3*m0**.75),int(m0+3.5*m0**.75))
e2=[np.arange(2*m+1)/(2*m) for m in ms]; U=np.unique(np.round(np.concatenate(e2),13)); ix=[np.searchsorted(U,np.round(e,13)) for e in e2]
p=np.diff(F(U)); p/=p.sum(); C0=np.r_[0,np.cumsum(p)]; pj=[np.diff(C0[i[::2]]) for i in ix]; pp=np.array([m*(q@q) for m,q in zip(ms,pj)]); M=R-pp+(ms-pp)/n; im=M.argmin()
KK=(3,4,6,8) if m0<100 else(4,8); PR={}
for k in KK:
    PR[k]=[]
    for m in ms:
        K=max(1,int(round(m/k))); kn=np.arange(K+1)/K; I=np.zeros((m+1,K+1)); e=np.arange(m+1)/m  # antiderivative of hats at edges
        for l in range(K+1):
            t=(e-kn[l])*K; a=np.where(t<-1,0,np.where(t<0,(t+1)**2/2,np.where(t<1,1-(1-t)**2/2,1)))/K; I[:,l]=a
        H=np.diff(I,axis=0)*m**.5; B=(np.diag(np.full(K+1,2/3))+np.diag(np.full(K,1/6),1)+np.diag(np.full(K,1/6),-1))/K; B[0,0]=B[-1,-1]=1/(3*K)
        X=np.linalg.solve(np.linalg.cholesky(B),H.T); PR[k].append((X,(X*X).sum(0)))
names=["hindsight","LSCV","BCV","double bin"]+["own spline k=%d"%k for k in KK]; out=np.zeros((reps,len(names))); rng=np.random.default_rng([seed,m0,7])
for a in range(reps):
    C=np.r_[0,np.cumsum(rng.multinomial(n,p))]; N2=[np.diff(C[i]).astype(float) for i in ix]; N=[v[::2]+v[1::2] for v in N2]
    T0=np.array([m*(v@v) for m,v in zip(ms,N)])/n**2; T2=np.array([2*m*(v@v) for m,v in zip(ms,N2)])/n**2
    L=T0-2*np.array([m*(v@w) for m,v,w in zip(ms,N,pj)])/n+R; ls=2*ms/n-T0*(n+1)/(n-1); ml=ms[ls.argmin()]; Gd=np.where((ms*3>=ml)&(ms<=3*ml),0,1e9)
    cr=[L,ls,Gd+np.array([m*(((v[1:]-v[:-1])**2).sum()+10*n) for m,v in zip(ms,N)]),(4/3)*(T2-T0-ms/n)+ms/n]
    for k in KK: cr.append(Gd+T0-np.array([m*(((X@v)**2).sum()-lev@v) for m,v,(X,lev) in zip(ms,N,PR[k])])/n**2)
    out[a]=[(L[im]-L[int(np.argmin(z))])/g for z in cr]; 
print(d,m0,"P(gain<-10): ",(out<-10).mean(0)); print("   ".join("%s %.3f(%.3f)"%(k,x,s) for k,x,s in zip(names,out.mean(0),out.std(0)/reps**.5)),flush=True)
