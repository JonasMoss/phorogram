# Hindsight gain on the line and half-line, in units of gamma_n = |f| sqrt(m0 log m0)/n, m0 = 1/h0.
# Grids: 1/h on a mesh of step ST around m0, origin a = b h with b = 0 or b in {0,..,OF-1}/OF.
# Pilot: least squares linear spline on the whole line with knot spacing n^(-1/4).
import numpy as np
from multiprocessing import Pool
from scipy.stats import norm, laplace, expon
from scipy.linalg import solveh_banded
ST=.2; CELLS=2**19  # OF offsets on the line, 1 on the half-line
D={"normal":(norm.cdf,1/(2*np.pi**.5),1/(4*np.pi**.5),6.5),"laplace":(laplace.cdf,.25,.25,17.),
   "expon (half-line)":(expon.cdf,.5,.5,17.)}
def run(t):
    d,m0,seed,reps=t; H='half' in d; OF=1 if H else 8; F,R2,A,Z=D[d]; n=6*m0**3/A; r=np.random.default_rng([seed,m0])
    G=np.linspace(0 if H else -Z,Z,CELLS+1); FG=F(G); lam=n*np.diff(FG); mid=(G[1:]+G[:-1])/2
    th=np.arange(m0-min(.6*m0,3*m0**.75),m0+min(1.*m0,3.5*m0**.75),ST); S=[];hK=n**-.25
    k0=int(np.ceil(Z/hK))+1; kn=np.arange(0 if H else -k0,k0+1)*hK; nk=len(kn)
    for _ in range(reps):
        c=r.poisson(lam); T=c.sum(); q=c/T; C=np.r_[0,np.cumsum(q)]
        u=(mid-kn[0])/hK; j=u.astype(int); v=u-j
        b=np.bincount(j,q*(1-v),nk)+np.bincount(j+1,q*v,nk)
        Bd=np.zeros((2,nk)); Bd[1]=2*hK/3; Bd[1,[0,-1]]=hK/3; Bd[0,1:]=hK/6; co=solveh_banded(Bd,b)
        I=np.r_[0,np.cumsum((co[1:]+co[:-1])*hK/2)]
        def Gg(x):
            w=np.clip((x-kn[0])/hK,0,nk-1.000001); i=w.astype(int); s=(w-i)*hK
            return I[i]+co[i]*s+(co[i+1]-co[i])/hK*s*s/2
        S.append((C,Gg,T))
    M=np.empty((len(th),OF)); L=np.empty((reps,)+M.shape); K=L.copy(); off=np.arange(OF)/OF
    for i,x in enumerate(th):
        J=int(np.ceil(Z*x))+1; e=((np.arange(0 if H else -J,J+1)[None]+off[:,None])/x).ravel()
        sh=lambda v:np.diff(v.reshape(OF,-1),axis=1)
        p=sh(np.interp(e,G,FG)); pp=x*(p*p).sum(1); M[i]=R2-pp+(x-pp)/n
        for a,(C,Gg,T) in enumerate(S):
            q=sh(np.interp(e,G,C)); L[a,i]=R2-pp+x*((q-p)**2).sum(1); K[a,i]=x*(q*q-2*q*sh(Gg(e))).sum(1)
    o=[]; g=np.sqrt(R2*m0*np.log(m0))/n
    for a in range(reps):
        i0=M[:,0].argmin(); w=np.unravel_index(M.argmin(),M.shape); k=np.unravel_index(K[a].argmin(),M.shape); kf=K[a,:,0].argmin()
        # paired differences: E L = M at the fixed grids
        o.append([L[a,i0,0]-L[a,:,0].min(),L[a,i0,0]-L[a,kf,0],L[a][w]-L[a].min(),L[a][w]-L[a][k]])
    return np.array(o)/g
if __name__=="__main__":
    jobs=[(d,m,s,k) for d in D for m,k in((20,25),(60,8),(150,1 if 'half' not in d else 6)) for s in range(8)]
    jobs.sort(key=lambda j:-j[1])
    with Pool(4) as p:z=p.map(run,jobs,1)
    print("fixed origin: hindsight, pilot | free origin: hindsight, pilot")
    for d in D:
        for m in(20,60,150):
            o=np.vstack([x for x,j in zip(z,jobs) if j[:2]==(d,m)]);print(d,m,"n=%.1e"%(6*m**3/D[d][2]),*("%.3f(%.3f)"%w for w in zip(o.mean(0),o.std(0)/len(o)**.5)),flush=True)
