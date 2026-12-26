"""How often does a rule pick exactly the hindsight-best number of equal bins? Brownian-bridge counts.
Pilot g: least squares continuous linear spline with K cells; rule: min |f_m|^2 - 2<f_m,g>."""
import numpy as np, sys
from scipy.linalg import solve_banded
name,m0,reps,seed=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
rng=np.random.default_rng(seed)
if name=='beta':   # 6x(1-x)
    F=lambda x:3*x**2-2*x**3; A=12.; f2=1.2
else:              # tent, kink at 0.37 (not a knot in general), peak 2
    c=.37; F=lambda x:np.where(x<c,x**2/c,1-(1-x)**2/(1-c)); A=4/c+4/(1-c); f2=4/3
n=6*m0**3/A
w=int(2.5*m0**.75); ms=np.arange(max(2,m0-w),m0+w+1)
Ks=[max(3,round(a*n**.25)) for a in (.5,1)]
Mm=ms/n
pts=np.concatenate([np.arange(m+1)/m for m in ms]+[np.arange(K+1)/K for K in Ks])
u,inv=np.unique(pts,return_inverse=True)
off=np.cumsum([0]+[m+1 for m in ms]+[K+1 for K in Ks])
Fu=F(u); dF=np.diff(Fu); du=np.diff(u); sd=np.sqrt(np.maximum(dF,0)/n)
def anti(g,K,x):   # antiderivative of the spline with knot values g
    d=1/K; C=np.concatenate([[0],np.cumsum((g[1:]+g[:-1])/2*d)]); i=np.minimum((x*K).astype(int),K-1); t=x-i*d
    return C[i]+g[i]*t+(g[i+1]-g[i])*K*t*t/2
same=np.zeros((len(Ks)+1,)); reg=np.zeros(len(Ks)+1); gap=0; gain=0
gam=np.sqrt(f2*m0*np.log(m0))/n
Mrisk=np.array([m/n-m*np.sum(np.diff(F(np.arange(m+1)/m))**2)*(1+1/n) for m in ms]) # risk minus |f|^2
for r in range(reps):
    W=np.concatenate([[0],np.cumsum(sd*rng.standard_normal(len(sd)))]); Fn=Fu+W-Fu*W[-1]
    cum=np.concatenate([[0],np.cumsum((Fn[1:]+Fn[:-1])/2*du)])
    gs=[]
    for q,K in enumerate(Ks):
        ix=inv[off[len(ms)+q]:off[len(ms)+q+1]]; I=np.diff(cum[ix])*K   # K*int F_n over cells
        b=np.zeros(K+1); b[1:]-=I; b[:-1]+=I; b[-1]+=1                 # int phi_i dF_n
        ab=np.zeros((3,K+1)); ab[1]=2/(3*K); ab[1,[0,-1]]=1/(3*K); ab[0,1:]=ab[2,:-1]=1/(6*K)
        gs.append((solve_banded((1,1),ab,b),K))
    L=np.empty(len(ms)); C=np.empty((len(Ks)+1,len(ms)))
    Gu=[anti(g,K,u) for g,K in gs]
    for i,m in enumerate(ms):
        ix=inv[off[i]:off[i+1]]; p=np.diff(Fn[ix]); e=m*p@p
        L[i]=e-2*m*p@np.diff(Fu[ix])
        for q in range(len(Ks)): C[q,i]=e-2*m*p@np.diff(Gu[q][ix])
        C[-1,i]=m*np.sum(np.diff(p)**2)+10*m/n   # biased cross-validation
    j=L.argmin(); s=np.sort(L); gap+=(s[1]-s[0])/gam; gain+=(Mrisk.min()-s[0])/gam
    for q in range(len(C)):
        k=C[q].argmin(); same[q]+=k==j; reg[q]+=(L[k]-L[j])/gam
print(f"{name} m0={m0} n={n:.1e} K={Ks} grids={len(ms)} reps={reps} | same bins: spline {np.round(same[:-1]/reps,3)} bcv {same[-1]/reps:.3f} | regret/gamma: {np.round(reg/reps,4)} | gap/gamma {gap/reps:.3f} gain/gamma {gain/reps:.3f}")
