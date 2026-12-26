# (a) one-sided bound: quantiles of -sum((N-l)^2-l) at level e^-s against sqrt(2 s sum(3l^2+l))
# (b) aliasing: phase dependence of the bias of one C_c^inf bump on bins of width h/w=r
import numpy as np
r=np.random.default_rng(0)
for lam,J in((.05,2000),(.5,500),(5,100),(200,50)):
    N=r.poisson(lam,(100000,J)) if J<=500 else np.vstack([r.poisson(lam,(20000,J)) for _ in range(5)])
    Z=J*lam-((N-lam)**2).sum(1); V=J*(3*lam**2+lam)
    print("lam",lam,"J",J,[round(float(np.quantile(Z,1-np.exp(-s))/np.sqrt(2*s*V)),3) for s in(1,3,6,9)],"(must be <=1)")
u=(np.arange(2**20)+.5)/2**20; g=np.exp(-1/(u*(1-u))); g/=g.mean(); C=np.r_[0,np.cumsum(g)]/2**20; G=np.linspace(0,1,2**20+1)
for q in(4,8,16,32,64):
    b=[]
    for ph in(0,.25,.5):
        e=(np.arange(-1,q+2)+ph)/q; p=np.diff(np.interp(e,G,C)); b.append((g*g).mean()-q*(p*p).sum())
    print("w/h",q,"bias",b[0],"spread over phases / bias %.1e"%((max(b)-min(b))/b[0]))
