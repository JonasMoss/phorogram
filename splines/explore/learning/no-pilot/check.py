"""Numerical check of the exact identities in ../no-pilot.md (Lemmas 2 and 4), for s = 1, 2, 3, 4 and random cuts and samples. Prints the largest error."""
import numpy as np
from numpy.polynomial import legendre as Le
rng=np.random.default_rng(1); gx,gw=np.polynomial.legendre.leggauss(12)
def phi(k,a,b,x):
    c=np.zeros(k+1); c[k]=1
    return np.where((x>=a)&(x<=b),Le.legval(2*(x-a)/(b-a)-1,c),0)*np.sqrt((2*k+1)/(b-a))
err=dict(theta=0,rho=0,norm=0); gap=np.inf
for s in (1,2,3,4):
    for _ in range(200):
        W=rng.uniform(.2,2); z=np.sort(np.r_[0,rng.uniform(0,W,rng.integers(1,7)),W]); cells=list(zip(z[:-1],z[1:]))
        X=rng.uniform(0,W,rng.integers(1,40)); n=len(X)*3
        ph=lambda x:phi(s,0,W,x)
        I=lambda fn:sum((b-a)/2*np.dot(gw,fn((a+b)/2+(b-a)/2*gx)) for a,b in cells)
        proj=lambda co:(lambda x:sum(co[i][k]*phi(k,a,b,x) for i,(a,b) in enumerate(cells) for k in range(s)))
        co=[[np.dot(gw,ph((a+b)/2+(b-a)/2*gx)*phi(k,a,b,(a+b)/2+(b-a)/2*gx))*(b-a)/2 for k in range(s)] for a,b in cells]
        P=proj(co); g=proj([[phi(k,a,b,X).sum()/n for k in range(s)] for a,b in cells])
        th=I(lambda x:(ph(x)-P(x))**2); err['theta']=max(err['theta'],abs(th-sum(((b-a)/W)**(2*s+1) for a,b in cells)))
        x=I(lambda t:g(t)*ph(t)); rho=ph(X).sum()/n-x
        err['rho']=max(err['rho'],abs(rho-(ph(X)-P(X)).sum()/n)/(1+abs(rho)))
        q=[I(lambda t:g(t)*phi(k,0,W,t)) for k in range(s+1)]
        left=I(lambda t:(g(t)-sum(q[k]*phi(k,0,W,t) for k in range(s+1)))**2)
        gap=min(gap,(left-x*x*th/(1-th))/(1+left))
    for t in (2,3,5):   # |Q(1-E)| = t^{-s}
        cells=[(i/t,(i+1)/t) for i in range(t)]
        y=np.concatenate([(a+b)/2+(b-a)/2*gx for a,b in cells]); w=np.tile(gw/2/t,t)
        B=np.array([phi(k,0,1,y)*np.sqrt(w) for k in range(s+1)])
        E=np.array([np.where((y>a)&(y<b),phi(k,a,b,y),0)*np.sqrt(w) for a,b in cells for k in range(s)])
        err['norm']=max(err['norm'],abs(np.linalg.norm(B-(B@E.T)@E,2)-t**-s))
print('errors',{k:float('%.1e'%v) for k,v in err.items()},' least value of |(1-Q)g|^2 - x^2 th/(1-th): %.1e'%gap)
