"""Raw tree with one random candidate, exactly. Cut at fraction p if (sqrt(a)+Z)^2 > lambda, a = l^3 pq/4.
Decisions use Brownian bridges only, which are independent of the earlier decisions, so
F(l) = E[(1-pi) l^3/12 + m + pi (F(pl)+F(ql))], pi = P(cut), m = E[Z^2; cut], cost per length (F(l)+1)/l.
Finite for all l exactly if P(Z^2 > lambda) < 1/2, lambda > 0.455.
"""
import numpy as np
from math import erfc
x,w=np.polynomial.legendre.leggauss(200); p=(x+1)/2; p,w=p**2*(3-2*p),w/2*6*p*(1-p)
Q=np.vectorize(lambda z:erfc(z/2**.5)/2); phi=lambda z:np.exp(-z*z/2)/np.sqrt(2*np.pi)
def solve(lam,n=700,hi=2000.):
    X=np.linspace(np.log(.003),np.log(hi),n); g=np.zeros(n)
    for i,l in enumerate(np.exp(X)):
        s=np.sqrt(l**3*p*(1-p)/4); u=lam**.5-s; v=-lam**.5-s        # cut if Z>u or Z<v
        pi=Q(u)+Q(-v); m=pi+u*phi(u)-v*phi(v)
        own=np.sum(w*((1-pi)*l**3/12+m))/l
        # below the grid F is constant: F0 = m0/(1-2 pi0)
        F0=(lambda c:2*c*phi(c)+2*Q(c))(lam**.5)/(1-4*Q(lam**.5))
        if i==0: g[0]=F0/l; continue
        for _ in range(300):
            z=np.log(l*p); fz=np.where(z<X[0],F0,l*p*np.interp(z,X[:i+1],g[:i+1]))
            new=own+2*np.sum(w*pi*fz)/l
            if abs(new-g[i])<1e-10*(1+new): break
            g[i]=new
    return np.interp(np.log([64,500,1900]),X,g)+1/np.array([64,500,1900])
if __name__=="__main__":
    for lam in (.6,1,1.5,2,2.5,3,3.5,4,6): print(lam,*np.round(solve(lam),4))
    # midpoint cuts only: the Haar coefficients are independent, and the cost cycles in log2 of the length
    def mid(l,lam):
        if l<.003: return (2*lam**.5*phi(lam**.5)+2*Q(lam**.5))/(1-4*Q(lam**.5))
        s=(l**3/16)**.5; u=lam**.5-s; v=-lam**.5-s; pi=Q(u)+Q(-v)
        return (1-pi)*l**3/12+pi+u*phi(u)-v*phi(v)+pi*2*mid(l/2,lam)
    print("midpoint: lambda, least, mean, largest over an octave")
    for lam in (1,1.5,2,2.5,3,3.5,4,5):
        c=[(mid(1024*2**(k/32),lam)+1)/(1024*2**(k/32)) for k in range(32)]
        print(lam,*np.round([min(c),np.mean(c),max(c)],4))
