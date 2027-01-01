# sanity: (9) on random step functions; rule of Thm 13 on a few densities, practical lambda,K
import numpy as np
r=np.random.default_rng(1); worst=0
for _ in range(20000):
    k=r.integers(2,30); f=r.exponential(size=k)**r.uniform(.2,6); l=r.dirichlet(np.ones(k)*r.uniform(.1,2))*r.uniform(.01,1)
    Q=l.sum(); P=(f*l).sum(); g=f*f; bf=max((g*l).sum()-P*P/Q,0); bg=np.sqrt(max((g*g*l).sum()-(g*l).sum()**2/Q,0))
    if bg>1e-9*max(1,(g*g*l).sum()**.5): worst=max(worst,bf/(P**(2/3)*bg**(2/3)))
print("max ratio in (9):",worst)
def loss(x,n,F,G2,lam,K,a=0.,b=1.,c=None):
    # returns (best score, loss contribution relative to int f^2)
    N=len(x); h=b-a
    leaf=(0., N*N/(n*n*h)-2*N/(n*h)*(F(b)-F(a)))
    if N<K or h<n**-2.: return leaf
    m=(a+b)/2; i=np.searchsorted(x,m)
    L=loss(x[:i],n,F,G2,lam,K,a,m); R=loss(x[i:],n,F,G2,lam,K,m,b)
    s=(2*i-N)**2/(n*n*h)-lam*N/(n*n*h)+L[0]+R[0]
    return (s,L[1]+R[1]) if s>0 else leaf
for be in (0.,.2,.3,.4):
    for lam,kk in ((4,2),(6,2)):
        o=[]
        for e in (3,4,5,6):
            n=10**e; T=[]
            for _ in range({3:60,4:40,5:16,6:5}[e]):
                u=r.random(n)
                if be==0: x=(-1+np.sqrt(1+8*u))/2; F=lambda y:(y+y*y)/2; I2=13/12; x=np.sort(x);  F=lambda y:.5*y+.5*y*y; I2=.25+.5+1/3
                else: x=np.sort(u**(1/(1-be))); F=lambda y,b=be:y**(1-b); I2=(1-be)**2/(1-2*be)
                T.append(I2+loss(x,n,F,None,lam,kk*np.log(n))[1])
            o.append(np.mean(T))
        o=np.array(o); print(be,lam,kk,o.round(5),"exp",np.round(-np.diff(np.log10(o)),3),"n^.67*L",np.round(o*10.**(2/3*np.arange(3,7)),2))
