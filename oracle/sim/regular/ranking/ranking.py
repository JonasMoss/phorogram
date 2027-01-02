"""Checks for regular-ranking.md: formula (1) against direct integrals, the best share, the mean condition."""
import numpy as np
rng=np.random.default_rng(1)
L=lambda t:np.maximum(1-abs(t),0)
t=np.linspace(-8,8,1600001);dt=t[1]-t[0]
def direct(a,r):                      # a[0..K]
    K=len(a)-1;A={l:a[abs(l)] for l in range(-K,K+1)}
    bar=sum(A[l]*L(t-l) for l in A);s=sum(A.values())
    vz=sum(v*v for v in A.values())-np.sum(bar**2)*dt+r*s*s
    cv=A[0]-np.sum(bar*L(t))*dt
    return cv/np.sqrt(vz/3)
def formula(a,r):
    e=np.append(a,0);s=e[0]+2*e[1:].sum()
    return (e[0]-e[1])/np.sqrt((np.diff(e)**2).sum()+3*r*s*s)
print("max |direct-formula| over random rules:",max(abs(direct(a,r)-formula(a,r)) for a,r in [(rng.normal(size=rng.integers(2,6)),rng.uniform(.2,1)) for _ in range(40)]))
for K in range(1,7):
    S=sum((2*l+1)**2 for l in range(1,K+1));d=np.r_[1,[-(2*l+1)/S for l in range(1,K+1)]]
    a=np.cumsum(d[::-1])[::-1]
    best=max(formula(np.r_[-2*x.sum(),x],1.) for x in rng.normal(size=(200000//K,K)))
    print(K,"rho_K %.5f"%np.sqrt(1-3/((K+1)*(2*K+1)*(2*K+3))),"optimal a %.5f"%formula(a,.7),"random search %.5f"%best,"alpha %.2f"%(-12*sum(l*l*a[l] for l in range(1,K+1))),"s %.1e"%(a[0]+2*a[1:].sum()))
print("double bin integrals",np.sum(2*L(2*t)*L(t))*dt,5/6,np.sum(4*L(2*t)**2)*dt,4/3)
print("BCV, LSCV, energy r=.5:",formula(np.array([2.,-1]),.5),formula(np.array([-1.,0]),.5),formula(np.array([1.,0]),.5))
# exact mean of the BCV criterion for Beta(2,2): 12*n^2*(alpha M + const), slope in m
F=lambda x:3*x**2-2*x**3
for n in (10**6,10**9):
    m0=(12*n/6)**(1/3)
    def C(m):
        p=np.diff(F(np.arange(m+1)/m));h=1/m
        ET=lambda l:((n*(n-1)*(p[:m-l]*p[l:]).sum())+(n if l==0 else 0))/(n*n*h)
        return 2*ET(0)-2*ET(1)+10/(n*h)
    def M(m):
        p=np.diff(F(np.arange(m+1)/m));return m/n*(1-(p**2).sum())+1.2-m*(p**2).sum()
    a,b=int(m0),int(m0+m0**.75)
    print("n=%g: (C-12M) change across window / gamma_n = %.3f"%(n,((C(b)-12*M(b))-(C(a)-12*M(a)))/12/(np.sqrt(1.2*m0*np.log(m0))/n)))
