"""Checks for the referee report on Theorem 2 of oracle/explore/few-cuts.md.
A: survival exponent of a Bessel process above sqrt(Mu).  B: excursions of a bridge.
C: inequality (2) on constructed paths, by exact optimisation over all partitions of a point set."""
import numpy as np, mpmath as mp
rng=np.random.default_rng(1)
print("A. decay rate per unit of log u, simulated against (nu-1)/2")
for M in (1.0,.1,.03,.01):
    nu=mp.findroot(lambda a: mp.pcfd(a,mp.sqrt(M)),(1.00123,2.3457 if M==1 else 1.98765),solver='anderson')
    h=.002; X=rng.normal(size=(40000,3)); logs=0.; lt=[]
    for k in range(3000):
        r0=np.linalg.norm(X,axis=1)
        X=(X+np.sqrt(np.expm1(h))*rng.normal(size=X.shape))*np.exp(-h/2)
        r1=np.linalg.norm(X,axis=1); m=M**.5
        # crossing between the steps: one-dimensional bridge correction, reflected kernel for Bessel(3)
        a,b=np.maximum(r0-m,0),np.maximum(r1-m,0)
        p=np.where((a>0)&(b>0),(1-np.exp(-2*a*b/h))/(1-np.exp(-2*r0*r1/h)),0)
        ok=rng.random(len(r1))<p; logs+=np.log(ok.mean()); X=X[ok][rng.integers(ok.sum(),size=40000)]
        if k==999: l0=logs
    print(f"  M={M}: nu={float(nu):.4f}  (nu-1)/2={float(nu-1)/2:.4f}  simulated {-(logs-l0)/(2000*h):.4f}")
def bridge(m):
    s=np.ones(m);s[m//2:]=-1;rng.shuffle(s);return np.concatenate([[0],np.cumsum(s)])
print("B. bridge of 2^16 steps, 1000 samples, length scaled to 1")
m=2**16;cn={};S=[];rat=[]
fail=[]
for _ in range(1000):
    b=bridge(m);z=np.flatnonzero(b==0);e=np.diff(z)/m
    for j in (2,4,6,8,10): cn.setdefault(j,[]).append(((e>=2.**-j)&(e<2.**(1-j))).sum()*2**(-j/2))
    S.append((e**.6).sum()); rat.append((e>2.**-10).sum()/2**5)
print("  mean number in [e,2e] times sqrt(e):",[round(float(np.mean(cn[j])),3) for j in cn])
print("  mean of sum e^0.6:",round(np.mean(S),2)," 10% quantile of (number longer than v)*sqrt(v), v=2^-10:",round(float(np.quantile(rat,.1)),3))
for w in (.1,.03,.01):
    f=0
    for _ in range(400):
        b=bridge(2**14)*np.sqrt(w/2**14);z=np.flatnonzero(b==0);i=np.arange(2**14+1)
        k=np.clip(np.searchsorted(z,i,side='right'),1,len(z)-1);L=z[k-1];R=z[k]
        e=(R-L)*w/2**14;d=np.minimum(i-L,R-i)*w/2**14
        f+=bool((b**2<4*.1*e**1.4*d*(1-1e-9)).any())
    print(f"  inner condition, w={w}: fails in {f/400:.3f} of the bridges")
print("C. constructed paths, lambda=0.1")
lam=.1
def path(w,om,dt,dl,H):
    while 1:
        m=int(w/dt/2)*2; b=bridge(m)*dt**.5; z=np.flatnonzero(b==0);i=np.arange(m+1)
        k=np.clip(np.searchsorted(z,i,side='right'),1,len(z)-1);L=z[k-1];R=z[k];e=(R-L)*dt;d=np.minimum(i-L,R-i)*dt
        if (b**2>=4*lam*e**1.4*d*(1-1e-9)).all() and (np.diff(z)*dt)[...].__pow__(.6).sum()<=1: break
    out=[]
    for _ in range(2):
        while 1:
            M=int((om-w/2)/dt);u=np.arange(M+1)*dt;T=M*dt
            B=np.concatenate([np.zeros((1,3)),np.cumsum(rng.normal(size=(M,3)),0)*dt**.5])
            B+=-np.outer(u/T,B[-1])+np.outer(u/T,[1,0,0]); r=np.linalg.norm(B,axis=1)
            if (r[1:]**2>=10*lam**3*u[1:]).all(): break
        out.append((u[1:],-r[1:]))
    gx=(i*dt-w/2); pts=[(gx,b),(-w/2-out[0][0],out[0][1]),(w/2+out[1][0],out[1][1])]
    u=np.geomspace(1e-9,1/H,60)
    for c in (-lam,lam): pts+=[(np.array([c]),np.zeros(1)),(c+u,-H*u),(c-u,-H*u)]
    o=np.linspace(2*lam,1,161); y=np.maximum(dl/2,dl*(.75+.3*np.sin(9*o)))
    wd=np.linspace(0,1e-4,60)[1:]
    for s in (-1,1): pts+=[(s*o,y),(s*(2*lam-wd),y[0]-(1+y[0])*wd/1e-4)]
    x=np.concatenate([p[0] for p in pts]);y=np.concatenate([p[1] for p in pts]);q=np.argsort(x)
    return x[q],y[q],np.diff(z)*dt,gx[z]
def opt(x,y,pr):
    n=len(x);V=np.zeros(n);B=np.zeros(n,int)
    for k in range(1,n):
        h=x[k]-x[:k];c=V[:k]+h**3/12+(y[k]-y[:k])**2/h;B[k]=c.argmin();V[k]=c[B[k]]+pr[k]
    k=n-1;K=[k]
    while k: k=B[k];K.append(k)
    return V[-1]-pr[-1],np.array(K[::-1])
def cost(x,y): h=np.diff(x);return (h**3/12+np.diff(y)**2/h).sum()
worst=[];
for (w,om,dt) in ((.02,.02,1e-5),(.03,.025,1e-5)):
  for rep in range(12):
    x,y,e,Z=path(w,om,dt,1e-3,1e4); blk=abs(x)<3*lam
    for th in (0,1e-9,1e-8,1e-7):
        v,K=opt(x,y,np.where(blk,th,0)); N=blk[K].sum()
        xx=x[K]; near=lambda c,r:(abs(xx-c)<=r)
        loc=all(near(c,om).any() for c in (-lam,0,lam)) and (near(-lam,om)|near(lam,om)|near(0,om)|(abs(xx)>=2*lam-1e-4)).all()
        iL=K[xx<-lam-om][-1];iR=K[xx>lam+om][0]
        Ps=np.concatenate([xx[xx<=x[iL]],[-lam],Z,[lam],xx[xx>=x[iR]]]);Ys=np.interp(Ps,x,y)
        D=v-cost(Ps,Ys); nv=(e>max(th,1e-30)**(1/3)).sum() if th else 0
        worst.append((w,th,D,nv,loc,min(y[iL],y[iR])>=1e-3*lam/8,N))
for w in (.02,.03):
  for th in (0,1e-9,1e-8,1e-7):
    R=[r for r in worst if r[0]==w and r[1]==th]; D=np.array([r[2] for r in R]);n=np.array([r[3] for r in R])
    s=f"  min F(P)-F(P*) = {D.min():.2e}" if th==0 else f"  min of [F(P)+theta N-F(P*)]/theta={D.min()/th:.2f}, n from {n.min()} to {n.max()}, min of excess/(n theta/8)={(D/(np.maximum(n,1)*th/8)).min():.1f}"
    print(f"  w={w} theta={th}:",s,"| knots as located:",all(r[4] for r in R),"| W(tau)>=c1:",all(r[5] for r in R))
