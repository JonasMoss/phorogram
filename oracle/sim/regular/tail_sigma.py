import numpy as np
from fractions import Fraction as F
from math import lgamma
rng=np.random.default_rng(1)
pmf=lambda N,l: np.exp(N*np.log(l)-l-np.array([lgamma(k+1) for k in N]))
# (a) facts on g(N)=N-(N-l)^2, and one-sided mgf
worst=[-9]*4
for l in np.logspace(-4,2.5,80):
    N=np.arange(0,int(l+30*np.sqrt(l)+60)); g=N-(N-l)**2; p=pmf(N,l)
    worst[0]=max(worst[0],(g-2*l*(N>=1)).max()/l)
    worst[1]=max(worst[1],np.max(g[1:]-g[:-1]-2*l)/l)
    worst[2]=max(worst[2],abs((p*g).sum())/l+abs((p*g*g).sum()/(2*l*l)-1))
    for u in np.linspace(.02,1,30):
        t=u/(2*l); worst[3]=max(worst[3],np.log((p*np.exp(t*g)).sum())/(t*t*2*l*l))
print("g-2l1{N>=1}<=0:",worst[0],"| incr-2l<=0:",worst[1],"| mean/var err:",worst[2],"| logmgf/(t^2 var) max (<=0.7183):",worst[3])
# (b) exponents, exact
for sg in [F(1),F(5,4),F(3,2),F(2),F(5)]:
    a=1/(1+2*sg); th=1/(4*sg)
    assert a/2==th*(1-a) and a-(1-2*a)*th==th and (1-a)+2*th*(1-a)==1
    print("sigma",sg,"alpha",a,"theta",th,"window for log_n S: (5/6,",2*sg/3,")  old bound log_n(sQ) at S:",2*sg/3-F(1,6),"need<=2/3")
# (c) cell inequality: sum g(N_j(G)) <= sum g_l'(core)+2 lmax*(#near)+2 N dl , random tests
bad=0;tight=-1e9
for _ in range(20000):
    n=rng.integers(1,60); J=rng.integers(2,12); x=rng.random(n)
    h=1/J; d=rng.uniform(0,.3)*h
    e=np.arange(1,J)*h
    pert=e+rng.uniform(-d,d,J-1)
    N=np.histogram(x,np.r_[0,pert,1])[0]; l=n*np.diff(np.r_[0,pert,1])
    lo=np.r_[0,e+d]; hi=np.r_[e-d,1+1e-12]
    Nc=np.array([((x>=a)&(x<b)).sum() for a,b in zip(lo,hi)]); lc=n*(hi-lo)
    m=n-Nc.sum()
    L=(N-(N-l)**2).sum(); R=(Nc-(Nc-lc)**2).sum()+2*l.max()*m+(2*Nc*(l-lc)).sum()
    bad+=L>R+1e-9; tight=max(tight,L-R)
print("cell inequality violations",bad,"max L-R",tight)
# (d) two-phase gain: E|D(phi)-D(phi+1/2)| vs sd sqrt(2 nu int g^2)/n; bump p/w psi, psi=cos^2-type
def bump(size,rng):  # density 1+cos(2pi(x-.5)) on (0,1)
    out=np.empty(0)
    while len(out)<size:
        u=rng.random(2*size+50); v=rng.random(2*size+50)*2
        out=np.r_[out,u[v<1+np.cos(2*np.pi*(u-.5))]]
    return out[:size]
Fc=lambda x:(lambda x:x+np.sin(2*np.pi*(x-.5))/(2*np.pi))(np.clip(x,0,1))
for n,p,bins in [(10**5,1e-1,10),(10**6,1e-2,20),(10**6,1e-3,20),(10**6,1e-4,20)]:
    d=[]
    for _ in range(3000):
        x=bump(rng.poisson(n*p),rng); v=[]
        for ph in (0,.5):
            e=(np.arange(-1,bins+2)+ph)/bins
            N=np.histogram(x,e)[0]; l=n*p*np.diff(Fc(e)); v.append(((N-l)**2-l).sum())
        d.append(v[1]-v[0])
    d=np.array(d); pred=np.sqrt(2*(n*p)**2*1.5/bins)
    print(f"n={n} p={p} obs/bin={n*p/bins:.1f} sd/pred={d.std()/pred:.3f} E|.|/sd={abs(d).mean()/d.std():.3f}")
# (e) sup over phases of -sum Z for a piece, few observations, in units sqrt(sum l^2), and with bound lmax*log
for mu in [.01,.1,1,10,100,1000]:
    bins=20; r=[]
    for _ in range(1500):
        x=bump(rng.poisson(mu),rng); b=0
        for ph in np.linspace(0,1,40,endpoint=False):
            e=(np.arange(-1,bins+2)+ph)/bins
            N=np.histogram(x,e)[0]; l=mu*np.diff(Fc(e)); b=max(b,(N-(N-l)**2).sum())
        r.append(b)
    s2=np.sqrt(mu*mu*1.5/bins); print(f"mu={mu}: E sup={np.mean(r)/s2:.3f} max={np.max(r)/s2:.2f} (units sqrt sum l^2)")
