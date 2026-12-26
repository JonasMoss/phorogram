"""Exact alias formula, flat-bottom construction (Theorem 2), and simulation against Theorem 1."""
import numpy as np, sys
rng=np.random.default_rng(1)
def E_alias(q,m):            # q: dict-like array q[a], a=0..Q (even extension). E(m)=|p-p_m|^2
    a=np.arange(1,len(q)); tot=2*np.sum(a**2.*q[1:]**2)
    s=np.bincount(a%m,weights=q[1:],minlength=m)+np.bincount((-a)%m,weights=q[1:],minlength=m)
    r=np.arange(m); w=(m*np.sin(np.pi*r/m)/np.pi)**2
    return tot-np.sum(w*s**2)
def test_alias():
    # 1. alias formula against direct quadrature
    q=np.zeros(40); q[[1,2,5,17,19,30]]=[.05,.01,.004,.002,-.001,.0007]
    def P(x): a=np.arange(1,40); return -(2*(q[1:]/(1))*np.cos(2*np.pi*np.outer(x,a))/(2*np.pi)).sum(1)  # antiderivative of 2 sum a q sin
    for m in [3,7,16,18,24]:
        e=np.arange(m+1)/m; pm=np.diff(P(e))*m
        print(m,E_alias(q,m), 2*np.sum((np.arange(40)*q)**2)-np.mean(pm**2))
# 2. construction
chi1=lambda t: np.where(t>0,np.exp(-1/np.maximum(t,1e-9)),0.)
chi=lambda y:(lambda u: chi1(1.5-u)/(chi1(1.5-u)+chi1(u-1)))(np.abs(y))
def build(N,K,Q,c,off,its,eps0=.08):
    """returns q, n ; off = Lambda*N^2 (depth in units N^-2)"""
    top=N+2*K+2; qlow=np.zeros(top); qlow[1]=eps0
    r=np.arange(Q//2+1,Q+1); qlow[r]=c/np.sqrt(Q)/r**2.
    a=np.arange(top); Alow=2*4*np.pi**2*np.sum(a**4.*qlow**2)
    n=6*N**3/Alow
    Lam=off/N**2; ks=np.arange(-2*K+1,2*K); ms=N+ks
    Elow=np.array([E_alias(qlow,m) for m in ms]); R=ms/n+Elow; tau=1+(R-R.min())/Lam
    th=Lam*N**2/(4*c*np.sqrt(Q)); V=chi(ks/K)*tau; hist=[]
    for i in range(its+1):
        q=qlow.copy(); q[ms]=th*V/N**2
        F=(R-ms/n-np.array([E_alias(q,m) for m in ms])+2*np.sum(ms**2.*q[ms]**2))/Lam
        res=(tau-F)[np.abs(ks)<=K]; hist.append(np.abs(res).max())
        if i<its: V=chi(ks/K)*(tau-(F-V))
    return q,qlow,n,hist
def report(name,q,n,win,reps,cells):
    a=np.arange(len(q)); A=2*4*np.pi**2*np.sum(a**4.*q**2); m0=(A*n/6)**(1/3)
    f2=1+2*np.sum((a*q)**2.)
    ms=np.arange(*win); M=ms/n+np.array([E_alias(q,m) for m in ms])
    g=np.sqrt(f2*m0*np.log(m0))/n; ex=(M-M.min())/g
    ts=np.sort(ex); Phi=np.max(np.sqrt(4/3*np.log(np.arange(1,len(ts)+1))/np.log(m0))-ts)
    # density cell masses
    x=(np.arange(cells)+.5)/cells
    co=np.zeros(cells//2+1,complex); co[:len(q)]=-1j*a*q*np.exp(1j*np.pi*a/cells); f=1+np.fft.irfft(co*cells,cells)
    sd=np.sqrt(f/cells); gain=[]; model=[]
    sig=np.sqrt(2*m0*f2/3)/n
    idx=[np.rint(np.arange(m+1)*cells/m).astype(np.int64) for m in ms]
    cum=np.concatenate([[0],np.cumsum(f/cells)])
    for _ in range(reps):
        W=np.concatenate([[0],np.cumsum(sd*rng.standard_normal(cells))])
        D=np.array([m*(np.sum(np.diff(W[i])**2)-cum[-1]) for m,i in zip(ms,idx)])/n
        gain.append(-(M-M.min()+D).min()/g); 
    model=[-(ex*g+sig*rng.standard_normal(len(ms))).min()/g for _ in range(2000)]
    print(f"{name}: m0={m0:.0f} A={A:.3f} minf={f.min():.2f} N(.05)={np.sum(ex<=.05)} N(.3)={np.sum(ex<=.3)} N(1)={np.sum(ex<=1)} Phi={Phi:.3f} sim={np.mean(gain):.3f}({np.std(gain)/reps**.5:.3f}) model={np.mean(model):.3f}",flush=True)
if __name__=='__main__': test_alias()
