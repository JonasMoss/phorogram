"""Theorem 2 at large N: exact risk near N from the sparse alias formula; how flat is it, in units of gamma?"""
import numpy as np
from check import chi
def go(N,K,Qf,z,c=.08,e0=.08,its=10):
    Q=2*int(Qf*K/2); Lam=N**(-2-z); th=Lam*N**2/(4*c*Q**.5); A=8*np.pi**2*(e0**2+c*c/Q*Q/2); n=6*N**3/A
    k=np.arange(-3*K,3*K+1); m=N+k
    rl=np.concatenate([[1],np.arange(Q//2+1,Q+1)]); ql=np.concatenate([[e0],np.full(Q//2,c/Q**.5)/np.arange(Q//2+1,Q+1)**2.])
    x=np.pi*rl[:,None]/m; w=rl[:,None]**2*np.sinc(x/np.pi)**2
    # base risk minus its value at N, computed without cancellation: k/n + A/12 (1/m^2-1/N^2) + O(Q^2/N^4) part
    d=k/n+A/12*(-k*(m+N)/(m*1.*m*N*N)); 
    d=d-sum(2*q*q*r**6*np.pi**4*2/45*(1/m**4.-1/N**4.) for r,q in zip(rl,ql))
    tau=1+(d-d.min())/Lam
    def F(V):
        pad=5*K; Vp=np.zeros(len(k)+2*pad); Vp[pad:-pad]=V
        i=np.arange(len(k))+pad
        cr=sum(2*th/N**2*w[j]*ql[j]*(Vp[i+r]+Vp[i-r])*1. for j,r in enumerate(rl))*1.
        # cross = 4 sum_{r in Z} w qlow(r) qhigh(m+r)= 4 sum_{r>0} w qlow (qh(m+r)+qh(m-r)) ; factor below
        cr*=2
        H=sum(2*(r*np.sinc(r/m))**2*(th/N**2*(Vp[i+r]+(Vp[i-r])))**2 for r in range(1,5*K))
        return (cr+H)/Lam
    ch=chi(k/K); V=ch*tau; g=np.sqrt(N*np.log(N))/n; ins=np.abs(k)<=K; out=[]
    for t in range(its+1):
        f=F(V); out.append(np.abs((tau-f)[ins]).max()*Lam/g)
        if t<its: V=ch*(tau-(f-V))
    ex=(tau-f)*Lam/g; a=np.log(K)/np.log(N)
    AH=8*np.pi**2*np.sum(m**4.*(th*V/N**2)**2)/A
    print(f"N={N:.0e} K={K} Lam/gamma={Lam/g:.0f} A_high/A={AH:.1e} max|M-level|/gamma on |k|<=K:",*[f"{o:.1e}" for o in out],f"| min over |k|<=3K {ex.min():.1e}, min over 2K<|k|: {ex[np.abs(k)>=2*K].min():.0f}, count<=3gamma {np.sum(ex<=3)} (2K={2*K})",flush=True)
P=dict(c=.1,e0=.02)
for Qf in (.05,.02): go(10**12,1000,Qf,.25,its=6,**P)
