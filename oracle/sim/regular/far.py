# Free phases of far bumps. Bump k: mass p_k = c k^-1.02, width w_k = k^-1/4, shape cos^2.
# Sum over bumps of E max(-D_k(phase 0), -D_k(phase 1/2)), divided by sqrt(m0)|f|/n. K = sqrt(n).
import numpy as np
r=np.random.default_rng(1); eps=.02
Fc=lambda u:np.where(u<=0,0,np.where(u>=1,1,u-np.sin(2*np.pi*u)/(2*np.pi)))  # cdf of 2 sin^2(pi u)
kk=np.arange(1,2*10**6); Z=(kk**-(1+eps)).sum()+ (2e6)**-eps/eps
for n in(1e4,1e6,1e8,1e10):
    K=int(n**.5); k=np.arange(1,K+1.); p=k**-(1+eps)/Z; w=k**-.25
    f2=1.5*((kk**-(1+eps)/Z)**2/kk**-.25).sum(); A=2*np.pi**2*((kk**-(1+eps)/Z)**2/kk**-.75).sum()
    m=(A*n/6)**(1/3); tot=0
    sub=np.unique(np.geomspace(1,K,60).astype(int)); val=[]
    for a in sub:
        P,W=p[a-1],w[a-1]; J=int(W*m)+3; d=[]
        # half-cell refinement gives both phases from the same Poisson counts
        e=(np.arange(-2,2*J+1))/(2*m)/W; lam=n*P*np.diff(Fc(e)); N=r.poisson(lam,(400,len(lam)))-lam
        q0=((N[:,0::2][:,:N[:,1::2].shape[1]]+N[:,1::2])**2).sum(1); x=N[:,1:]; l=x.shape[1]//2*2; q1=((x[:,0:l:2]+x[:,1:l:2])**2).sum(1)
        val.append(.5*np.abs(q0-q1).mean()*m/n**2)
    tot=np.interp(np.log(k),np.log(sub),np.log(val)); tot=np.exp(tot).sum()
    print("n=%.0e m0=%.0f K=%d"%(n,m,K),"far gain/(|f|sqrt(m0)/n) = %.2f"%(tot/(np.sqrt(f2*m)/n)),"sqrt(log m0) = %.2f"%np.sqrt(np.log(m)),"K^(1/8-eps) %.2f"%K**(.125-eps))
