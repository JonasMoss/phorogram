import numpy as np
from math import factorial as F
from numpy.polynomial import legendre as Lg
B={1:1/6,2:1/30,3:1/42,4:1/30}
def D(c,d,s): return (2*s+1)/(2*s)*d**(2*s/(2*s+1))*(2*s*c)**(1/(2*s+1))
x=(np.arange(20000)+.5)/20000; k=np.arange(-400,401)[:,None]
def tau_smooth(s):
    a=np.abs(x+k)**(-2.0*s); return np.mean((a**2).sum(0)/a.sum(0)**2)
def tau_disc(s):
    # average over phase t of (1/s) tr(P P_t); cells [0,1] vs [t,t+1]
    g,w=Lg.leggauss(12); tot=0
    for t in (g+1)/2:
        pass
    val=0
    for t,wt in zip((g+1)/2,w/2):
        v=0
        for lo,hi,sh in((t,1,t),(0,t,t-1)):
            u=lo+(hi-lo)*(g+1)/2; wu=w/2*(hi-lo)
            P=np.array([np.sqrt(2*j+1)*Lg.Legendre.basis(j)(2*u-1) for j in range(s)])
            Q=np.array([np.sqrt(2*j+1)*Lg.Legendre.basis(j)(2*(u-sh)-1) for j in range(s)])
            v+=((P*wu@Q.T)**2).sum()
        val+=wt*v
    return val/s
for s in (1,2,3,4):
    ca=F(s)**2/F(2*s)/F(2*s+1); cb=B[s]/F(2*s)
    rho=(cb/ca)**(1/(2*s)); q=1/(s+1-rho); e=(s+1)*q-1
    ta,tb=tau_disc(s),tau_smooth(s)
    print(s,'1/ca',round(1/ca),'1/cb',round(1/cb),'Cfix a,b %.4f %.4f'%(D(ca,s,s),D(cb,1,s)),
     'len a,b %.2f %.2f'%((s/(2*s*ca))**(1/(2*s+1)),(1/(2*s*cb))**(1/(2*s+1))),
     'tau a,b %.4f %.4f'%(ta,tb),'share u=1 a,b %.3f %.3f'%((1+1/(s*(1-ta)))**-.5,(1+1/(s*(1-tb)))**-.5),
     '(b) pure-phase q* %.4f jump %.2f'%(q,1+2*s/e))
