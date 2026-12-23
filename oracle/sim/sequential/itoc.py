# bins per unit for the left-to-right rule: 1/int nu(alive at t) dt, nu = excursion measure with nu(length>t)=sqrt(2/(pi t)), killed at |w|<=b(t)sqrt(t)
import numpy as np
tb=np.array([0,.1,.5,1,1.5,2,2.5,3,3.4]);bb=np.array([0,.03,.12,.33,.69,1.17,1.71,2.37,9])
for du,ds in((.02,.002),(.01,.001)):
    u=np.arange(0,7,du);p=u*np.exp(-u*u/2);t0=1e-5;p*=np.sqrt(2/np.pi/t0)/(p.sum()*du);tot=2*np.sqrt(2*t0/np.pi);s=np.log(t0);m=len(u)
    # Crank-Nicolson for p_s = (1/2)p'' + (1/2)(u p)'
    from numpy.linalg import inv
    A=np.zeros((m,m));
    for i in range(1,m-1):A[i,i-1]=.5/du**2-u[i-1]/4/du;A[i,i]=-1/du**2;A[i,i+1]=.5/du**2+u[i+1]/4/du
    B=inv(np.eye(m)-ds/2*A)@(np.eye(m)+ds/2*A)
    while np.exp(s)<3.4:
        a=p.sum()*du;p=B@p;s+=ds;t=np.exp(s);p[u<=np.interp(t,tb,bb)]=0;tot+=(a+p.sum()*du)/2*t*ds
    print('left to right, bins constant',round(1/tot,4))
