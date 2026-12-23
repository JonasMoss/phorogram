# no look-ahead: stop a Brownian motion at tau, pay tau^3/12 + W^2/tau, start again. least rate mu: inf E[pay - mu tau] = 0.
# with t=e^s, u=W/sqrt(t): u is a stationary OU process in s, generator (1/2)d_uu-(u/2)d_u.
import numpy as np
def solve(ds,du,Umax=6.,smax=np.log(9.),smin=-12.):
    u=np.arange(-Umax,Umax+du/2,du);m=len(u);A=np.zeros((m,m))
    for i in range(m):
        p=.5/du**2;d=-u[i]/2/(2*du)
        if 0<i<m-1:A[i,i-1]=p-d;A[i,i+1]=p+d;A[i,i]=-2*p
        elif i==0:A[0,0]=-3/du;A[0,1]=3/du
        else:A[i,i]=-3/du;A[i,i-1]=3/du
    P=np.linalg.inv(np.eye(m)-ds*A);w=np.exp(-u*u/2);w/=w.sum();S=np.arange(smax,smin,-ds)
    def val(mu):
        G=lambda s:np.exp(3*s)/12+u*u-mu*np.exp(s)
        V=G(smax);b={}
        for s in S[1:]:
            g=G(s);V=np.minimum(g,P@V);
            t=np.exp(s)
            for k in(.01,.1,.5,1,1.5,2,2.5,3):
                if k not in b and t<=k:
                    q=np.abs(u[g<=V+1e-12]);b[k]=round(q.max(),2) if len(q) else 0
        return w@V,b
    lo,hi=.3,.83
    for _ in range(16):
        mid=(lo+hi)/2
        if val(mid)[0]<0:hi=mid
        else:lo=mid
    return hi,val(hi)[1]
for ds,du in((.02,.08),(.01,.04),(.005,.03)):
    c,b=solve(ds,du);print(ds,du,'online constant %.4f'%c,'ratio to pre-data %.3f'%(c/.82548),'factor %.2f'%((.82548/c)**1.5),'stop if |W|/sqrt(t) <=',b,flush=True)
