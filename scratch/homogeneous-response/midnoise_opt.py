import numpy as np
from scipy.optimize import minimize
def Q(d,l,t):
    l,t=np.broadcast_arrays(l,t)
    k,x=np.minimum(l,t),np.maximum(l,t)
    h=np.maximum(0,d+k-x)
    c=1/x-k/(3*x**2)
    a=(k*d*d/6-d**3/30-h**5/(60*d*d))/(k*x)**2
    b=(k*d*d-d**3/3-h**3/6)/(3*(k*x)**2)
    return c-a,b
def opt(d,N=70):
    ls=d*np.arange(1,2.501,.01)
    if N:ls=np.r_[ls,d*np.linspace(2.52,8,N)]
    m,n=Q(d,ls,ls[:,None])
    vs=ls**2/12
    us=1/ls
    def ev(w):
      x=w[:-1]
      return np.array([x@(m@x)+d*d/12+x@(n@x),x@(m@x)+d/(6*(us@x))-d*d/12,vs@x])-w[-1]
    def der(w):
      x=w[:-1]
      return np.c_[np.array([2*(m+n)@x,2*m@x-d*us/(6*(us@x)**2),vs]),-np.ones(3)]
    x=np.r_[np.full(len(ls),.001),.58]
    x[0]=1-sum(x[1:-1])
    from threadpoolctl import threadpool_limits
    with threadpool_limits(1):
      res=minimize(lambda w:w[-1],x,jac=lambda w: np.r_[0*w[:-1],1.],bounds=[(0,None)]*len(x),constraints=[dict(type='eq',fun=lambda w:sum(w[:-1])-1,jac=lambda w: np.r_[np.ones(len(ls)),0.]),dict(type='ineq',fun=lambda x:-ev(x),jac=lambda x:-der(x))],method='SLSQP',options={'ftol':1e-10})
    z=res.x[:-1]
    print(d,res.x[-1],res.multipliers,[(float(round(ls[i],5)),float(round(z[i],5))) for i in np.where(z>1e-4)[0]],round(1/(z@us),4),flush=True)
if __name__=='__main__':
 for d in (1.4,1.5,1.6,1.7,1.9,2,2.2,2.4,2.5):opt(d)
