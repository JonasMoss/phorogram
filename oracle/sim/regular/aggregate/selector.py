"""Reference selectors for iid data on known [0,1] support."""
import numpy as np
from weights import sizes
from hats import local_fits

def select(x,method="pair"):
    """Choose a regular histogram count. Use method='single' to omit paired peaks."""
    x=np.asarray(x,float)
    if x.ndim!=1 or len(x)<3 or not np.all((x>=0)&(x<=1)):
        raise ValueError('Supply at least three finite observations in [0,1]')
    n=len(x)
    lo=int(np.ceil(n**(1/3)/np.log(n)))
    hi=int(n**(1/3)*np.log(n))
    ms=range(lo,hi+1)
    q={m:np.bincount(np.minimum((x*m).astype(int),m-1),minlength=m)/n for m in ms}
    def score(m,mass):
        return m*(q[m]@(q[m]-2*mass))
    def choose(knots,g):
        cum=np.r_[0,np.cumsum((g[1:]+g[:-1])*np.diff(knots)/2)]
        slope=np.diff(g)/np.diff(knots)
        def objective(m):
            e=np.arange(m+1)/m
            j=np.minimum(np.searchsorted(knots,e,side='right')-1,len(slope)-1)
            t=e-knots[j]
            return score(m,np.diff(cum[j]+t*(g[j]+slope[j]*t/2)))
        return min(ms,key=objective)
    ks=sizes(n)
    fits=[];scores=[]
    for k in ks:
        off=np.diag(np.ones(k),1)
        gram=(off+off.T+np.diag([2]+[4]*(k-1)+[2]))/(6*k)
        v=np.linalg.inv(gram)
        j=np.minimum((k*x).astype(int),k-1)
        t=k*x-j
        b=(np.bincount(j,1-t,k+1)+np.bincount(j+1,t,k+1))/n
        g=v@b
        diagonal=((1-t)**2*v[j,j]+2*t*(1-t)*v[j,j+1]+t*t*v[j+1,j+1])
        scores.append((2*diagonal.mean()-(n+1)*(b@g))/(n-1))
        fits.append((np.arange(k+1)/k,g))
    if method not in ('single','pair'): raise ValueError('Unknown selector')
    w,extra=local_fits(x[None,:],ks,np.array([scores]),(2,4,6,8,10),(1,),positive=True)[int(method=='pair')]
    grid=np.arange(65)/64
    u=np.unique(np.concatenate([grid]+[p for p,g in fits]))
    g=1-w.sum()+np.interp(u,grid,extra[0])
    for a,(p,h) in zip(w[0],fits):g+=a*np.interp(u,p,h)
    return choose(u,g)
