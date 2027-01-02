"""Regular spline pilot ensemble on the line and positive half-line."""
import numpy as np
from scipy.linalg import solve_banded
from scipy.special import softmax

MULT = np.array([.25, .5, .75, 1., 1.5, 2., 3., 4., 6., 8.])
RHO = np.sqrt(3.) - 2.

def menu(n, half):
    counts = np.arange(int(np.ceil(n**(1/3)/np.log(n))), int(n**(1/3)*np.log(n))+1)
    phases = 1 if half else 8
    return np.repeat(counts, phases), np.tile(np.arange(phases)/phases, len(counts))

def spline(x, k, half):
    """Fit with knot spacing 1/k. Return primitive, leave-one-out CV, mean kernel diagonal."""
    r,n=x.shape
    z=x*k
    j=np.floor(z).astype(int)
    t=z-j
    # The homogeneous recurrence outside the data has decaying root RHO.
    lo=0 if half else j.min()-32
    length=j.max()+34-lo
    if length>1000000:
        raise ValueError('Knot span exceeds dense implementation limit')
    ids=(j-lo+np.arange(r)[:,None]*length).ravel()
    b=(np.bincount(ids,(1-t).ravel(),r*length)+np.bincount(ids+1,t.ravel(),r*length)).reshape(r,length)/n
    ab=np.ones((3,length))
    ab[1]=4
    ab[1,-1]+=RHO
    ab[1,0]=2 if half else 4+RHO
    g=solve_banded((1,1),ab,6*k*b.T).T
    diag=(1-t)**2+t**2+2*RHO*t*(1-t)
    if half:
        diag+=RHO**(2*j)*(1-t+RHO*t)**2
    trace=np.sqrt(3)*k*diag.mean(1)
    cv=(2*trace-(n+1)*(g*b).sum(1))/(n-1)
    prefix=np.c_[np.zeros(r),np.cumsum((g[:,1:]+g[:,:-1])/(2*k),axis=1)]
    def integral(edges):
        u=np.clip(edges*k-lo,0,length-1)
        i=np.minimum(u.astype(int),length-2)
        v=u-i
        return prefix[:,i]+v/k*(g[:,i]+.5*v*(g[:,i+1]-g[:,i]))
    return integral,cv,trace

def scores(x,half,truth=None):
    r,n=x.shape
    ms,phases=menu(n,half)
    low=x.min();high=x.max()
    grids=[np.arange(np.floor(low*m-p),np.floor(high*m-p)+2,dtype=int) for m,p in zip(ms,phases)]
    edges=[(g+p)/m for m,p,g in zip(ms,phases,grids)]
    points,inv=np.unique(np.concatenate(edges),return_inverse=True)
    ix=np.split(inv,np.cumsum(list(map(len,edges)))[:-1])
    fits=[spline(x,c*n**.25,half) for c in MULT]
    cv=np.array([s for _,s,_ in fits])
    tr=np.array([s for _,_,s in fits])
    W=np.array([softmax(-(n*cv+2*np.minimum(tr,2*n**.25))/4,axis=0),
                softmax(-n*cv/4,axis=0),np.eye(len(MULT))[3,:,None]*np.ones((1,r))])
    primitive=np.zeros((3,r,len(points)))
    for l,(integral,_,_) in enumerate(fits):
        primitive+=W[:,l,:,None]*integral(points)
    crit=np.empty((len(ms),4,r))
    losses=np.empty((len(ms),r)) if truth else None
    for i,(m,p,g,idx) in enumerate(zip(ms,phases,grids,ix)):
        b=len(g)-1
        ids=(np.floor(x*m-p).astype(int)-g[0]+b*np.arange(r)[:,None]).ravel()
        q=np.bincount(ids,minlength=b*r).reshape(r,b)/n
        e=m*(q*q).sum(1)
        crit[i,:3]=e-2*m*np.einsum('arb,rb->ar',np.diff(primitive[:,:,idx],axis=2),q)
        crit[i,3]=(2*m-(n+1)*e)/(n-1)
        if truth:
            F,f2=truth
            losses[i]=f2+e-2*m*(q*np.diff(F(edges[i]))).sum(1)
    return ms,phases,crit,losses

def select(x, *, half=False, unit=4., origin=0., shifts=True):
    """Return width and a bin edge in original units. For half=True origin is the known endpoint."""
    x=(np.asarray(x,float)-origin)/unit
    if x.ndim!=1 or x.size<3 or not np.isfinite(x).all() or (half and x.min()<0) or not 0<unit<np.inf:
        raise ValueError('Check observations, domain and unit')
    m,p,c,_=scores(x[None,:],half)
    i=np.argmin(np.where((p==0)|shifts,c[:,0,0],np.inf))
    return unit/m[i],origin+unit*p[i]/m[i]
