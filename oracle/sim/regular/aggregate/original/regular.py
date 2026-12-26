"""Reference selectors for iid data on known [0,1] support."""
import numpy as np
from scipy.special import softmax

def sizes(n):
    return np.unique(np.ceil(n**.25*np.array([.1,.2,.3,.4,.5,.65,.8,1,1.25,1.5,1.75,2,2.5,3,4,5,6,8])).astype(int))

def local_fits(x,ks,cv,widths=(2,4,8,16,32),factors=(.25,1,4),positive=False):
    # Each column is centered and has unit continuous L2 norm.
    r,n=x.shape
    J=64
    u=np.arange(J+1)/J
    h=[]; logprior=[]
    for w in widths:
        centers=np.arange(0,J+1,max(1,w//4))
        for c in centers:
            y=np.maximum(0,1-abs(J*u-c)/w)
            y-=np.sum(y[:-1]+y[1:])/(2*J)
            y/=np.sqrt(np.sum(y[:-1]**2+y[1:]**2+y[1:]*y[:-1])/(3*J))
            h.append(y);logprior.append(-np.log(len(centers)))
    h=np.array(h).T
    z=x*J;j=np.minimum(z.astype(int),J-1);t=z-j
    ids=(j+J*np.arange(r)[:,None]).ravel()
    def counts(v):return np.bincount(ids,v.ravel(),r*J).reshape(r,J)/n
    a,b,c=counts(1-t),counts(t),counts(t*(1-t))
    mean=a@h[:-1]+b@h[1:]
    second=a@(h[:-1]**2)+b@(h[1:]**2)-c@(np.diff(h,axis=0)**2)
    cost=n*(2*second-(n+1)*mean**2)/(n-1)
    logits=-(n*(cv+1)+2*np.minimum(ks,2*n**.25))/4
    if ks[0]==1: logits=np.c_[logits,np.full(r,.5)]
    if positive:
        # Keep local peaks supported by a positive standardized contrast.
        cost=np.where(mean*np.sqrt(n)>=4,cost,np.inf)
    out=[]
    for fac in factors:
        W=softmax(np.c_[logits,-cost/4+np.array(logprior)+np.log(fac)],axis=1)
        weights=W[:,:len(ks)]
        extra=(W[:,-h.shape[1]:]*mean)@h.T
        out.append((weights,extra))
    return out


def select(x):
    """Choose a regular histogram count."""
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
    m=choose(*fits[0])
    if m==choose(*fits[-1]):return m
    w,extra=local_fits(x[None,:],ks,np.array([scores]),(2,4,6,8,10),(1,),positive=True)[0]
    grid=np.arange(65)/64
    u=np.unique(np.concatenate([grid]+[p for p,g in fits]))
    g=1-w.sum()+np.interp(u,grid,extra[0])
    for a,(p,h) in zip(w[0],fits):g+=a*np.interp(u,p,h)
    return choose(u,g)
