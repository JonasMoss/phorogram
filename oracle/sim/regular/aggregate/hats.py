import numpy as np
from scipy.special import softmax
def local_fits(x,ks,cv,widths=(2,4,8,16,32),factors=(.25,1,4),positive=False):
    # Each column is centered and has unit continuous L2 norm.
    r,n=x.shape
    J=64
    u=np.arange(J+1)/J
    h=[]; logprior=[]; centers_all=[]; widths_all=[]
    for w in widths:
        centers=np.arange(0,J+1,max(1,w//4))
        for c in centers:
            y=np.maximum(0,1-abs(J*u-c)/w)
            y-=np.sum(y[:-1]+y[1:])/(2*J)
            y/=np.sqrt(np.sum(y[:-1]**2+y[1:]**2+y[1:]*y[:-1])/(3*J))
            centers_all.append(c); widths_all.append(w)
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
    logits=np.c_[logits,np.full(r,.5)]
    if positive:
        # Keep local peaks supported by a positive standardized contrast.
        cost=np.where(mean*np.sqrt(n)>=4,cost,np.inf)
    out=[]
    for fac in factors:
        W=softmax(np.c_[logits,-cost/4+np.array(logprior)+np.log(fac)],axis=1)
        weights=W[:,:len(ks)]
        extra=(W[:,-h.shape[1]:]*mean)@h.T
        out.append((weights,extra))
    # Joint continuous least squares for two hats with disjoint raw supports.
    lp=np.asarray(logprior)
    best=np.argsort(cost-4*lp,axis=1)[:,:24]
    i,j=np.triu_indices(best.shape[1],1)
    i,j=best[:,i],best[:,j]
    row=np.arange(r)[:,None]
    center,width=np.array(centers_all),np.array(widths_all)
    ok=(abs(center[i]-center[j])>=width[i]+width[j]) & np.isfinite(cost[row,i]) & np.isfinite(cost[row,j])
    d=-h.min(0)
    rho=-d[i]*d[j]
    mi,mj=mean[row,i],mean[row,j]
    cross=rho-d[i]*mj-d[j]*mi
    trace=(second[row,i]+second[row,j]-2*rho*cross)/(1-rho**2)
    bi,bj=(mi-rho*mj)/(1-rho**2),(mj-rho*mi)/(1-rho**2)
    joint=n*(2*trace-(n+1)*(bi*mi+bj*mj))/(n-1)
    score=np.where(ok,-joint/4+lp[i]+lp[j],-np.inf)
    W=softmax(np.c_[logits,-cost/4+lp,score],axis=1)
    coef=W[:,logits.shape[1]:logits.shape[1]+len(lp)]*mean
    pair=W[:,-i.shape[1]:]
    np.add.at(coef,(row,i),pair*bi)
    np.add.at(coef,(row,j),pair*bj)
    out.append((W[:,:len(ks)],coef@h.T))
    return out
