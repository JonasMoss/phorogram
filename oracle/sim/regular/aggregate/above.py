import os
os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np, csv
from multiprocessing import Pool
from experiment import families,sample,fit
from regular import local_fits,sizes
from original.regular import local_fits as legacy
families.update({'small':[(.85,1,1),(.15,80,120)],'twin':[(.5,1,1),(.25,40,110),(.25,110,40)]})
families.update({'asymmetric':[(.5,1,1),(.32,34,130),(.18,110,56)],'close':[(.4,1,1),(.3,120,170),(.3,175,115)],'flat_top':[(.5,5,10),(.5,10,5)]})

families.update({'uniform':[(1,1,1)],'tilt025':[(.975,1,1),(.025,2,1)],'tilt05':[(.95,1,1),(.05,2,1)]})
def one(args):
    name,n,r,seed=args
    x,F,f2=sample(np.random.default_rng(seed),name,n,r)
    ks=sizes(n)
    lo=int(np.ceil(n**(1/3)/np.log(n)))
    hi=int(n**(1/3)*np.log(n))
    ms=np.arange(lo,hi+1)
    edges=np.concatenate([np.arange(m+1)/m for m in ms])
    grids,cv=zip(*(fit(x,k) for k in ks))
    score=np.array(cv).T
    W=[np.broadcast_to(ks==k,score.shape) for k in (ks[0],ks[-1])]
    extra=[]
    for fn in (legacy,local_fits):
        w,h=fn(x,ks,score,(2,4,6,8,10),(1,),positive=True)[0]
        W.append(w);extra.append(h)
    weights=np.stack(W)
    # Evaluate all pilots at the same knots on the union of the spline grids.
    u=np.unique(np.concatenate([np.arange(k+1)/k for k in list(ks)+[64]]))
    vals=np.stack([np.array([np.interp(u,np.arange(k+1)/k,row) for row in g]) for k,g in zip(ks,grids)],axis=1)
    H=np.einsum('prk,rku->pru',weights,vals)
    H+=1-weights.sum(2,keepdims=True)
    for a,h in enumerate(extra):
        H[2+a]+=np.array([np.interp(u,np.arange(65)/64,row) for row in h])
    I=np.concatenate([np.zeros((*H.shape[:2],1)),np.cumsum((H[:,:,1:]+H[:,:,:-1])*np.diff(u)/2,axis=2)],axis=2)
    assert np.max(abs(I[:,:,-1]-1))<1e-9
    js=np.searchsorted(u,edges,side='right').clip(1,len(u)-1)-1
    e0=0
    M=[]; L=[]; C=[]; bc=[]; ls=[]; br=[]
    for m in ms:
        z=edges[e0:e0+m+1]; j=js[e0:e0+m+1]; e0+=m+1
        p=np.diff(F(z))
        M.append(f2+m/n-(1+1/n)*m*(p@p))
        q=np.bincount(((x*m).astype(int)+m*np.arange(r)[:,None]).ravel(),minlength=m*r).reshape(r,m)/n
        e=m*(q*q).sum(1)
        L.append(f2+e-2*m*(q*p).sum(1))
        t=z-u[j]
        y=I[:,:,j]+H[:,:,j]*t+(H[:,:,j+1]-H[:,:,j])*(t*t/(2*(u[j+1]-u[j])))
        C.append(e-2*m*np.einsum('prm,rm->pr',np.diff(y,axis=2),q))
    L=np.array(L); ii=np.arange(r)
    j=L.argmin(0)

    first,last,old,new=np.argmin(C,axis=0)
    agree=first==last
    choices=[j,np.where(agree,first,old),old,np.where(agree,first,new),new]
    return [[name,n,seed,r,i,int(agree[i]),min(M)]+[a for z in choices for a in (ms[z[i]],L[z[i],i])] for i in ii]

if __name__=='__main__':
    jobs=[(name,10001,50,1900000+100*j+k) for j,name in enumerate(families) for k in range(2 if j<17 else 10)]
    with Pool(4) as pool,open('above.csv','w') as f:
        w=csv.writer(f)
        w.writerow('density n seed batch id agree fixed'.split()+[label+a for label in ['oracle','original','no_guard','no_cutoff','new'] for a in ['_m','_loss']])
        for rows in pool.imap(one,jobs):
            w.writerows(rows);f.flush()
