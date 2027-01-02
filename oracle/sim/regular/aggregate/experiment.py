import os
os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np, csv, sys
from scipy.special import betainc,betaln,xlogy
from weights import sizes,candidates
from hats import local_fits
from multiprocessing import Pool
families={'beta':[(1,2,2)],'tent':None,'ramp':[(1,2,1)],'bimodal':[(.5,6,20),(.5,20,6)],
          'weak':[(.85,1,1),(.15,2,1)],'skew':[(1,2,8)],'spike':[(.75,1,1),(.25,120,90)],
          'three':[(.3,5,30),(.4,30,30),(.3,30,5)]}
families.update({'shoulder':[(.8,3,7),(.2,9,5)],'edge':[(.6,1,1),(.4,1,18)],'offset':[(.75,1,1),(.25,45,150)],'gentle':[(.7,1,1),(.3,2,2)]})
def sample(rng,name,n,r):
    if name=='tent':
        a=.37
        return rng.triangular(0,a,1,(r,n)),lambda x:np.where(x<a,x*x/a,1-(1-x)**2/(1-a)),4/3
    pars=families[name]
    u=rng.choice(len(pars),size=(r,n),p=[p for p,a,b in pars])
    x=np.empty_like(u,dtype=float)
    for j,(p,a,b) in enumerate(pars):
        idx=u==j
        x[idx]=rng.beta(a,b,idx.sum())
    f2=sum(p*q*np.exp(betaln(a+c-1,b+d-1)-betaln(a,b)-betaln(c,d)) for p,a,b in pars for q,c,d in pars)
    return x,lambda z:sum(p*betainc(a,b,z) for p,a,b in pars),f2
def fit(x,k):
    r,n=x.shape
    G=np.diag(np.full(k,1.),1)
    G=G+G.T+np.diag([2]+[4]*(k-1)+[2])
    V=np.linalg.inv(G/(6*k))
    z=x*k
    j=z.astype(int)
    t=z-j
    h=(j+np.arange(r)[:,None]*(k+1)).ravel()
    left=np.bincount(h,(1-t).ravel(),r*(k+1))
    right=np.bincount(h+1,t.ravel(),r*(k+1))
    b=(left+right).reshape(r,k+1)/n
    g=b@V
    diag=np.mean(V[j,j]*(1-t)**2+2*V[j,j+1]*t*(1-t)+V[j+1,j+1]*t*t,1)
    score=(2*diag-(n+1)*np.sum(b*g,1))/(n-1)
    return g,score
def one(args):
    name,n,r,seed,wide=args
    rng=np.random.default_rng(seed)
    x,F,f2=sample(rng,name,n,r)
    base=max(3,round(n**.25))
    ks=np.unique([1,2,3,4,5,6,8,10,12,16,20,24,32,base,max(3,round(.5*n**.25)),round(1.5*n**.25)])
    ks=np.union1d(ks,sizes(n))
    lo=1 if wide else int(np.ceil(n**(1/3)/np.log(n)))
    hi=int(n**(1/3)*np.log(n))*(2 if wide else 1)
    ms=np.arange(lo,hi+1)
    edges=np.concatenate([np.arange(m+1)/m for m in ms])
    grids,cv=zip(*(fit(x,k) for k in ks))
    score=np.array(cv).T
    W=candidates(n,ks,score)
    W={k:W[k] for k in ['both','scaled']}
    allowed=np.isin(ks,sizes(n))
    extra=[]
    for label,(w,h) in zip(['single','pair'],local_fits(x,ks[allowed],score[:,allowed],(2,4,6,8,10),(1,),positive=True)):
        full=np.zeros_like(score);full[:,allowed]=w
        W[label]=full;extra.append(h)
    weights=np.stack(list(W.values()))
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
        bc.append(m*np.sum(np.diff(q,axis=1)**2,axis=1)+10*m/n)
        ls.append((2*m-(n+1)*e)/(n-1))
        br.append(m-1+np.log(m)**2.5-n*xlogy(q,m*q).sum(1))
        L.append(f2+e-2*m*(q*p).sum(1))
        t=z-u[j]
        y=I[:,:,j]+H[:,:,j]*t+(H[:,:,j+1]-H[:,:,j])*(t*t/(2*(u[j+1]-u[j])))
        C.append(e-2*m*np.einsum('prm,rm->pr',np.diff(y,axis=2),q))
    L=np.array(L); ii=np.arange(r)
    j=L.argmin(0)
    choices=dict(hindsight=j,fixed=np.full(r,np.argmin(M)))
    base,scaled,local,pair=np.argmin(C,axis=0)
    v=np.argmin(ls,axis=0)
    rel=ms[:,None]/ms[v]
    guard=np.where((rel>=1/3)&(rel<=3),bc,np.inf).argmin(0)
    choices.update(weighted=base,scaled=scaled,single=local,pair=pair,BR=np.argmin(br,axis=0),LSCV=v,BCV=guard)
    return [(name,n,seed,lo,hi,min(M),label,s,float(loss),int(m)) for label,choice in choices.items() for s,(loss,m) in enumerate(zip(L[choice,ii],ms[choice]))]
if __name__=='__main__':
    phase=sys.argv[1]
    families.update({'small':[(.85,1,1),(.15,80,120)],'twin':[(.5,1,1),(.25,40,110),(.25,110,40)]})
    families.update({'asymmetric':[(.5,1,1),(.32,34,130),(.18,110,56)],'close':[(.4,1,1),(.3,120,170),(.3,175,115)],'flat_top':[(.5,5,10),(.5,10,5)]})
    jobs=[(a,n,100,1410000+10000*i+100*j+k,False) for i,n in enumerate([100,1000]) for j,a in enumerate(families) for k in range(10)]
    with Pool(4) as pool,open(phase+'.csv','w') as f:
        w=csv.writer(f);w.writerow('density n seed lo hi fixed rule id loss bins'.split())
        for rows in pool.imap(one,jobs):
            w.writerows(rows);f.flush()
