import sys;sys.argv=['x','0']
import numpy as np
src=open('hind.py').read().split('rng=np.random')[0];exec(src)
rng=np.random.default_rng(7);name='Beta(2,2)';f=D[name][0];S=setup(f);cdf=np.cumsum(f(g));cdf/=cdf[-1]
J=(12**.4*f(g)**.8).mean()
for n in (1000,10000):
  L=expected(S,n);e,ke,_=equal(L);fr,kf=search(L,ke);o=[]
  for r in range(20):
    H=realized(S,np.interp(rng.random(n),cdf,g));he,khe,_=equal(H)
    a=min(search(H,khe),search(H,kf),key=lambda z:z[0])
    b=a
    for q in range(12):
      m=rng.integers(3,20);K=np.sort(np.concatenate([[0,G],rng.choice(np.arange(1,G),m,replace=False)]));b=min(b,search(H,K),key=lambda z:z[0])
    o.append([a[0],b[0],len(a[1])-1,len(b[1])-1])
  o=np.array(o).mean(0);print(name,n,'scaled: design',fr*n**.8/J,'(limit',1.25*180**-.2,') hindsight 2 starts',o[0]*n**.8/J,'14 starts',o[1]*n**.8/J,'ratio',o[1]/fr,'counts',o[2:],flush=True)
