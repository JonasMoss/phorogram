import sys;sys.argv=['x','0']
import numpy as np
src=open('hind.py').read().split('rng=np.random')[0];exec(src)
rng=np.random.default_rng(5)
f=D['Beta(4,8)'][0];S=setup(f);cdf=np.cumsum(f(g));cdf/=cdf[-1]
n=200;L=expected(S,n);e,ke,_=equal(L);fr,kf=search(L,ke)
v=[];w=[]
for r in range(3000):
  H=realized(S,np.interp(rng.random(n),cdf,g));v.append(H(kf[None])[0]);w.append(H(ke[None])[0])
print('free knots',t[kf],'exact',fr,'MC',np.mean(v),np.std(v)/3000**.5,'| equal exact',e,'MC',np.mean(w),np.std(w)/3000**.5)
for name in ('Beta(4,8)','3x^2','Beta(2,2)','two peaks .3/.1 .75/.03'):
  S=setup(D[name][0]);o=[]
  for n in (100,1000,10**4,10**5,10**6):
    L=expected(S,n);e,ke,_=equal(L,100);fr,kf=min(search(L,ke),search(L,np.array([0,G])),key=lambda z:z[0]);o.append((n,round(fr/e,3),len(kf)-1,len(ke)-1))
  print(name,'(n, free/equal, free count, equal count)',o,flush=True)
