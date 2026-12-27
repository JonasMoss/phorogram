import numpy as np
rng=np.random.default_rng(720)
n=256
t=np.arange(1,n+1)/n
l=[.5,1,1.3,1.6,2,2.5]
res=np.zeros((len(l),4))
for i in range(250):
 x=rng.normal(size=(3,1024,n)).cumsum(2)/n**.5
 x=x-t*x[:,:,-1:]
 e=np.sqrt((x*x).sum(0))
 for j,L in enumerate(l):
  y=e*np.sqrt(L)+L**2*t*(1-t)
  z=np.exp(-2*L**1.5*e.mean(1))
  res[j]+=np.array([(z*(y**a).mean(1)).sum() for a in range(4)])
print(res/res[:,0,None])
