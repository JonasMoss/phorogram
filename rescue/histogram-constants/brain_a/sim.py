import numpy as np
rng=np.random.default_rng(841)
n=50000
theta=np.arange(1,60)*np.pi/120
ts=np.r_[0,np.geomspace(1e-5,80,200)]
def sums():
 P=[]
 for i in range(2):
  p,q=[np.zeros((n,len(theta))) for _ in range(2)]
  b=np.zeros(n)
  for t,dt in zip(ts[:-1],np.diff(ts)):
   x=np.sqrt(dt)*rng.normal(size=n)
   M=rng.exponential(.5,size=n)
   N=rng.exponential(.5,size=n)
   for k,ang in enumerate(np.cos(theta)):
    u=x-dt*ang; v=-x-dt*ang
    p[:,k]=np.maximum(p[:,k],b-t*ang+.5*(u+np.sqrt(u*u+4*dt*M)))
    q[:,k]=np.maximum(q[:,k],-b-t*ang+.5*(v+np.sqrt(v*v+4*dt*N)))
   b+=x
  P.append([p,q])
 return np.stack(P[0])+np.stack(P[1])[:,:,::-1]
m=sums()
sm=m.min(axis=2);nm=m[:,:,29]; mm=sm.min(axis=0)
print('E S²',np.mean(sm**2,axis=1), 'E minS²',np.mean(mm**2))
for z in [.8,.9,1,1.1,1.2,1.3,1.4]:
 print(z,np.mean(np.maximum(mm**2-z*z,0)),np.mean(np.maximum(z*z-sm.max(axis=0)**2,0)),np.mean(np.maximum(z*z-nm.max(axis=0)**2,0)))
