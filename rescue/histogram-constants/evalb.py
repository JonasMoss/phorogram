import numpy as np
rng=np.random.default_rng(738)
n=256
m=50000
x=rng.normal(size=(5000,n,3))
def dat():
 x=rng.normal(size=(5000,n,3))
 x=(x-x.mean(axis=1)[:,None,:]).cumsum(1)/n**.5
 x=np.linalg.norm(x,axis=2)
 a=x.mean(1)
 z=(x.cumsum(1)-x*.5)/n
 return np.array([(x**2).mean(1),a**2, z.var(1), (z.mean(1)-a/2)**2]).T
V,A,J,D=np.vstack([dat() for _ in range(10)]).T
from scipy.integrate import quad_vec
print(V.mean(),A.mean(),J.mean(),D.mean())
for k in [1.,1.5,2.]:
 def f(t):
  w=np.exp(t-(2-k)*V*t*t-k*A*t**3/2-.5*k*k*t**4*(J+D/(1+k*t/4)))/(1+k*t/4)**.5
  return np.array([w.mean(),w.mean()*t*t/12,np.mean(w*J)*t**3])/np.pi/np.sqrt(t)
 print(k,quad_vec(f,0,8)[0])
 for t in [.25,.5,1,1.5,2,2.5,3,3.5,4,5,6]:
  print(t,f(t))
