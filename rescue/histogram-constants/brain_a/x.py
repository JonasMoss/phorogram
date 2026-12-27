import numpy as np
rng=np.random.default_rng(134)
n=300000
for t in (.05,.1,.15,.2,.3,.5,.7,1):
 B,D=rng.normal(0,t**.5,(2,n))
 E,F,G,H=rng.exponential(.5,(4,n))
 k=2**.5-1
 Vx=B-t+E;Vy=D-t+F
 def maxb(B,W,k):
  y=-B-k*t
  return .5*(y+np.sqrt(y*y+4*t*W))
 Ux=maxb(B,G,k);Uy=maxb(D,H,k)
 A=Vx+Uy;C=Vy+Ux;J=np.maximum(0,np.minimum(A,C))
 print(t,*[2*np.mean(np.maximum(0,J**2-z*z)) for z in (0,.6,.8,.9,1,1.1,1.2)])
