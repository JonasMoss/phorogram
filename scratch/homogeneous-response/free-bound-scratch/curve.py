from opt import *
def q(g):
 G=np.array(g).reshape(-1)
 x=.99*pi*u/2
 a=.97-.64*u**4
 return 2*((1+G)*(sinc(np.outer(1+G,x))**2@(.99*w*a))-(.99*w*a)@sinc(x)**2)
g=np.geomspace(1e-4,80,12000)
Q=q(g)
for y in np.arange(.05,1.8,.05):
 term=Q/g+g*y*y/4
 print(round(y,3),round(min(term),6),round(g[np.argmin(term)],3))
