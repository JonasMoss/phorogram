import numpy as np
from scipy.optimize import minimize, differential_evolution
o=(np.arange(256)+.5)/96
l=np.linspace(1.5,40,480)
P=np.sinc(l[:,None]*o[None,:]/(2*np.pi))**2
v=l**2/12
def obj(x,show=False):
 t,s,c,j=x
 a=np.sinc(j*o/(2*np.pi))**2/(1+t*o**2+s*o**4)
 cost=np.sum(a**2*(1+t*o**2+s*o**4))/(96*np.pi)
 f=v*(1+c/t)**2/(1+v/t+l**4/(60*t*l**2+2520*s))-c*c/t
 sums= f+2*(P@a)/(96*np.pi)-cost
 if show:print(x,np.min(sums),l[np.argmin(sums)],'end',sums[-1],sums[0])
 return -np.min(sums)
res=differential_evolution(obj,[(.05,2),(.01,3),(0,1),(1,3)],tol=.0000001)
obj(res.x,True)
