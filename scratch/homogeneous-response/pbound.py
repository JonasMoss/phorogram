import numpy as np
from scipy.optimize import minimize,differential_evolution
w=np.arange(.005,1.5,.01); l=np.linspace(.2,25,4000)
P=lambda y:1-y/12+y**2/360-y**3/20160
Pi=np.pi
def R(z,mu=.352):
 t,s,c,p,b=z
 a=P((b*w)**2)/(1+t*w*w+s*w**4)
 cost=np.sum(a*a*(1+t*w*w+s*w**4))*.01/Pi
 low=2*.01/Pi*np.array([sum(a*w**(2*i)) for i in range(4)])*np.array([1,-1/12,1/360,-1/20160])
 F=l*l/12*(1+c/t)**2/(1+l*l/(12*t)+l**4/(60*t*l*l+2520*s))-c*c/t
 return F+p*(1/l-mu)-cost+np.maximum(np.polyval(low[::-1],l*l),0)
if __name__=='__main__':
 res=differential_evolution(lambda z:-min(R(z)),[(.1,2),(.1,2),(.4,.9),(1,5),(2.5,3)],tol=1e-6)
 print(res.x,-res.fun)
 yy=R(res.x)
 print(l[1:-1][(yy[1:-1]<yy[:-2])&(yy[1:-1]<yy[2:])])
 for x in [1,1.5,2,2.5,2.8,3,3.5,4,5,6,10,100]:print(x,yy[np.argmin(abs(l-x))])
