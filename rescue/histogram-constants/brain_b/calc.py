from scipy.integrate import quad
from scipy.optimize import minimize_scalar
import numpy as np
R=400000
np.random.seed(4)
a,b=np.random.exponential(.5,size=(2,R));u=np.random.wald(a,a*a)/(a*a);v=np.random.wald(b,b*b)/(b*b)
for r in [.01,.03,.05,.08,.1,.12,.15,.2,.25,.3,.4,.5]:
 lo=r*np.ones_like(u);hi=1/r*np.ones_like(u)
 for i in range(27):
  y=(lo+hi)/2
  c=y*y*(y-r)*v > (1-r*y)*u
  hi=np.where(c,y,hi);lo=np.where(c,lo,y)
 aa=lambda t:v*(t**2/2-r*t)
 bb=lambda t:u*(-1/t-r*np.log(t))
 withr=(aa(y)-aa(r)+bb(1/r)-bb(y))/(1-r*r)
 nr=u**(2/3)*v**(1/3)*1.5
 d=2*(a*a*b*(withr-nr))
 yy=1/y
 aa=lambda t:u*(t**2/2-r*t)
 bb=lambda t:v*(-1/t-r*np.log(t))
 d+=2*a*b*b*((aa(yy)-aa(r)+bb(1/r)-bb(yy))/(1-r*r)-1.5*v**(2/3)*u**(1/3))
 m=(16/7-r*np.log(r)/(1-r*r)+d.mean())
 I=lambda l:quad(lambda p:(p*(1-p))**2/(1-l*(p*p+(1-p)**2+2*r*p*(1-p))),0,1)[0]
 opt=minimize_scalar(lambda l:I(l)/(l),bounds=(0,1),method='bounded')
 print(r,m,d.std()/np.sqrt(R), (16/7-r*103/60)/(1-r*r),16/7/(12*m*opt.fun),opt.x)
