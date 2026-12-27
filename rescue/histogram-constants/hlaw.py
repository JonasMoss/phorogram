from newb import *
from scipy.special import ndtr
from scipy.integrate import quad_vec
from scipy.interpolate import CubicSpline
from functools import lru_cache
def psi1(t):
 if t<.01:return exp(-2*sqrt(pi/8)*t**1.5)
 return psi(2*t**1.5)
def H(p,kind=0):
 if kind==2:
  def cost(b):
   v=(p+b)*sqrt(b)
   return 2*(p+b)*ndtr(v)+2*exp(-v*v/2)/sqrt(2*pi*b)
  return minimize_scalar(cost,bounds=(.001,10),method='bounded').fun
 def I(s):
  t=s*s
  return (exp(-p*p*t/2)-exp(-.5*(p+t)**2*t-t**3/6)*(psi1(t) if kind==0 else exp(-2*sqrt(pi/8)*t**1.5)))*sqrt(2/pi)/t
 return 2*max(p,0)+quad(I,0,5)[0]
h=CubicSpline(np.arange(-8,12.01,.1),[H(p,1) for p in np.arange(-8,12.01,.1)])
def W(l):
 return exp(-l**3/6)*2*quad(lambda y:exp(-l*y*y/2)*max(0,h(l-y))*h(l+y),0,7)[0]
def p(l):
 return l**2/4*sqrt(2/pi)*l**(-1.5)*psi1(l)*W(l)
if __name__=="__main__":
 for u in [-4,-3,-2,-1,0,.25,.5,1,1.5,2,2.5,3,4]:
  print(u, H(u),H(u,1),H(u,2))
 for l in np.arange(.1,3.01,.2):print(l,p(l),W(l))
 print(quad_vec(lambda l:p(l)*np.array([1,l**2,l**6,l**1.5]),0,5)[0])

