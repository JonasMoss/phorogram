from math import *
from scipy.integrate import quad
from scipy.optimize import minimize_scalar
def dens(z,h):
 return h/sqrt(2*pi*z)*exp(-z/6-z*(z-h)**2/24-z*h*h/12-sqrt(pi/8)*sqrt(z)*(z-h))
def cost(d,h):
 return quad(lambda z:dens(z,h)*z*(d-z),h,d)[0]/2
for d in [.5,.7,.74,.75,.8,1,1.2,1.4,1.58,1.8,1.9,2.1,2.61]:
 r=minimize_scalar(lambda h:-cost(d,h),bounds=(.01,d),method='bounded')
 print(d,round(r.x,4),round(-r.fun,6),round(cost(d,.37*d),6))
