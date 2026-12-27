import numpy as np, scipy.integrate as it
from numpy import tanh,sinh,sqrt,pi,exp,cosh
def lower(t):
 z=1-8/(3*pi)
 x=t*sqrt(2+(1-z)*t+(t/pi)**2)
 a = 3*(1-2*tanh(x/2)/x)/(x*x) if x>.01 else .25
 h = x/sinh(x)
 return h*sqrt(h)*exp(t-z*t**3*a/2)/sqrt(1+t/4)
def upper(t):
 u=t/sqrt(8)
 d=t*t*(u/tanh(u)+t/2)
 q=t*sqrt(t)*(1+t)
 w=(q*q/2)**(1/3)
 airy = exp(t+q*q/(4*d)-2338*w/1000)*(1+3*exp(-1562*w/1000))
 return sqrt(2*pi)*q*airy/sqrt(1+t/4)
def calc(m=2,lower=lower,upper=upper):
 def integrate(f,k):
  return it.quad(lambda t:f(t)*t**k/(pi*sqrt(t)),0,m)[0]+it.quad(lambda t:upper(t)*t**k/(pi*sqrt(t)),m,14)[0]
 mass=integrate(lower,0)
 b=((1-mass)*m**2+integrate(lower,2))/12
 q=.25-it.quad(lambda t:(1/4-1/(4+t)-t**3/(720*(1+t/4)**2))*lower(t)/(pi*sqrt(t)),0,4)[0]
 cost=3*(b*q*q/4)**(1/3)
 print('m=',m, 'mass=',round(mass,6), 'b=',round(b,7),'q=',round(q,7),'upper=', round(cost,7))
if __name__=='__main__':
 for m in [.5,1,1.25,1.5,1.75,2,2.25,2.5,2.75,3,3.5,4]:
  calc(m)
  print('weights', lower(m),upper(m))
 calc(14)
