from lowerdens import *
for k in [1.8,2,2.3]:
 def g(t):
  x,v,a=vd(t,k)
  return (x/sinh(x))**1.5*exp(t+(k*k*.5-1)*v*t**2-(v-(1-8/(3*pi))*(v-a))*t**3/2-.5*t**4*v/pi**2)/sqrt(1+t/4)
 def l(t):return 1./4-1/(4+t)-(1/(1+t/4)**2)*t**3/720
 for r in [1.8,2,2.1]:
  b=r*r/12+quad(lambda t:(t*t-r*r)*g(t)/sqrt(t)/(12*pi),0,r)[0]+quad(lambda t:(t*t-r*r)*u(t)/sqrt(t)/(12*pi),r,12)[0]
  q=.25-quad(lambda t:l(t)*g(t)/sqrt(t)/pi,0,4)[0]
  print(k,r,b,q,3*(b*q*q/4)**(1/3))
