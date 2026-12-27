from lowerdens import *
def g(t,k):
 x,v,a=vd(t,k)
 return (x/sinh(x))**1.5*exp(t+(k*k*.5-1)*v*t**2-(v-(1-8/(3*pi))*(v-a))*t**3/2-.5*t**4*v/pi**2)/sqrt(1+t/4)
def l(t):return 1./4-1/(4+t)-(1/(1+t/4)**2)*t**3/720
def up(t):
 d=t*t*(t/sqrt(8)/tanh(t/sqrt(8))+t/2)
 q=t**1.5*(t+1); z=(q*q/2)**(1/3)
 return sqrt(2*pi)*q*exp(t+q*q/(4*d)-2.338*z)*(1+3*exp(-1.562*z))/sqrt(1+t/4)
for method in [lambda t:1.8,lambda t:1.42+.25*t,lambda t:sqrt(2+.85*t+.11*t*t),lambda t:sqrt(2+.77*t+.1*t*t)]:
 r=2
 b=r*r/12+quad(lambda t:(t*t-r*r)*g(t,method(t))/sqrt(t)/(12*pi),0,r)[0]+quad(lambda t:(t*t-r*r)*up(t)/sqrt(t)/(12*pi),r,12)[0]
 q=.25-quad(lambda t:l(t)*g(t,method(t))/sqrt(t)/pi,0,4)[0]
 print([method(t) for t in [0,1,2,3]],b,q,3*(b*q*q/4)**(1/3))
print([(t,up(t)) for t in [2,2.5,3,4,5,6,7,8]])
