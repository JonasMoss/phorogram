from newb import *
def vd(t,k):
 x=k*t
 v=1.5*(x/tanh(x)-1)/x**2
 a=3*(1-2*tanh(x/2)/x)/x**2
 return x,v,a
def density(t,k,method):
 x,v,a=vd(t,k)
 z=1-8/(3*pi)
 A=v-z*(v-a)
 J=A/4 # crude
 if method>=1:
  # projection Poincare J<=V/pi²
  J=v/pi**2+(A-a)/12
 if method>=2:
  J=.11*v
 if method>=3:
  A=.839*v
 if method>=4: A=.821*v
 return (x/sinh(x))**1.5*exp(t+(k*k*.5-1)*v*t**2-A*t**3/2-.5*t**4*J)/sqrt(1+t/4)
def U(t):
 d=(t/sqrt(8)/tanh(t/sqrt(8))+t/2)*t**2
 q=1.28*d**.75
 return exp(t+q*q/(4*d))*psi(q)/sqrt(1+t/4)
def u(t):
 d=(t/sqrt(8)/tanh(t/sqrt(8))+t/2)*t**2
 q=minimize_scalar(lambda q:q*q/4/d+log(psi(q)),bounds=(.05,500),method='bounded')
 return exp(t+q.fun)/sqrt(1+t/4)
if __name__=='__main__':
 for mode in [1,2,3,4]:
  def g(t):
   k=sqrt(2+.85*t+.11*t*t)
   return density(t,k,mode)
  for r in [1.5,1.75,2,2.25,2.5]:
   l=lambda t:(t*t-r*r)/sqrt(t)/(12*pi)
   b=r*r/12+quad(lambda t:l(t)*g(t),0,r)[0]+quad(lambda t:l(t)*u(t),r,10)[0]
   q=.25-quad(lambda t:sqrt(t)/(4*pi*(4+t))*g(t),0,5)[0]
   print(mode,r,b,q,3*(b*(q+.003)**2/4)**(1/3))
print([(t,U(t),u(t)) for t in [1.5,2,2.5,3,4,5]])
