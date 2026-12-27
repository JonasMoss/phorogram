from integrate import *
def ratio(x,m=10,n=8):
 z=1-8/(3*pi)
 s=np.arange(m+1)**2/(2*m**2)
 T=(s/tanh(x)-sinh(x*(2*s-1))/(2*x*sinh(x)))/(2*x)
 mg=4*sum(sqrt(np.diff(T)*np.diff(s)))**2
 v=1.5*(x/tanh(x)-1)/x**2
 u=(np.arange(n)+.5)/n
 arho=(1/tanh(x)+1/x-2*(u/tanh(u*x)).mean())/(2*x)
 return ((1-z)*3*mg+3*z*arho)/v
for x in [.01,.25,.5,.75,1,1.5,2,2.5,3,3.5,4,5,6,7,8,9,10,11]:
 print(x, *(round(ratio(x,m,m),5) for m in [4,8,12,16,32]))
for r in [.83,.835,.84,.845,.85]:
 def low(t):
  x=t*sqrt(2+r*t+(t/pi)**2)
  return (x/sinh(x))**1.5*exp(t)/sqrt(1+t/4)
 calc(2.25,lower=low)

