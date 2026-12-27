from integrate import *
def imp(t,m=8,k=1):
 z=1-8/(3*pi)
 x=t*sqrt(2+(1-z)*t+(t/pi)**2)
 if x<.1:return lower(t)
 # Kxx(s)=[cosh(x)-cosh(x*(2s-1))]/(2x*sinh(x))
 mean=(1/tanh(x)-1/x)/(2*x)
 a=3*(1-2*tanh(x/2)/x)/x**2
 # integrate K diag
 s=np.arange(m+1)/m
 Integr=(s/tanh(x)-sinh(x*(2*s-1))/(2*x*sinh(x)))/(2*x)
 mg=(sqrt(np.diff(Integr)*m).mean())**2
 # integrate K(s,u)*exp(-x|s-u|)
 # exact int: int_0^1 e^(x r-x) [r cosh(xr)-sinh(xr)/x]/(x sinh x) dr
 # =exp(-x)/(2x sinh x)*int_0^1 (r-1/x) e^(2xr)+r+1/x; =exp(-x)/(2x sinh x)*[(1/(2x)-3/(4x^2))exp(2x)+3/(4x^2)+1/2+1/x]
 arho= ((2*x-3)*exp(2*x)+3+2*x*x+4*x)/(4*x**3*(exp(2*x)-1))
 gain=3*(1-z)*(mean-mg)
 if k>0:gain+=z*(a-3*arho)
 return lower(t)*exp(gain*t**3/2)
def u(t):
 u=t/sqrt(8)
 d=t*t*(u/tanh(u)+t/2)
 q=1.45*d**.75
 w=(q*q/2)**(1/3)
 airy = exp(t+q*q/(4*d)-2338*w/1000)*(1+3*exp(-1562*w/1000))
 return sqrt(2*pi)*q*airy/sqrt(1+t/4)
for m in [4,8,16,32]:
 for k in [0,1]:
  calc(2.25,lower=lambda t:imp(t,m,k))
  calc(2.25,lower=lambda t:imp(t,m,k),upper=u)

