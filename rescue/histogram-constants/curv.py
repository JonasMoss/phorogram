from integrate import *
def gain(t):
 u=t/sqrt(8)
 d=t*t*(u/tanh(u)+t/2)
 p=t*sqrt(t)*(1+t)
 w=(p*p/2)**(1/3)
 x=2.3381074*w
 y=d/p**2
 # cumulants of -pA+p^2/(2d) 
 k1=1+1/(2*y)-2*x/3
 k2=-1+2*x/9
 k3=2-8*x/27
 k4=-6+56*x/81
 return y*(k1**2+k2)-y*y/2*(k1**4+6*k1**2*k2+4*k1*k3+3*k2**2+k4)
def low(t):
 x=t*sqrt(2+.85*t+(t/pi)**2)
 return (x/sinh(x))**1.5*exp(t)/sqrt(1+t/4)
for t in (1.5,2,2.25,2.5,3,3.5,4,5,6,7,8):
 print(t,gain(t))
for m in [2,2.125,2.25,2.375,2.5]:
 calc(m,low,lambda t:upper(t)*(1-gain(t)))

