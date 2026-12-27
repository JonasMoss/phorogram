from math import *
def T(K,q,tau=.08,d=1.12):
 a=4*q
 U=1.5*q
 tail=2*exp(-a*K+q**3/2+tau*a*a/2)
 I=K/a+2/a**2; J=K*I+K/a**2+4/a**3
 T=tail*I
 g=2*q/3-16*tau/9
 vals=4*min(1,.5+.4*2*q*sqrt(tau))**2
 T+=exp(-a*K+2*q**3+4*tau*q*q)*vals*(4*J/3*sqrt(pi/g)/2+I*q/(3*g))
 h=(K-U*tau)/tau
 T+=4*exp(-(K-U*tau)**2/(2*tau))*(K/h+2/h**2)
 return T*4/tau/d
for k in [2.7,2.8,2.9,3,3.1,3.2]:
 q=round(1.4+.25*(k-3),3)
 print(k,T(k,q,.07),T(k,q,.07,1))
