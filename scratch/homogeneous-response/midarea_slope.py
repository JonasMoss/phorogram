from math import *
def Phi(y):return (.5+.5*erf(y/sqrt(2)))
def T(K,q,tau=.08,m=100,bound=False):
 a=4*q
 U=1.5*q
 tail=exp(-a*K+q**3/2+tau*a*a/2)*2*Phi(a*sqrt(tau))
 I=K/a+2/a**2; J=K*I+K/a**2+4/a**3
 T=tail*I
 for i in range(m):
  u=U*(i+.5)/m
  l=2*q+4*u/3; r=2*q-4*u/3
  vals=4*Phi(l*sqrt(tau))*Phi(r*sqrt(tau)) if not bound else 4*min(1,.5+.4*2*q*sqrt(tau))**2
  T+=U/m*exp(-a*K+2*q**3+4*tau*q*q-(2*q/3-16*tau/9)*u*u)*vals*(4*J/3+I*2*u*(q-u/3)/3)
 h=(K-U*tau)/tau
 T+=4*exp(-(K-U*tau)**2/(2*tau))*(K/h+2/h**2)
 return T*4/tau/1.12
for k in [2.7,2.8,2.9,3,3.1,3.2]:
 for b in [False,True]:
  V=min((T(k,i/40,j/100,50,b), i/40,j/100) for i in range(40,63) for j in range(4,16))
  print(k,b,V)
