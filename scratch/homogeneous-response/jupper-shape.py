import numpy as np, scipy.integrate as it, scipy.optimize as op
from math import pi,sqrt,exp,erf
d=2.539
p,c,r,eta,zet,mu,rho,q,h,ez,j=.90,4.115,2.143,.803,-.136,.604,.99,2.505,4.08,.375,.8
t=d**1.5
b=lambda x:np.sinc(x/2)
B=lambda x:b(x)**2
M=lambda x:1/b(x)
def quad(f):return it.quad(f,0,rho,epsabs=3e-13,epsrel=4e-13)[0]
s0=sqrt(B(j)*(1+M(2*j))/2-1)
R=lambda x:(b(x)*b(j)*(M(x+j)+M(x-j))/2-1)/s0
D=lambda x:(2*np.sin(x*pi/2))**2
a=lambda x:eta-zet*(x/rho)**2-mu*(x/rho)**6
V=quad(lambda x:.5*B(x)*(M(2*x)-1)*D(x)*a(x)**2)
S=quad(lambda x:D(x)*a(x)**2*(1-ez*R(x))**2/(1+ez**2))
Q=quad(lambda x:B(x)*D(x)*a(x)**2)
C0=c/sqrt(1+ez**2)
pdf=lambda x:exp(-x*x/2)/sqrt(2*pi)
def ncond(z):
 m=sqrt(r*r+V*z*z)
 return it.quad(lambda y:pdf(y)*(m*m-(C0+sqrt(S)*y)**2),(-m-C0)/sqrt(S),(m-C0)/sqrt(S),epsabs=1e-12,epsrel=1e-12)[0]
C=it.quad(lambda z:pdf(z)*ncond(z),-12,12,epsabs=1e-12,epsrel=1e-12)[0]
def U(l,k):
 L=max(l,k);w=min(l,k);m=max(0,1+w-L)
 return 1/L-w/(3*L*L)-(w/6-1/30-m**5/60)/(L*w)**2
def g(l,k):
 L=max(l,k);w=min(l,k);m=max(0,1+w-L)
 return 2*(w-1/3-m**3/6)/(L*w)**2
def weighted(f):return p*f(1)+(1-p)*f(2)
A=weighted(lambda l:weighted(lambda k:U(l,k)))
G=weighted(lambda l:weighted(lambda k:g(l,k)))
T=it.quad(lambda z:pdf(z)*(q-t-sqrt(G)*z)**2,-14,(q-t)/sqrt(G),epsabs=1e-14,epsrel=1e-13)[0]/(2*h)
print('t,V,S,Q,C0,C,A,G,T', t,V,S,Q,C0,C,A,G,T)
def risk(l):
 tr=2*quad(lambda x:a(x)*D(x)*B(l*x))
 b=2*weighted(lambda k:U(l,k))-A
 z=q*q*(l-1)**3/(12*l*(1+h*(l-1)**2/5))
 return (t*t/12+b+z-T+(tr-Q-(t-c)**2+r*r*(1-1/l)-C)/6)/d
for l in [1,1.01,1.1,1.2,1.25,1.4,1.5,1.6,2,3,4,6,10,25]:
 print(l,risk(l))
print('min',op.minimize_scalar(risk,method='bounded',bounds=[1.1,3]))
