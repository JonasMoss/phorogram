import numpy as np
from scipy.special import ndtr
from scipy.optimize import minimize
from scipy.stats import norm
from numpy.polynomial.legendre import leggauss
u,w=leggauss(256);u=(u+1)/2;w=w/2
a_p,w_p=leggauss(128);a_p*=8;w_p*=8*np.exp(-a_p**2/2)/np.sqrt(2*np.pi)
phi=lambda x: np.exp(-x**2/2)/np.sqrt(2*np.pi)
sinc=lambda x: np.sinc(x/np.pi)
pi=np.pi
def f(p,d=2.56,show=False):
 rho,*coeff=p;t=d**1.5
 x=rho*pi*u/2;w1=rho*w
 a=sum(v*u**(2*i) for i,v in enumerate(coeff))
 T=np.sum(a*w1*sinc(x)**2)
 H=np.sum((2*a-a*a)*w1*sinc(x)**2)
 k=2*np.sum(w1*a*(sinc(2*x)*2-sinc(x)**2))
 c=.55*pi*rho*rho/2*2*np.sum(w*u*a)
 U=np.sum(w1*a*a*sinc(x)**2*((1-sinc(2*x))/(x*sinc(x)**2))**2/4)
 J=np.sum(w1*a*a*sinc(x)**2*((x/np.tan(x))**2-(1+2*x/np.tan(2*x))/2))
 F=np.sum(w1*4*a*a*np.sin(x)**2)
 A=2*T-k+J*a_p**2
 low=(t/6-np.sqrt(A/6))/np.sqrt(U)
 hi=(t/6+np.sqrt(A/6))/np.sqrt(U)
 P=ndtr(-low)-ndtr(-hi)
 cost=w_p@((A-t*t/6-6*U)*P+2*t*np.sqrt(U)*(phi(low)-phi(hi))-6*U*(low*phi(low)-hi*phi(hi)))
 z=(t-2*c**.5)/F**.5
 extra=k/c**.5*F**.5*(phi(z)-z*ndtr(-z))
 risk=(t*t/12+H-cost-extra)/d
 if show: print(p, 'H',H,'k',k,'c',c,'U',U,'J',J,'F',F,'cost',cost,'extra',extra,'risk',risk)
 return -risk
if __name__=='__main__':
 f([.99,.94,0,-.64],show=True)
 for n in [4,5,6,8]:
  x0=np.array([.99,.94,0,-.64]+[0.]*(n-4))
  opt=minimize(f,x0,bounds=[(.9,.9999999),(.5,1)]+[(None,None)]*(n-2),constraints=[{'type':'ineq','fun':lambda p:sum(p[1:])},{'type':'ineq','fun':lambda p:-sum(i*p[i+1]*u**(2*i-1) for i in range(1,n-1))}],method='SLSQP',options={'ftol':1e-11,'maxiter':300})
  f(opt.x,show=True)
