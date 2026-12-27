import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import airy
from math import comb,factorial
c=2**(-1/3)
a=.5;h=(4*a/3)**3
def calc(t,lo,ng=64,nc=24,R=.7):
 x,w=leggauss(ng)
 x=(x+1)*(9-lo)/2+lo;w=w*(9-lo)/2
 s=np.exp(2j*np.pi*np.arange(nc)/nc)
 z=1j*t+R*s
 ff=airy(c*(z[None,:]+2*x[:,None]))[0]/airy(c*z)[0][None,:]
 D=np.array([np.mean(ff*s**(-k),1)*factorial(k)/R**k for k in range(5)])
 m=np.array([-2*np.dot(w,sum(comb(k,i)*D[i]*D[i+1]*x**(k-i) for i in range(k+1))) for k in range(4)])
 return m/airy(c*1j*t)[0]**2
for lo in [0,a]:
 for n,stop in [(52,12),(80,18)]:
  u,w=leggauss(n)
  m=sum(wt*calc((t+1)*stop/2,lo) for t,wt in zip(u,w)).real*stop/2*(2**(8/3))/2/np.pi
  print(lo,n,stop,'moments',m,'tail',m[3]-h*m[0],'total',h+2*(m[3]-h*m[0]))
for t in [0,.5,1,2,4]:
 m=calc(t,a)
 print('transform',t,(m[3]-h*m[0])*airy(c*1j*t)[0]**2)
