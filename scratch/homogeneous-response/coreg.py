import scipy as sp
import scipy.optimize as op
import numpy as np
from math import *
from scipy.special import ndtr
from numpy.polynomial.chebyshev import chebgauss
u,w=chebgauss(30)
x=(u[:,None]+1)/2
y=x.T
def comp(b,a):
 l=1+b*(x+y)
 # sign=+1 if next-prev+a>0 ; probability both positive easy via Owen T
 p=2*ndtr(a/sqrt(2))-1
 corr=1-8*sp.special.owens_t(a/sqrt(2),sqrt(3))
 # full cross with W on gap has common area expectation zero; left cut -s L + ... 
 n=((1+2*(l-1)+2*sqrt(2*b)*np.sqrt(x)*exp(-a*a/4)-pi*b*corr*np.sqrt(x*y))/l).mean()/(1+b)
 c=2*sqrt(2*b/pi)*p*(1-b/(6*(1+b))) # verify all lengths: l for min drop L correlated L vs length
 B=(l**3).mean()/(12*(1+b))
 return n,c,B
def score(d,b,a,p=0):
 n,c,B=comp(b,a)
 return (n-p/(1+b))/d+c*sqrt(d)-B*d*d
for d in np.arange(.5,1.61,.1):
 r=op.minimize(lambda v:-score(d,*v),[.35,.8],bounds=[(.01,2),(0,8)])
 print(d,r.x,-r.fun,comp(*r.x))
