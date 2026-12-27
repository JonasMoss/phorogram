from scipy.integrate import quad
from scipy.optimize import minimize_scalar
from scipy.special import ai_zeros
from math import *
import numpy as np
a=-ai_zeros(500)[0]/2**(1/3)
def psi(s):
 return sqrt(2*pi)*s*np.exp(-a*s**(2/3)).sum()
def F(t,k=1):
 d=(2-k)*t*t+k/2*t**3
 q=minimize_scalar(lambda q:q*q/4/d+log(psi(q)),bounds=(1e-2,1000),method='bounded')
 return exp(min(q.fun,0)+t)/sqrt(1+k*t/4)
def energy(k):
 return quad(lambda w:(1-w*w/sqrt((k-w*w)**2+4*w*w))**2/pi,0,inf)[0]
if __name__=='__main__':
 for k in [.5,1,1.2,1.45,1.8,2]:
  b=quad(lambda t:t**1.5*F(t,k)/(12*pi),1e-2,15)[0]
  q=energy(k)
  print(k,b,q,3*(b*q*q/4)**(1/3))
