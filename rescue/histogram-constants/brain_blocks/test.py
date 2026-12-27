from scipy.special import ai_zeros, airy
import numpy as np
from scipy.integrate import quad
a=ai_zeros(3000)
lamb=-2**(1/3)*a[0]
def E(l):
 d,d1,d2,d3=[np.sum((-lamb)**j*4*np.exp(-lamb*l)) for j in range(4)]
 return (-d2/5-2*l*d3/35+3*l*d/28+l*l*d1/6+l**3*d2/15-l**5*d1/30+l**7*d/140)/(l*d),d
for l in [0.025,0.05,0.1,.125,.25,.5,1,1.25,1.5,2,2.5,3,4]:print(l,E(l)[0], 'base',.235*l**1.5)
import sys
sys.path.append('..')
import hlaw
from scipy.interpolate import CubicSpline
for K in (1,2,0):
 hlaw.h=CubicSpline(np.arange(-8,12.01,.1),[hlaw.H(p,K) for p in np.arange(-8,12.01,.1)])
 print(K, quad(lambda l:hlaw.p(l)*E(l)[0],.05,5,epsabs=1e-7)[0],quad(hlaw.p,.05,5)[0])
