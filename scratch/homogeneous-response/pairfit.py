import numpy as np
from scipy.special import ndtr
from scipy.optimize import minimize_scalar
from math import *
def M(x): return np.exp(-x*x/2)/sqrt(2*pi)+x*ndtr(x)
def j(x,t=.4):
 return np.maximum(0,2/sqrt(t)*(M(x*sqrt(t))-np.exp(4*t*t*(x+2*t))*M(-(x+4*t)*sqrt(t))))
def js(x):
 return np.maximum.reduce([j(x,t) for t in [.2,.3,.4,.5,.6,.7,.8,.9,1,1.1,1.2,1.3,1.4,1.6]])
x=np.arange(-4,4,.02)
for q in [-1,-.7,-.5,-.25,0,.25,.5,.75,1,1.5]:
 print(q,.01*sum(js(x+q/2)*js(-x+q/2)),.01*sum(js(x+q/2)*js(-x+q/2)*np.exp(-x**2/2)),.01*sum(j(x+q/2)*j(-x+q/2)))
for y in np.arange(-2,2.1,.25):print(y,js(y),j(y))
