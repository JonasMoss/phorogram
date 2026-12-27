import numpy as np
from scipy.integrate import quad
from scipy.stats import invgauss
from scipy.special import ndtr
def prob(x):
 def f(h):
    d=x*np.sqrt(1-h*h)*h
    c=h*h/(1-h*h)
    # conditional Y=Q/D ~ IG(1,D)
    # E(Y-c)+=PhiBar(s1)(1-c)+exp(2d)PhiBar(s2)(1+c)
    s1=np.sqrt(d/c)*(c-1);s2=np.sqrt(d/c)*(c+1)
    wt=ndtr(-s1)*(1-c)+np.exp(2*d)*ndtr(-s2)*(1+c)
    return 4*d*d*np.exp(-2*d)*wt/h
 return quad(f,0,1)[0]
for x in np.linspace(.3,3.,10):print(x,prob(x))
for y in [1,1.2,1.4,1.5,1.6,1.7,1.8,2]:
 m=y*y-4*quad(lambda x:x*prob(x),0,y)[0]
 print(y,m,(10.5-m)/5,.11511*(121/56/((10.5-m)/5))**(1/3))
