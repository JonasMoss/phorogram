import numpy as np
from scipy.special import ndtr,erfcx
from scipy.integrate import quad
def j(x):
 g=[]
 for s in [.6,.8,1,1.2]:
  v=x*s;q=(x+4*s*s)*s
  g.append((x+2*s*s>0)*2*(x*ndtr(v)+(x+4*s*s)*np.exp(-v*v/2)*.5*erfcx(q/np.sqrt(2))))
 return np.max(g,axis=0)
x=np.linspace(0,4,401)
def weight(l):
 return np.trapezoid(j(l/2+x)*j(l/2-x)*np.exp(-l*x*x/2),x)/np.sqrt(2*np.pi*l)*np.exp(-l**3/24 - np.sqrt(np.pi/8)*l**1.5)
def extra(l,d):
 a=(l-2*d)/2
 if a<=0:return 0
 q=l-a+4*np.sqrt(2/np.pi)*np.sqrt((l-a)/l/a)
 return np.sqrt(a*np.pi)/2 * erfcx(q*np.sqrt(a)/2)
for d in [.8,1,1.09,1.1,1.12,1.13,1.15,1.2,1.3,1.4,1.5]:
 print(d,2*d*quad(lambda l:weight(l)*extra(l,d),2*d,6)[0],quad(lambda l:weight(l),2*d,6)[0])
def weightnew(l):
 dt=.02
 mat = []
 for t in np.arange(0,3+dt,dt):
  mat.append(np.trapezoid(j(l/2+x-t)*j(l/2-x-t)*np.exp(-l*x*x/2),x)/np.sqrt(2*np.pi*l)*np.exp(-l**3/24 - np.sqrt(np.pi/8)*l**1.5))
 return np.trapezoid(mat,dx=dt)
for d in [1.1,1.6,1.9]:
 zz = np.linspace(0,d,200)[1:]
 print(d, .5*np.trapezoid([weightnew(z)*z*(d-z) for z in zz],zz))
