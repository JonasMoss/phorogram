import numpy as np
from bridge import *
W=np.array([[[float(k/S**3) for k in a[-1]] for a in row] for row in actions])
a,b,f,c,h,q=np.moveaxis(np.array([[[float(k.lo/S) for k in a[:-1]] for a in row] for row in actions]),2,0)
pr=np.array([p/S for z,p in za])
y=np.linspace(-5,5,81)
def value(d,p,V,info=False):
 t=d**1.5
 pol=((a-.5)*y[:,None,None]**2+(b+t*h)*y[:,None,None]+f+t*c-t*t*q-h*(V*d)-p)
 w=np.zeros(81)
 for _ in range(14):
  nw=np.max(pol+W@w,axis=2)@pr
  growth=nw-w
  w=nw-nw[40]
 if info:print(min(growth),max(growth),w.min(),w.max(),(np.diff(w)*8)[[0,-1]])
 return growth.min()
for p in [6,7,8,9,9.75]:
 print(p)
 for d in [2.,2.25,2.4,2.5,2.57,2.65,2.7,2.75,2.8,2.845,2.9,3.]:
  print(d,round(value(d,p,1.824-.352*p)/(1.45*d),4))
value(2.57,9,1.824-.352*9,True)
