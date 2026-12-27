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
for p in [8.4,8,7.7]:
 val=1.824-.352*p
 value(2.85,p,val,True)
 try:
  print(bellman_bound(actions,I(Q('2.85')**3).sqrt(),I(Q(str(p))),I(Q(str(val))*Q('2.85'))))
 except AssertionError as e: print("assertion")
