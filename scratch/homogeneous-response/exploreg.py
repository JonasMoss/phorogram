import numpy as np
from collections import Counter
from fractions import Fraction as Q
from math import sqrt
z=np.arange(1,441)/8
l1=(2*z/np.pi)**.5*np.exp(-z/2)/(1+z)
def block(spans):
 pairs=Counter(Q(len(x&y)**2,len(x)*len(y)) for i,x in enumerate(spans) for y in spans[:i])
 ans=len(spans)*l1
 for rho2,num in pairs.items():
    for r in [sqrt(rho2),-sqrt(rho2)]:
        ans-=num*(1+r)**2*np.exp(-z/(1+r))/(np.pi*z*sqrt(1-rho2))
 return ans
opts=[]
for step in [1,2,3,4,5]:
 for j in range(step,13):
    spans=[set(range(i,i+j0)) for j0 in range(step,j+1) for i in range(31-j0)]
    opts.append((step,j,block(spans)))
for step in [1,2,3,4,5]:
 sub=[x for x in opts if x[0]==step]
 for k in [0,1]:
    q= np.maximum.reduce([x[2] for x in sub] if k else [sub[1][2]])
    q=np.maximum.accumulate(q[::-1])[::-1]
    print('step',step,k)
    for d in [.0002,.00025,.0003,.0004,.0005,.001,.002,.005,.01,.05]:
        M=int((2.3*step/d)/30)-25
        H=(1-np.exp(-M*q)).sum()/8
        print(d,M,round(H,4),end='; ')
    print()
