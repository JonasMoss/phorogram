import math
import numpy as np
from scipy.special import ndtr
from functools import cache
from math import comb
def split(b,c,r):
    e=np.exp(-.5*c*c)
    I=[c*e,e,np.sqrt(2*np.pi)*ndtr(-c)]
    for j in range(3,4*r+12): I.append((I[-2]-c*I[-1])/(j-2))
    @cache
    def J(j,p):
        return c**p*I[j+1]+(p*J(j+1,p-1) if p else 0)
    @cache
    def H(n):
        if n==0:return {0:1}
        res={}
        for m,v in H(n-1).items():
            res[m+1]=res.get(m+1,0)+v
            if m:res[m+2]=res.get(m+2,0)+m*v
        return res
    @cache
    def E(i,j,h):
        res=0
        for l,x in H(i).items():
            p=2*i-l
            for m,y in H(j).items():
                q=2*j-m
                for f in range(p+1):
                  for g in range(q+1):
                    res+=x*y*comb(p,f)*comb(q,g)*(b**(p-f))*(-b)**(q-g)*J(l+m,h+f+g)/2**(p+q)
        return -np.diff(res,axis=-1)/np.exp(-b*b/2)
    cells=[]
    for i in range(r+1):
        j=r-i
        cells.append(comb(r,i)*np.stack([E(i,j,0),E(i,j,1),E(i,j,2),E(i+1,j,0),E(i+1,j,1),E(i+2,j,0)]))
    return np.concatenate(cells,axis=-1)
