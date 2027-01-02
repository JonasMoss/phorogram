# 3x^2, linear splines: limit functional J(Q)/C_f for the block rule with the TRUE curvature and block heights.
import numpy as np
C=1.25*3*15**-.2*5/13
for e in range(2,15):
  n=10.**e;B=int(np.ceil(n**(1/7)-1e-9));r=n**.2;L=1+np.log(n);i=np.arange(B)
  F=((i+1)**3-i**3)/B**3;q=np.clip((36/180/(F*B))**.2,1/L,L)
  def J(Q):return (36/720*Q**-4/B+F*Q).sum()/C
  k=np.ceil(r*q/B);K=max(1,round(r*q.mean()));print(e,'B',B,'count',int(k.sum()),'unrounded',round(r*q.mean(),1),'J rounded up',round(J(k*B/r),3),'J no rounding',round(J(q),3))
