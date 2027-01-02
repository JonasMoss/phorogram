"""Independent lattice check of chord arithmetic, not of expectation signs."""
if not __debug__:
    raise RuntimeError("assertions required")

import sys, csv
import numpy as np
from fractional import cells,load,R,correction,two_edge
rows=load(sys.argv[1])
N=100
b=np.array([(i,j,N-i-j) for i in range(N+1) for j in range(N+1-i)])/N
for path,bound in [('fractional.csv',correction),('fractional-two.csv',two_edge)]:
    count=0
    with open(path) as f:
        for (key,face,qs),r in zip(cells(rows),csv.DictReader(f),strict=True):
            assert tuple(float(r[c]) for c in ('t0','t1','price0','price1','half'))==key
            x=np.array([(t,p/t) for t,p in face])
            for q,c in zip(qs,['fixed1','fixed085','fixed08','fixed075','fixed07']):
                a=np.stack([rows[t,p,q] for t,p in face],axis=1)
                d=a[:,:,0]-[bound(t,q)+1e-7+q*R*t**(-1/3) for t,p in face]
                def tangent(w):
                    return (w@d.mean(0)+np.sum(w[:,:,None]*(w@x)[:,None,:]*a[:,:,1:].mean(0),axis=(1,2))
                            -w@(x*a[:,:,1:].mean(0)).sum(1))/q
                tab=float(r[c])
                assert -1e-9<=min(tangent(b))-tab<1e-5
                if q==float(r['selected_q']):
                    t=float(r['worst_t'])
                    w=np.linalg.solve(np.vstack([x.T,np.ones(3)]),[t,float(r['worst_price'])/t,1])
                    assert min(w)>-1e-8 and abs(tangent(w[None,:])[0]-tab)<1e-9
                    assert abs(tab-float(r['selected']))<1e-10
            count+=1
    assert count==60
    print(path,'checked 300 minima and 60 selected locations')
