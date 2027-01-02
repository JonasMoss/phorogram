"""Independent arithmetic checks. No claim of rigorous Monte Carlo integration."""
from math import exp, sqrt, pi
import csv
import numpy as np
from pathlib import Path

s=.56
assert 3.16**2/12>.83>1.5/6**(1/3)
assert .83+1/s+s*sqrt(12*.83)-2*.83-40/sqrt(12*.83)<-9.9
assert 6*s/sqrt(12*.83)-2+240/(12*.83)**1.5>0
assert .83+1/.7+1.5*.7**2<2.994
assert 2*sqrt(44)/45*exp(-22)/sqrt(2*pi)>3.28e-11
assert (1-exp(-3.28))*44>42
assert 7-3.05-40/3>2.994-40/3.16
K=14; h=1/64
assert 8/h*exp(10-K**3/70)/(1-exp(-3*K**2*h/70))<1e-7
assert (1-(h/K)**2)/64-h/(K*16)>1/70
for length in np.linspace(.001,16,2000):
    ell=np.floor(length/h)*h
    f=(length-ell)/h
    assert (1-f)*ell**3+f*(ell+h)**3-length**3<=length*h*h+1e-10

def check(source,summary):
    rows={}
    with open(source) as f:
        for row in csv.DictReader(f):
            k=(int(row['loose']),float(row['t']),float(row['price']))
            rows.setdefault(k,[]).append([float(row[j]) for j in ['gap','dt','ds']])
    vals={k:np.mean(v,axis=0) for k,v in rows.items()}
    with open(summary) as f:
        parts=list(csv.DictReader(f))
    assert len(parts)==(462 if summary=='cells.csv' else 60)
    for row in parts:
        t,u,p,q=[float(row[k]) for k in ('t0','t1','price0','price1')]
        if int(row['loose']): verts=[(1,1,p),(1,1,q)]
        else: verts=[(0,t,p),(0,t,q) if not int(row['half']) else (0,u,p),(0,u,q)]
        x=np.array([(a,b/a) for _,a,b in verts])
        a=np.array([vals[v] for v in verts])
        def eval_at(w):
            return w@(a[:,0]-1.5/(6*x[:,0])**(1/3)-1e-7+np.sum(a[:,1:]*(w@x-x),axis=1))
        # Re-evaluate at reported point, and test independently on barycentric lattice.
        t=float(row['worst_t']); s=float(row['worst_price'])/t
        w=np.linalg.lstsq(np.vstack([x.T,np.ones(len(x))]),[t,s,1],rcond=None)[0]
        val=float(row['min_margin'])
        assert abs(eval_at(w)-val)<1e-8 and min(w)>-1e-8
        for i in range(11):
            for j in range(11-i if len(x)==3 else 1):
                w=np.array([i,10-i-j]+([j] if len(x)==3 else []))/10
                assert eval_at(w)>=val-1e-9
    print(summary,len(parts),'cells. Smallest margin:',min(float(r['min_margin']) for r in parts))

if __name__=='__main__':
    check('/tmp/cover.csv','cells.csv')
    check('/tmp/focus.csv','focus.csv')
