"""Fixed validation mesh: lists in (t, price), triangles in (t, price/t)."""
from pathlib import Path
from fractions import Fraction as F
import itertools
def mesh(name):
    if name=='small':
        ts=[1]; ps=[0,.4,.8,1.2,1.6,2,2.6,3.5,5,7,10,13.4]
    elif name=='outer':
        ts=[1,1.25,1.45,1.6,2.5,2.75,3.1,3.6,4.3];ps=[0,.34,.68,1.02]
    elif name=='belt':
        ts=[1,1.25,1.45,1.6,1.85,2.05,2.25,2.5,2.8,3.2,3.7,4.3];ps=[.99,1.4,1.9,2.6,3.5]
    elif name=='high':
        ts=[1,1.25,1.6,2,2.5,3.2,4.3];ps=[3.35,4.5,6,8,10.5,13.4]
    elif name=='tip':
        ts=[1];ps=[13.4,16]
    elif name=='top':
        ts=[1,1.4,2,2.8,3.6,4.3];ps=[12.6,16]
    elif name=='right':
        ts=[4.3,4.9,5.65];ps=[0,1.5,3.5,6.5,10,13.4,16]
    else:raise ValueError(name)
    nodes=[(F(str(t)),F(str(p)),F(str(round((p*p/t)**(1/3),5)))) for p in ps for t in ts]
    faces=[]
    for j in range(len(ps)-1):
        if len(ts)==1:faces.append((j,j+1))
        for i in range(len(ts)-1):
            if name=='outer' and ts[i]==1.6:continue
            a=j*len(ts)+i;b=a+len(ts)
            faces.extend([(a,a+1,b+1),(a,b,b+1)])
    return nodes,faces
names=['small','outer','belt','high','tip','top','right']
if __name__=='__main__':
    for name in names:
        nodes,faces=mesh(name)
        Path('global-'+name+'.in').write_text(''.join(' '.join(str(float(v)) for v in row)+'\n' for row in nodes))
        print(name,len(nodes),len(faces))
