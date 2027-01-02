"""Lower envelope from mean gradients. Simulation diagnostic, not a proof."""
import csv,sys,math
from collections import defaultdict
import numpy as np

rows=defaultdict(list)
for row in csv.DictReader(sys.stdin):
    key=(int(row['loose']),float(row['t']),float(row['price']))
    assert int(row['rep'])==len(rows[key])
    rows[key].append([float(row[k]) for k in ('gap','dt','ds')])
R=1.5/(6**(1/3))
price=sorted({p for _,_,p in rows})
slopes=sorted({t for _,t,_ in rows})
def simplex(vertices):
    # Sum w_i d_i - sum_{i<j} w_i w_j (g_i-g_j)'(x_i-x_j).
    # Compute minimum of this quadratic on all faces.
    x=np.array([[t,p/t] for _,t,p in vertices])
    a=np.array([rows[v] for v in vertices])
    means=a.mean(axis=1)
    d=means[:,0]-R*x[:,0]**(-1/3)-1e-7
    G=means[:,1:]
    h=np.sum((G[:,None]-G[None,:])*(x[:,None]-x[None,:]),axis=-1)
    m=len(d)
    best=(math.inf,None)
    for mask in range(1,2**m):
        ix=[j for j in range(m) if mask&(1<<j)]
        mat=np.ones((len(ix)+1,len(ix)+1))
        mat[:-1,:-1]=h[np.ix_(ix,ix)]
        mat[-1,-1]=0
        try:
            sol=np.linalg.solve(mat,np.r_[d[ix],1])
        except np.linalg.LinAlgError:
            continue
        w=np.zeros(m); w[ix]=sol[:-1]
        if w.min() < -1e-9: continue
        val=d@w-.5*w@h@w
        if val<best[0]: best=(val,w)
    val,w=best
    # Pointwise SE at the empirically worst location, no multiple-testing guarantee.
    sample=w@a[:,:,0]-np.einsum('i,ijk,ik->j',w,a[:,:,1:],x-w@x)
    t,s=w@x
    return val,sample.std(ddof=1)/len(sample)**.5,t,t*s

writer=csv.writer(sys.stdout,lineterminator='\n')
writer.writerow(['loose','t0','t1','price0','price1','half','min_margin','pointwise_se','worst_t','worst_price'])
for p,q in zip(price,price[1:]):
    if (1,1,p) in rows: writer.writerow([1,1,1,p,q,0,*simplex([(1,1,p),(1,1,q)])])
    for t,u in zip(slopes,slopes[1:]):
        v=[(0,t,p),(0,t,q),(0,u,p),(0,u,q)]
        for i,face in enumerate([[0,1,3],[0,2,3]]):
            writer.writerow([0,t,u,p,q,i,*simplex([v[j] for j in face])])
