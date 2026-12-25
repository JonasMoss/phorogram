# uniform density: the least cost is that of one bin, and the greatest count has a knot at each
# place k/N that has exactly k observations to its left
import numpy as np
def run(n,R,seed):
    g=np.random.default_rng(seed); A=[];C3=[];C7=[];alt=[]
    for _ in range(R):
        N=g.poisson(n); x=np.sort(g.random(N)); k=np.arange(1,N)
        cr=k[(x[:-1]<k/N)&(k/N<x[1:])]; first=x[np.r_[0,cr]]
        A.append(len(first)); C3.append(np.bincount((first*8).astype(int),minlength=8)); C7.append(np.bincount((first*128).astype(int),minlength=128))
        alt.append(((first*32).astype(int)%2).sum())
    v=lambda a:np.var(np.array(a,float),axis=0,ddof=1)
    return np.mean(A),v(A)/n,v(C3).max()/(n/8),v(C7).max()/(n/128),v(alt)/(n/2)
print(run(400,20000,1)); print(np.sqrt(np.pi*200),2-np.pi/2)
print(run(300,20000,2)); print(np.mean([run(300,100,s) for s in range(100)],axis=0))
