"""How much a finer grid of cuts lowers the reference 101, on the samples of the comparison. By an AI agent.    python3 reference_grid.py ramp-s18 1e4 20

Prints Q of rule 18, of its cuts moved to the grid of 101, and of 101 on grids with 0.5, 1, 2, 4 and 8 times the points."""
import sys
import lib, bench, numpy as np
from run import seed
from lib import fit
from curves import grid
from tags import Table
id,n,N=sys.argv[1],int(float(sys.argv[2])),int(sys.argv[3]); m=bench.density(id); f2=bench.numbers(id)['f2']; t=Table(m); T=np.cumsum(np.where(np.isfinite(t.w*t.theta),t.w*t.theta,0))*n**(1/3); M0=int(np.clip(64/.6*T[-1],4000,200000))
tab=[]
for k in (.5,1,2,4,8): x=grid(m,t,int(M0*k)); tab.append((x,m.cdf(x),np.interp(x,t.x,T)))
L=[]
for i in range(N):
    x=np.sort(m.sample(n,seed(m,n,i))); e,h=fit(18,x,m.domain); r=[m.loss(e,h,f2)]
    # rule 18's own cuts snapped to the reference grid: may not beat the minimum there, if the search is exact
    g=tab[1][0]; s=np.unique(np.r_[g[0],g[np.clip(np.searchsorted(g,e[1:-1]),0,len(g)-1)],g[-1]]); c=np.searchsorted(x,s); c[0]=0; c[-1]=n; r.append(m.loss(s,np.diff(c)/n/np.diff(s),f2))
    for q in tab: r.append(m.loss(*fit(101,x,m.domain,table=q),f2))
    L.append(r)
L=np.array(L)*1/bench.curve(id,'V')[round(2*np.log10(n)-4)]
print(id,n,'grid',M0,'nat.len',round(T[-1],1),'Q: rule18 %.4f, snapped %.4f | 101 at grid x.5,1,2,4,8:'%tuple(L[:,:2].mean(0)),L[:,2:].mean(0).round(4),'snapped beats 101 on its own grid in',int((L[:,1]<L[:,3]*(1-1e-9)).sum()),'of',N,flush=True)
