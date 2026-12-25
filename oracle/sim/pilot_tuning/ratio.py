import sys
from lib import *
# interpolated minimisers in log2 h for the kernels: best loss, ISE, slope, q2. ratio to ISE optimum
import os
from ana_names import NMS
def amin(y,x):
    k=int(np.argmin(y));
    if k in(0,len(y)-1): return np.nan
    a,b,c=y[k-1],y[k],y[k+1];return x[k]+.5*(a-c)/(a-2*b+c)*(x[k+1]-x[k])
for f in (0,1):
  for n in ('1e2','1e3','1e4','1e5'):
    out=[]
    for t,S in [s.split('_') for s in sys.argv[1].split(',')]:
      for d,nm in enumerate(NMS[S]):
        if nm in('jump','step','tent','laplace','kink2') : continue
        p=f'out/{t}_{S}_{n}_{d}.bin'
        if not os.path.exists(p): continue
        z=load(p);m=np.where(z['fam']==f)[0];x=np.log2(z['t'][m]);g={c:amin(z[c][:,m].mean(0),x) for c in('ise','slope','q2','loss')}
        if any(np.isnan(v) for v in g.values()): continue
        out.append([g[c]-g['ise'] for c in('slope','q2','loss')])
    out=np.array(out);
    if len(out): print(FAM[f],n,len(out),'geo.mean of h_slope/h_ISE, h_Q2/h_ISE, h_best/h_ISE',np.round(2**out.mean(0),2),'se log2',np.round(out.std(0)/np.sqrt(len(out)),2),'theory n^(2/35)',round(float(n)**(2/35),2))
