"""Summarize paired reductions as fractions of the mean greedy-to-grid-optimum gap."""
from pathlib import Path
import sys
import pandas as pd

names='name size rep target bins greedy delete add pair four eight optimum'.split()
rows=[]
for name in ('brownian','linear','beta','cusp','wave'):
    raw=pd.read_csv(Path(sys.argv[1])/f'b_{name}.csv',names=names)
    for (size,target),g in raw.groupby(['size','target']):
        n=len(g)
        assert n==({32:500,64:500,128:300,256:100}[size] if name=='brownian' else 150)
        assert g.rep.nunique()==n and g.notna().all().all()
        denom=g.greedy-g.optimum
        scale=32 if name=='brownian' else 1
        result=dict(name=name,size=size,target=target,reps=n,bins=g.bins.mean(),
                    greedy=g.greedy.mean()/scale,optimal=g.optimum.mean()/scale,
                    add_events=((g.greedy-g['add'])/scale>1e-10).sum())
        for method in ('delete','add','pair','four','eight'):
            gain=g.greedy-g[method]
            r=gain.mean()/denom.mean()
            result[method]=r
            result[method+'_se']=(gain-r*denom).sem()/denom.mean()
        rows.append(result)
pd.DataFrame(rows).to_csv(sys.stdout,index=False,float_format='%.8g')
