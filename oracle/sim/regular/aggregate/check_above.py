from above import sample, families
from regular import select
from original.regular import select as old
import csv,numpy as np
seen=set()
for r in csv.DictReader(open('above.csv')):
    name=r['density']
    changed=r['new_m']!=r['original_m']
    if (name,changed) in seen:continue
    seen.add((name,changed))
    n=int(r['n'])
    X,F,f2=sample(np.random.default_rng(int(r['seed'])),name,n,int(r['batch']))
    x=X[int(r['id'])]
    for label,fn in [('new',select),('original',old)]:
        m=fn(x)
        assert m==int(r[label+'_m'])
        counts,e=np.histogram(x,bins=m,range=(0,1))
        p=np.diff(F(e))
        assert abs(f2-m*p@p+m*np.sum((counts/n-p)**2)-float(r[label+'_loss']))<1e-10
assert len(set(k[0] for k in seen))==20
print('Above-cutoff decisions and losses verified:',2*len(seen))
