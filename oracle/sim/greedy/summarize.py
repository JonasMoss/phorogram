"""Usage: python summarize.py /tmp  (see README)."""
import sys
from pathlib import Path
import numpy as np
import pandas as pd

folder=Path(sys.argv[1])
def ratio(x,y):
    # Paired delta-method SE for a ratio of means
    r=x.mean()/y.mean()
    return r,(x-r*y).sem()/y.mean()

a=[]
for n in (1000,10000,100000,1000000):
    d=pd.read_csv(folder/f'a{n}.csv')
    assert not d.duplicated(['rep','rule']).any()
    d=d.sort_values(['rep','rule'])
    L=d.pivot(index='rep',columns='rule',values='loss')
    assert L.notna().all().all()
    assert (L.stop+1e-9>=L.split).all()
    assert (L.grid8+1e-9>=L.grid8_move).all()
    assert (L.grid8_move+1e-9>=L.grid8_move_split).all()
    for rule,g in d.groupby('rule'):
        z=g.mean(numeric_only=True)
        r,se=ratio(L[rule],L.split)
        k=g['count']/(n**(2/3)*.75*(1.5**(4/3)-.5**(4/3)))
        a.append([n,rule,len(g),z['count'],k.mean(),k.sem(),z.one/z['count'],z.small/z['count'],
                  z.width,z.tiny/z.loss,z.longs,z.large/z.loss,z.bias,z.loss,g.loss.sem(),r,se])
aff=pd.DataFrame(a,columns='n rule reps occupied k k_se singleton short_count short_width short_loss long_bins long_loss approx loss loss_se vs_split paired_se'.split())
aff.to_csv('affine.csv',index=False,float_format='%.7g')
from experiment import sample

def fixed(name,n):
    _,F,f2=sample(name,10,np.random.default_rng(0))
    def risk(m):
        p=np.diff(F(np.arange(m+1)/m))
        return f2-m*(p@p)+m/n*(1-p@p)
    # m/n - f2/n bounds the variance below by Cauchy-Schwarz.
    initial=risk(round(2*np.cbrt(n)))
    return min((risk(m),m) for m in range(1,2+int(n*initial+f2)))

b=[]
for name in ('linear','beta','wave','cusp'):
    d=pd.read_csv(folder/f'{name}.csv',names='density n rep rule bins occ loss pilot'.split())
    for n,g in d.groupby('n'):
        L=g.pivot(index='rep',columns='rule',values='loss')
        assert L.shape==(150,8) and L.notna().all().all()
        risk,m=fixed(name,n)
        for rule,h in g.groupby('rule'):
            r,se=ratio(L[rule],L.pilot64)
            t,te=ratio(L[rule],L.equalCV)
            b.append([name,n,rule,len(h),h.bins.mean(),h.occ.mean(),h.loss.mean(),h.loss.sem(),r,se,t,te,m,risk,h.loss.mean()/risk])
pd.DataFrame(b,columns='density n rule reps bins occupied loss loss_se vs_pilot64 paired_se vs_equalCV paired_se_cv best_m fixed_loss vs_fixed'.split()).to_csv('practical.csv',index=False,float_format='%.7g')
