"""python3 analyze.py [raw output directory] or rerun from counts.csv."""
import sys
from pathlib import Path
import numpy as np
import pandas as pd
import matplotlib.pyplot as plt

keys = ['n','power','s','rep']
if len(sys.argv)>1:
    root=Path(sys.argv[1])
    read=lambda f: pd.read_csv(root/f).sort_values(keys).reset_index(drop=True)
    for name,expected in [('small',270),('r128',7200),('e128',480),('r256',2700),
                          ('e256',300),('r512',960),('m256',2160),('m512',960)]:
        assert len(read(name))==expected, name
    pd.testing.assert_frame_equal(read('check128'),read('r128').query('rep<10').reset_index(drop=True))
    data=pd.concat([read(f).assign(matched=int(f.startswith('m')))
                    for f in ('r128','e128','r256','e256','r512','m256','m512')])
    assert not data.duplicated(keys+['matched']).any()
    data.sort_values(keys+['matched']).to_csv('counts.csv',index=False)
data=pd.read_csv('counts.csv')
def weight(a,b):
    return .75*(b**(4/3)-a**(4/3))
data['scale']=(data.n/data.s)**(2/3)
base=data.query('matched==0').copy()
base['Y']=(base.low+base.high)/base.scale/weight(.8,1.2)
summary=base.groupby(keys[:-1]).Y.agg(['mean','sem','size']).reset_index()
summary.to_csv('summary.csv',index=False,float_format='%.6f')

# Same sample, paired regions. Under the conjecture the two integrals
# agree by the substitution a -> 5a/4 when G -> (5/4)^3 G.
paired=base.merge(data.query('matched==1'),on=keys,suffixes=('','_new'),validate='one_to_one')
assert len(paired)==3120
paired['lower']=paired.low/paired.scale/weight(.8,1)
paired['upper']=paired.high/paired.scale/weight(1,1.2)
paired['rescaled']=paired.high_new/paired.scale/weight(1,1.25)
paired['before']=paired.lower-paired.upper
paired['after']=paired.lower-paired.rescaled
cols=['before','after']
# Equal weight per slope. Independent samples across slopes.
groups=paired.groupby(keys[:-1])[cols]
means=groups.mean().groupby(level=[0,1]).mean()
se=(groups.sem()**2).groupby(level=[0,1]).sum()**.5/3
print(means.join(se.add_suffix('_se')).round(4))
means.join(se.add_suffix('_se')).to_csv('paired.csv',float_format='%.6f')
fig,axs=plt.subplots(1,3,figsize=(12,4.1),sharey=True)
colors=['#007871','#d76a26','#5645a4']
for ax,(n,sub) in zip(axs,summary.groupby('n')):
    for i,(s,t) in enumerate(sub.groupby('s')):
        ax.errorbar(t.power+(i-1)*.13,t['mean'],1.96*t['sem'],color=colors[i],
                    fmt=['o-','s-','^-'][i],ms=4,capsize=2,label=f's = {s:.1f}')
    ax.set_title(f'n = {n}',loc='left',weight='bold')
    ax.set_xticks(range(-10,3,2),['1/1024','1/256','1/64','1/16','1/4','1','4'],fontsize=8)
    ax.set(xlim=(-10.6,2.6),ylim=(.1,1))
    ax.spines[['right','top']].set_visible(False)
    ax.grid(axis='y',alpha=.2)
axs[0].set_ylabel('Normalized local count')
axs[2].legend(frameon=False,loc='upper left')
fig.supxlabel('Grid resolution  Gs / n²   (log scale)',fontsize=11,y=.06)
fig.suptitle('Occupied bins in the region  0.8 ≤ f < 1.2',weight='bold',x=.07,ha='left')
fig.tight_layout(rect=(0,.08,1,.99))
fig.savefig('transition.png',dpi=155)

# Independent repeat with identical regions before and after grid adjustment.
if len(sys.argv)>1:
    repeat=pd.concat([read(f).assign(matched=i) for i,f in enumerate(['control','confirm'])])
    repeat.sort_values(keys+['matched']).to_csv('repeat.csv',index=False)
repeat=pd.read_csv('repeat.csv')
r=repeat.query('matched==0').merge(repeat.query('matched==1'),on=keys,
                                  suffixes=('','_new'),validate='one_to_one')
assert len(r)==1800 and r.rep.min()==80
scale=(r.n/r.s)**(2/3)
r['before']=(r.low/weight(.8,1)-r.high/weight(1,1.25))/scale
r['after']=(r.low/weight(.8,1)-r.high_new/weight(1,1.25))/scale
r['change']=r.before-r.after
cols=['before','after','change']
stats=r.groupby('s')[cols]
out=stats.mean().join(stats.sem().add_suffix('_se'))
out.loc['average']=pd.concat([stats.mean().mean(),((stats.sem()**2).sum()**.5/3).add_suffix('_se')])
print(out.round(5))
out.to_csv('repeat_summary.csv',float_format='%.6f')

# Paired delta-method standard error of a descriptive log-log secant.
y=base.query('n==512').pivot(index=['s','rep'],columns='power',values='Y')
m=y.mean()
influence=(y[-4]/m[-4]-y[-10]/m[-10])/np.log(64)
print('Secant and SE',np.log(m[-4]/m[-10])/np.log(64),
      np.linalg.norm(influence.groupby(level=0).sem())/3)
