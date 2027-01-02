import pandas as pd,numpy as np
d=pd.read_csv('../../sim/jh/sliding_runs.csv')
print(len(d),d.id.nunique(),d.n.nunique())
a=d.groupby(['id','n']).mean().drop(columns='rep')
gm=lambda x:np.exp(np.log(x).mean())
print('arith',a[['KDE','Spline','linear','linear_reg','exponential','quadratic','histogram']].mean().round(5).to_dict())
for f in ['histogram','linear','exponential','quadratic']:
  r=a[f]/a[f+'_reg'];c=a[f]/a.Spline;cr=a[f+'_reg']/a.Spline;k=a[f]/a.KDE
  sd=(d.groupby(['id','n']).apply(lambda g:(g[f]/g[f].mean()-g[f+'_reg']/g[f+'_reg'].mean()).var()/200))**.5
  z=np.log(r)/sd
  no13=r[r.index.get_level_values(0)!=13]
  print(f,'vsCV',round(gm(c),3),(c<1).sum(),'eqvsCV',round(gm(cr),3),(cr<1).sum(),'place',round(gm(r),3),(r<1).sum(),'med',round(r.median(),3),'no13',round(gm(no13),3),'sig wins',(z<-2).sum(),'sig losses',(z>2).sum(),'KDE',round(gm(k),3),(k<1).sum(),'arith place',round(a[f].mean()/a[f+'_reg'].mean(),3))
for f in ['histogram','linear','quadratic']:
  r=(a[f]/a[f+'_reg']).unstack().round(2);print(f,'irregular/equal');print(r);print(a[f+'_m'].unstack().round(1))
  print('by n gm',np.exp(np.log(a[f]/a[f+'_reg']).unstack().mean()).round(3).to_dict())
  print('by n wins',((a[f]/a[f+'_reg'])<1).unstack().sum().to_dict())
c=pd.read_csv('../../sim/jh/spline_runs.csv').groupby(['id','n']).mean()
print('aligned linear/CV',gm(c.linear/c.Spline),'hist',gm(c.histogram/c.Spline),'JH2 1000 quad',c.loc[(2,1000),['quadratic_m','quadratic_refine']].tolist())
b=pd.read_csv('../../paper/block-draws.csv');print(b.groupby(['s','n'])[['m','m0','constant','block','equal','population']].mean().round(3))
