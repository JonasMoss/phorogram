import pandas as pd,numpy as np
d=pd.read_csv('../../paper/block-draws.csv');d=d[d.s==2]
for n,g in d.groupby('n'):
  r=n**.2;q=g.m/r; C=1.25*3*15**-.2*5/13
  J=36/720*q**-4+q
  print(n,'asymptotic cost of an equal grid with the block rule count, over C_f:',round((J/C).mean(),3),'simulated',round(g.equal.mean(),3),'best equal',round(1/ .9264,3),'B',int(np.ceil(n**(1/7)-1e-9)))
for s,C in ((1,1.89),(2,.839)):
  p=1/(2*s+1)-1/(2*s+3); print('s',s,'rounding .5 B/r =5% of C_f at log10 n =',np.log10(.5/(.05*C))/p)
for s in (1,2,3): print('s',s,'pilot base cells by n',{n:max(1,round(n**(1/(2*s+3)))) for n in (50,100,200,500,1000,2000,5000,10000)})
a=pd.read_csv('../../sim/jh/sliding_means.csv')
print(a.groupby('n')[['linear_m','quadratic_m','linear_refine','quadratic_refine']].mean().round(2)); print(a.groupby('id')[['linear_refine','quadratic_refine']].mean().round(2).T)
