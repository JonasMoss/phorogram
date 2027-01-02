import pandas as pd,numpy as np
a=pd.read_csv('../../sim/jh/sliding_means.csv').set_index(['id','n'])
print((a.linear_reg/a.Spline).unstack().round(2)); print('gm by n',np.exp(np.log(a.linear_reg/a.Spline).unstack().mean()).round(2).to_dict())
r=(a.linear/a.linear_reg).drop(13);print('without 13: wins',(r<1).sum(),'of',len(r),'without 12,13',(r.drop(12)<1).sum(),np.exp(np.log(r.drop(12)).mean()))
