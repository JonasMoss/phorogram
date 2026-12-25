from lib import *
from ana_names import NMS
gm=lambda x:np.exp(np.mean(np.log(x)))
print('confirm samples, 18 densities: geo.mean extra loss % at the minimum of each criterion vs best fixed level (bootstrap se, levels held fixed), worst')
for f in (0,1,2,3):
  for n in ('1e2','1e3','1e4','1e5'):
    Z=[(x,load(f'out/y_{S}_{n}_{d}.bin')) for S in 'AB' for d,x in enumerate(NMS[S])];rg=np.random.default_rng(0);B=[[rg.integers(0,z['R'],z['R']) for _,z in Z] for _ in range(300)];s=f'{FAM[f]} {n} '
    for c in ('ise','slope','w3c3','q2'):
      A=[]
      for _,z in Z: m=np.where(z['fam']==f)[0];L=z['loss'][:,m];A.append((L[:,z[c][:,m].mean(0).argmin()],L[:,L.mean(0).argmin()]))
      q=np.array([a.mean()/b.mean() for a,b in A]);se=np.std([gm(np.array([a[i].mean()/b[i].mean() for (a,b),i in zip(A,ii)])) for ii in B]);s+=f'| {c} {100*(gm(q)-1):.1f} ({100*se:.1f}) {100*(q.max()-1):.0f} {Z[q.argmax()][0]} '
    print(s)
