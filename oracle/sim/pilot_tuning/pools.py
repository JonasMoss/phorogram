from lib import *
from ana_names import NMS
import os
NAMES='KLSCQP' # P = Legendre
def gm(x): return np.exp(np.mean(np.log(x)))
def pick(z,fs):
    m=np.where(np.isin(z['fam'],['KLSCQP'.index(c) for c in fs]))[0];return z['loss'][np.arange(z['R']),m[z['cv'][:,m].argmin(1)]]
for n in ('1e3','1e4','1e5'):
    Z=[(x,load(f'out/w_{S}_{n}_{d}.bin')) for S in 'AB' for d,x in enumerate(NMS[S]) if os.path.exists(f'out/w_{S}_{n}_{d}.bin')]
    rg=np.random.default_rng(2);B=[[rg.integers(0,z['R'],z['R']) for _,z in Z] for _ in range(400)]
    b=[pick(z,'SCPK') for _,z in Z];orc=np.array([z['orc'].mean() for _,z in Z]);print(f'n={n} {len(Z)} densities; loss/oracle geo.mean, worst; % against the recommended pool SCPK (se), worst density')
    for fs in ('SCPK','SCPL','SCP','SCPKL','SCPKQ','SCPLQ','SKL','K','L','C','Q','P','S'):
        a=[pick(z,fs) for _,z in Z];x=np.array([u.mean() for u in a]);q=x/np.array([u.mean() for u in b]);se=np.std([gm(np.array([u[i].mean()/v[i].mean() for u,v,i in zip(a,b,ii)])) for ii in B]);k=q.argmax()
        sw=np.std([a[k][ii[k]].mean()/b[k][ii[k]].mean() for ii in B]);h=len(Z)-8
        print(f'  {fs:6s} {gm(x/orc):5.2f} {max(x/orc):6.2f} | {100*(gm(q)-1):6.1f} ({100*se:.1f}) | A {100*(gm(q[:h])-1):5.1f} B {100*(gm(q[h:])-1):5.1f} | {100*(q[k]-1):6.1f} ({100*sw:.1f}) {Z[k][0]}')
