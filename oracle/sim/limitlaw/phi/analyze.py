# python3 analyze.py : tables from out/*.csv; writes phi_local.csv and phi_densities.csv
import csv,glob,math,numpy as np
np.set_printoptions(linewidth=160,precision=4,suppress=True)
KAPPA=.52
# certified oracle rate R(N)=M(N)/sqrt(N): oracle/notes/local-model.md
RN=np.array([1,3,10,30,100,300,1000.]);RV=np.array([.8073,.9044,.8437,.7637,.6949,.6395,.6030])
R=lambda N:np.interp(np.log(N),np.log(RN),RV) if N<=1000 else .522+(.6030-.522)*(1000/N)**.29 # beyond the table: extrapolated
def load(f):
    D=[x for x in csv.DictReader(open(f)) if x.get('cpu')]; out={}
    for t in ('pilot','oracle'):
        S=sorted((x for x in D if x['target']==t),key=lambda x:int(x['rep']))
        if S: out[t]={k:np.array([float(x[k]) for x in S]) for k in S[0] if k not in('mode','target')}
    if len(out)==2:  # paired fits only
        both=np.intersect1d(out['pilot']['rep'],out['oracle']['rep'])
        out={t:{k:v[np.isin(d['rep'],both)] for k,v in d.items()} for t,d in out.items()}
    return out
ms=lambda v:(v.mean(),v.std(ddof=1)/len(v)**.5)
def ratio(a,b): r=a.mean()/b.mean(); return r,(a-r*b).std(ddof=1)/len(a)**.5/b.mean()
borel=[math.exp(-k)*k**(k-1)/math.factorial(k) for k in range(1,6)]; borel.append(1-sum(math.exp(-k)*k**(k-1)/math.factorial(k) for k in range(1,11)))
cells=[]
for f in glob.glob('out/local_*.csv'):
    d=load(f)
    if 'pilot' not in d: continue
    p=d['pilot']; s,N,L=p['par'][0],p['n'][0],p['L'][0]; mg=5 if s<=1 else 3; I=L-2*mg; c=dict(s=s,N=N,reps=len(p['m']),length=I*len(p['m']))
    for u in d.values(): u['mu']=u['m5'] if s<=1 else u['m']  # margin 5b for s<=1, 3b for s>=10 (edge check below)
    c['phi'],c['se']=ms(p['mu']/I/N**.5); c['mid']=ratio(p['c2']+p['c7'],(p['c3']+p['c4']+p['c5']+p['c6'])/2); c['strip23']=ratio((p['m2']-p['m'])/2,p['m5']/(L-10)); c['strip35']=ratio((p['m']-p['m5'])/4,p['m5']/(L-10))
    c['shares']=[ratio(p[k],p['m']) for k in('k1','k2','k3','k4','k5','k11')]
    c['Nell']=N*s**(-1/3) if s else float('nan')
    if 'oracle' in d:
        o=d['oracle']; c['ratio']=ratio(p['mu'],o['mu']); c['orc']=[x/s**(1/6) for x in ms(o['mu']/I/N**.5)]; c['ko']=ratio(o['k1'],o['m'])
    cells.append(c)
cells.sort(key=lambda c:(c['s'],c['N']))
print('LOCAL MODEL\n s      N     fits length  Phi_N(s) (SE)     s^-1/6 Phi_N   N_ell   oracle (SE)     table  pilot/oracle (SE)  share1 (SE)')
W=csv.writer(open('phi_local.csv','w'));W.writerow('s,N,fits,length,phi,se,phi_s16,N_ell,oracle_s16,oracle_se,oracle_table,ratio,ratio_se,k1,k1se,k2,k2se,k3,k3se,k4,k4se,k5,k5se,kgt10,kgt10se'.split(','))
for c in cells:
    s,N=c['s'],c['N']; g=s**(-1/6) if s else float('nan'); o=c.get('orc',(float('nan'),)*2); r=c.get('ratio',(float('nan'),)*2); T=R(c['Nell']) if s else float('nan')
    print(f"{s:5g} {N:6.0f} {c['reps']:4d} {c['length']:6.0f}  {c['phi']:.4f} ({c['se']:.4f})  {c['phi']*g:.4f}   {c['Nell']:8.1f}  {o[0]:.4f} ({o[1]:.4f}) {T:.4f}  {r[0]:.4f} ({r[1]:.4f})  {c['shares'][0][0]:.4f} ({c['shares'][0][1]:.4f})")
    W.writerow([s,N,c['reps'],c['length'],c['phi'],c['se'],c['phi']*g,c['Nell'],*o,T,*r]+[v for x in c['shares'] for v in x])
def wls(X,y,se): A=X/se[:,None];C=np.linalg.inv(A.T@A);b=C@A.T@(y/se);return b,C,(((y-X@b)/se)**2).sum()
print('\nEXTRAPOLATION in N (per s): limit (SE), chi2/df. Column "N>=100" drops N=30')
forms={'N^-1/4':[1/4],'N^-1/3':[1/3],'N^-1/2':[1/2],'N^-1/3,N^-2/3':[1/3,2/3],'N^-1/4,N^-1/2':[1/4,1/2]}
for s in sorted({c['s'] for c in cells}):
    for what in('phi','ratio'):
        for lo in(30,100):
            S=[c for c in cells if c['s']==s and c['N']>=lo and (what=='phi' or 'ratio' in c)]
            if len(S)<4: continue
            N=np.array([c['N'] for c in S]);y=np.array([c['phi'] if what=='phi' else c['ratio'][0] for c in S]);e=np.array([c['se'] if what=='phi' else c['ratio'][1] for c in S])
            g=s**(-1/6) if s and what=='phi' else 1; t=[]
            for nm,ps in forms.items():
                if len(S)<=len(ps)+1: continue
                b,C,x=wls(np.column_stack([np.ones(len(N))]+[N**-q for q in ps]),y*g,e*g); t.append(f"{nm}: {b[0]:.3f} ({C[0,0]**.5:.3f}) {x:.1f}/{len(S)-len(ps)-1}")
            print(f"s={s:<5g}{'s^-1/6 Phi' if what=='phi' and s else what:10s} N>={lo:<4d}",' | '.join(t))
print('\nCONTENTS: shares of bins with k points (Borel:',np.array(borel),')')
for c in cells: print(f"{c['s']:5g} {c['N']:6.0f}  "+'  '.join(f"{a:.4f} ({b:.4f})" for a,b in c['shares']))
# smooth surface for prediction
use=[c for c in cells if c['N']>=100 or (c['N']==30 and c['s']<=10)]
def feat(s,N): p=np.log1p(s);q=(N/100.)**-.25;o=np.ones_like(p);return np.column_stack([o,q,q*q,p,p*p,p**3,p*q,p*p*q,p*q*q])
s=np.array([c['s'] for c in use]);N=np.array([c['N'] for c in use]);y=np.log([c['phi'] for c in use])-np.log1p(s)/6;e=np.array([c['se']/c['phi'] for c in use])
if len(use)>12:
    b,C,x=wls(feat(s,N),y,e); print(f'\nSURFACE log Phi_N(s)-log(1+s)/6: chi2 {x:.1f} on {len(y)-len(b)}; largest residual/SE {np.abs((y-feat(s,N)@b)/e).max():.1f}')
    def surf(s,N): F=feat(s,N);return np.exp(F@b+np.log1p(s)/6),F
    def dens(m,par):
        if m=='sq':
            sg=1.5*(-par+(par*par+4*(1-par*par)/3)**.5);return lambda x:(par+sg*x)**2,lambda x:2*sg*(par+sg*x)
        return {'uniform':(lambda x:1+0*x,lambda x:0*x),'linear':(lambda x:.5+x,lambda x:1+0*x),'beta22':(lambda x:6*x*(1-x),lambda x:6-12*x),'normal':(lambda x:np.exp(-x*x/2)/(2*math.pi)**.5,lambda x:-x*np.exp(-x*x/2)/(2*math.pi)**.5)}[m]
    print('\nOUT OF SAMPLE\n density             n      b     N range     s range    observed m (SE)   predicted (SE)  obs/pred (SE)    z    chi2 of 8 cells   if Phi=Phi_N(0)  oracle: obs   s,N-table  pilot/oracle')
    W=csv.writer(open('phi_densities.csv','w'));W.writerow('density,par,n,b,fits,observed,se,predicted,predicted_se,z,chi2_8cells,pred_no_slope,oracle,oracle_se,oracle_table'.split(','))
    for f in sorted(glob.glob('out/*.csv')):
        m=f[4:].split('_')[0]
        if m=='local': continue
        d=load(f); p=d['pilot'];par,n,bw,A,B=[p[k][0] for k in('par','n','b','A','B')]; ff,g=dens(m,par)
        x=np.linspace(A,B,3201);x=(x[1:]+x[:-1])/2;dx=(B-A)/3200;v=ff(x);NN=n*bw*v;ss=n*bw**3*g(x)**2/v
        P,F=surf(ss,NN);h=np.sqrt(n*v/bw)*P*dx;pred=h.sum();G=(h[:,None]*F).reshape(8,400,-1).sum(1);cov=G@C@G.T;pse=cov.sum()**.5
        extra=''
        if m=='normal':  # slope of f*K_b in place of f'
            v2=1+bw*bw; gb=-x*np.exp(-x*x/2/v2)/(2*math.pi)**.5/v2**1.5; pb=(np.sqrt(n*v/bw)*surf(n*bw**3*gb**2/v,NN)[0]*dx).sum(); extra=f'   with slope of f*K_b: {pb:.1f}, obs/pred {p["m"].mean()/pb:.3f}'
        elif 1-10*bw>.1: # margin 5b
            i5=(x>5*bw)&(x<1-5*bw); q5=h[i5].sum(); s5=((h[i5,None]*F[i5]).sum(0)@C@(h[i5,None]*F[i5]).sum(0))**.5; o5=ms(p['m5']); extra=f'   margin 5b: obs/pred {o5[0]/q5:.3f} ({math.hypot(o5[1],s5)/q5:.3f})'
        P0,_=surf(0*ss,NN);p0=(np.sqrt(n*v/bw)*P0*dx).sum()
        Y=np.column_stack([p['c%d'%k] for k in range(1,9)]);D=Y.mean(0)-h.reshape(8,400).sum(1);r=len(Y);S=np.cov(Y.T)/r+cov;x8=D@np.linalg.solve(S,D)
        o,ose=ms(p['m']);z=(o-pred)/math.hypot(ose,pse); q=d.get('oracle');oo=ms(q['m']) if q else (float('nan'),)*2
        l=(v/(n*g(x)**2+1e-300))**(1/3);Ne=n*v*l;ot=(np.array([R(min(max(t,1),1e7)) for t in Ne])*np.sqrt(Ne)/l*dx).sum()
        rr=ratio(p['m'],q['m']) if q and m!='uniform' else (float('nan'),)*2
        print(f"{m:7s}{par:3g} {r:4d} {n:7.0f} {bw:5g}  {NN.min():5.0f}-{NN.max():5.0f} {ss.min():6.2f}-{ss.max():6.2f}  {o:7.1f} ({ose:4.1f})   {pred:7.1f} ({pse:4.1f})   {o/pred:.3f} ({math.hypot(ose,pse)/pred:.3f}) {z:5.2f}   {x8:5.1f}   {p0:7.1f} ({(o-p0)/ose:5.1f} SE)  {oo[0]:6.1f} ({oo[1]:.1f}) {ot:6.1f}  {rr[0]:.3f} ({rr[1]:.3f})"+extra)
        W.writerow([m,par,n,bw,r,o,ose,pred,pse,z,x8,p0,*oo,ot])
print('\nEDGE CHECK by s: intensity at distance 2-3b and 3-5b relative to >5b')
for s0 in sorted({c['s'] for c in cells}):
    print(f'{s0:5g}',' '.join(f"{k} "+' '.join(f"{c[k][0]:.3f}({c[k][1]:.3f})" for c in cells if c['s']==s0) for k in('strip23','strip35')),' next cell/centre',' '.join(f"{c['mid'][0]:.3f}({c['mid'][1]:.3f})" for c in cells if c['s']==s0))
