import sys,os
from lib import *
# ana.py tag_set[,tag_set...]
sets=sys.argv[1].split(',')
import glob
NMS={'A':['linear','expo','normal','trimodal','peak','jump','tent','bump','chirp','beta25'],'B':['widenarrow','step','twoexp','laplace','invgamma','gentle','comb4','kink2']}
ns=sys.argv[2].split(',') if len(sys.argv)>2 else ['1e2','1e3','1e4','1e5']
def boot(fn,arrs,B=400):
    rg=np.random.default_rng(5);v=[]
    for _ in range(B): v.append(fn([a[rg.integers(0,len(a),len(a))] for a in arrs]))
    return np.std(v,0)
def rows(n):
    r=[]
    for s in sets:
        t,S=s.split('_')
        for d,nm in enumerate(NMS[S]):
            p=f'out/{t}_{S}_{n}_{d}.bin'
            if os.path.exists(p): r.append((nm,load(p)))
    return r
def gm(x): return np.exp(np.mean(np.log(x),0))
CR=['ise','slope','w3','q2']
if sets[0][0]=='y': CR=['ise','slope','w3','w3c5','w3c3','q2']
for n in ns:
    Z=rows(n); 
    if not Z: continue
    N=float(n); print(f'\n######## n={n}, densities {len(Z)}, reps {Z[0][1]["R"]}')
    # 1. tuning at the minimiser of mean criterion, relative to the best fixed tuning; se paired for the ratio
    print('\n1. extra loss in % from fixed tuning at the minimum of each truth-based mean criterion, rel. to best fixed tuning (se); [tuning]')
    for f in range(5):
        print(' family',FAM[f]);tab=[]
        for nm,z in Z:
            m=np.where(z['fam']==f)[0];L=z['loss'][:,m];b=L.mean(0).argmin();s=f'  {nm:10s} best {z["t"][m][b]:7.4g} loss/orc {L[:,b].mean()/z["orc"].mean():5.2f} |';row=[]
            for c in CR:
                k=z[c][:,m].mean(0).argmin();r=L[:,k].mean()/L[:,b].mean();e=(L[:,k]-r*L[:,b]).std()/np.sqrt(len(L))/L[:,b].mean();row.append(r);s+=f' {c} {100*(r-1):6.1f}({100*e:.1f}) [{z["t"][m][k]:.4g}]'
            tab.append(row);print(s)
        T=np.array(tab);print('  geo.mean %',np.round(100*(gm(T)-1),1),' worst %',np.round(100*(T.max(0)-1),1))
    # 2. families
    print('\n2. choice of family by mean criterion, each family at its CV level. extra loss % rel. to the best family')
    tot={c:[] for c in CR+['spear']+['pair_'+c for c in CR]}
    for nm,z in Z:
        c3=N**(1/3);ok=np.where(z['fam']<2,z['t']>=.998/(8*c3),z['t']<=4*c3);cv=np.where(ok,z['cv'],1e9)
        idx=[];
        for f in range(5):
            m=np.where(z['fam']==f)[0];idx.append(m[cv[:,m].argmin(1)])
        r=np.arange(z['R']);A={c:np.array([z[c][r,i].mean() for i in idx]) for c in CR+['loss']};b=A['loss'].min();s=f'  {nm:10s} loss/orc '+' '.join(f'{FAM[f]}{A["loss"][f]/z["orc"].mean():5.2f}' for f in range(5))+' |'
        for c in CR:
            k=A[c].argmin();tot[c].append(A['loss'][k]/b);s+=f' {c}:{FAM[k]} {100*(A["loss"][k]/b-1):.1f}'
            num=den=0
            for i in range(5):
                for j in range(i):
                    D=z['loss'][r,idx[i]]-z['loss'][r,idx[j]]
                    if abs(D.mean())>2*D.std()/np.sqrt(len(D)): den+=1;num+=(A[c][i]-A[c][j])*D.mean()>0
            tot['pair_'+c].append((num,den))
        print(s)
    for c in CR: p=np.array(tot['pair_'+c]).sum(0);print(f'  {c}: geo.mean +{100*(gm(np.array(tot[c]))-1):.1f}% worst +{100*(max(tot[c])-1):.1f}%, pairs ordered right {p[0]}/{p[1]}')
    # 2b prediction of excess
    print('\n2b. excess n^(2/3)(loss-oracle) at the CV level, prediction (3)=2.5*w3, (2)=q2, observed')
    for nm,z in Z:
        c3=N**(1/3);ok=np.where(z['fam']<2,z['t']>=.998/(8*c3),z['t']<=4*c3);cv=np.where(ok,z['cv'],1e9);r=np.arange(z['R']);s=f'  {nm:10s} orc {z["orc"].mean()*N**(2/3):.3f} '
        for f in range(5):
            m=np.where(z['fam']==f)[0];i=m[cv[:,m].argmin(1)];u=N**(2/3);s+=f'| {FAM[f]} {2.5*u*z["w3"][r,i].mean():.3f} {u*z["q2"][r,i].mean():.3f} {u*(z["loss"][r,i]-z["orc"]).mean():.3f} '
        print(s)
