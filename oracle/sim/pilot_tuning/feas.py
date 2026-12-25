import sys,os
from lib import *
from ana_names import NMS
sets=sys.argv[1].split(',');ns=sys.argv[2].split(',');full=len(sys.argv)>3
def gm(x): return np.exp(np.mean(np.log(x),-1))
def rules(z):
    n=z['n'];c3=n**(1/3);R=z['R'];r=np.arange(R);ok=np.where(z['fam']<2,z['t']>=.998/(8*c3),z['t']<=4*c3);cv=np.where(ok,z['cv'],1e9);o={};ch={}
    fm=[np.where(z['fam']==f)[0] for f in range(5)]
    for f in range(5): ch[f]=fm[f][cv[:,fm[f]].argmin(1)]
    def sh(f,i,s):  # smoother by 2^{s/4}
        m=fm[f];t=z['t'];
        if f<2: k=np.clip(i+s,m[0],m[-1]) if 0 else np.clip(i-s,m[0],m[-1]); return k
        want=t[i]*2**(-s/4);return m[np.abs(np.log(t[m][None,:]/want[:,None])).argmin(1)]
    for f in range(5):
        for s in range(-4,5): o[f'{FAM[f]} cv shift {s:+d}']=sh(f,ch[f],s)
        o[f'{FAM[f]} cv theory']=sh(f,ch[f],round(4*np.log2(n**(2/35))))
    for f in (0,3): m=fm[f];o[f'{FAM[f]} slopeCV']=m[np.where(ok,z['scv'],1e9)[:,m].argmin(1)]
    m=fm[0];o['K wslopeCV']=m[np.where(ok,z['wcv'],1e9)[:,m].argmin(1)]
    if 'qcv' in z:
        for f in (0,3): m=fm[f];o[f'{FAM[f]} responseCV']=m[np.where(ok,z['qcv'],1e9)[:,m].argmin(1)]
        I=np.concatenate([fm[0],fm[3]]);o['pool KC shift +0']=I[cv[:,I].argmin(1)];o['pool KC responseCV']=I[np.where(ok,z['qcv'],1e9)[:,I].argmin(1)]
    for nm,fs in (('pool KSC',(0,2,3)),('pool KSCQ',(0,2,3,4)),('pool KLSCQ',(0,1,2,3,4))):
        I=np.stack([ch[f] for f in fs],1);w=np.take_along_axis(z['cv'],I,1).argmin(1)
        for s in range(-2,5): J=np.stack([sh(f,ch[f],s) for f in fs],1);o[f'{nm} shift {s:+d}']=J[r,w]
    o['~best family&level per sample (KLSCQ)']=z['loss'].argmin(1)
    return {k:z['loss'][r,v] for k,v in o.items()}
for n in ns:
    Z=[];nm=[]
    for s in sets:
        t,S=s.split('_')
        for d,x in enumerate(NMS[S]):
            p=f'out/{t}_{S}_{n}_{d}.bin'
            if os.path.exists(p): Z.append(load(p));nm.append(x)
    if not Z: continue
    P=[rules(z) for z in Z];K=list(P[0]);A=np.array([[p[k].mean() for p in P] for k in K]);orc=np.array([z['orc'].mean() for z in Z])
    base={}
    for k in K: base[k]=('pool KSC shift +0' if k[0]=='~' else ' '.join(k.split()[:2])+' shift +0' if k[:4]=='pool' else k[0]+' cv shift +0')
    rg=np.random.default_rng(3);BB=[]
    for _ in range(300):
        ii=[rg.integers(0,z['R'],z['R']) for z in Z];BB.append([[p[k][i].mean() for p,i in zip(P,ii)] for k in K])
    BB=np.array(BB)
    print(f'\n#### n={n} loss/oracle: geo.mean over {len(Z)} densities, worst; change % vs same family LOO-CV (paired bootstrap se), worst density change % ')
    print(' '*38+'  geo  worst  change(se)   worst change'+('  '+' '.join(f'{x[:7]:>7s}' for x in nm)))
    for j,k in enumerate(K):
        b=K.index(base[k]);q=A[j]/A[b];ch=100*(gm(q)-1);se=100*gm(BB[:,j]/BB[:,b]).std();w=q.argmax();ws=100*(BB[:,j,w]/BB[:,b,w]).std()
        x=A[j]/orc;print(f'{k:38s} {gm(x):5.2f} {x.max():5.2f} {ch:6.1f}({se:.1f}) {100*(q[w]-1):6.1f}({ws:.1f}) {nm[w][:8]:8s} '+' '.join(f'{u:7.2f}' for u in (x if base[k]==k else 100*(q-1))))
