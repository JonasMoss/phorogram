# Tables for line.cpp. Argument: directory with its output. Entries: mean loss / mean loss of the oracle (standard error).
import sys,glob,collections as C,numpy as np
D=C.defaultdict(dict);bw=C.defaultdict(list)
for f in glob.glob(sys.argv[1]+'/*'):
    seed=f.rsplit('_',1)[1]
    for r in open(f):
        d,n,q,s,c,L,m,b,e=r.split();k=(d,int(n),s,c);D[k][seed,q]=float(L);bw[k].append((float(m),float(b),float(e)))
laws='gaussian skewed strongly_skewed kurtotic outlier bimodal separated skewed_bimodal trimodal claw cauchy'.split()
def ratio(d,n,s,c):
    o=D[d,n,'oracle','inf'];x=D[d,n,s,c]
    if len(x)!=len(o) or not o:return None
    a=np.array([x[k] for k in o]);b=np.array([o[k] for k in o]);r=a.mean()/b.mean();return r,(a-r*b).std(ddof=1)/len(a)**.5/b.mean()
for n in (1000,10000,100000):
    print(f"\nn={n}, samples per law: {len(D['gaussian',n,'oracle','inf'])}. gm and worst: geometric mean and worst case over the ten mixtures\n"+' '*17+' '.join(f'{d[:11]:>11}' for d in laws)+'     gm  worst')
    for s in ['theory','slope-ref','slope-CV','SJ-slope','density-CV','SJ','slope-best']:
        for c in ['1','3','12','inf']:
            R=[ratio(d,n,s,c) for d in laws]
            if None in R:continue
            print(f'{s:>10} a={c:<4}'+' '.join(f'{r:5.2f} ({e:.2f})'.rjust(11) for r,e in R)+f'  {np.exp(np.mean([np.log(r[0]) for r in R[:10]])):5.2f}  {max(r[0] for r in R[:10]):5.2f}')
    print('   slope error, a=12, mean of |s-f\'|^2/|f\'|^2')
    for s in ['theory','slope-ref','slope-CV','SJ-slope','density-CV','SJ','slope-best']:print(f'{s:>10}       '+' '.join(f"{np.mean([x[2] for x in bw[d,n,s,'12']]):11.3f}" for d in laws))
    print('   number of bins: oracle, theory a=12\n'+'\n'.join(' '*17+' '.join(f"{np.mean([x[0] for x in bw[d,n,s,c]]):11.0f}" for d in laws) for s,c in [('oracle','inf'),('theory','12')]))
    print('   mean loss / mean loss of SJ on the same samples, a=12')
    for s in ['slope-CV','SJ-slope','density-CV','slope-best']:
        l=[];v=0;t=''
        for d in laws:
            a=D[d,n,s,'12'];b=D[d,n,'SJ','12'];x=np.array([a[k] for k in b]);y=np.array([b[k] for k in b]);r=x.mean()/y.mean();e=(x-r*y).std(ddof=1)/len(x)**.5/y.mean();t+=f'{r:5.2f} ({e:.2f})'.rjust(12)
            if d!='cauchy':l.append(np.log(r));v+=(e/r)**2
        g=np.exp(np.mean(l));print(f'{s:>10}      '+t+f'  gm {g:.3f} ({g*v**.5/10:.3f})')
