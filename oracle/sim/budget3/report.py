"""Tables and the verdict from the rows of run.sh. The decision rule is that of SPEC.md."""
import csv,glob,gzip,re,sys
import numpy as np
out=sys.argv[1];NS=(100,500,2000);LAWS=range(1,17);CAND='4 cosine';RULES=('string','1 cosine','2 cosine','4 cosine','6 cosine','4 mixed')
NAME={int(a):b for a,b in re.findall(r'`(\d+)`=list\("([^"]+)"',open('laws.R').read())};assert len(NAME)==16
D={};full={}
for f in glob.glob(out+'/rows_*'):
    if not f.endswith('.part'):
        for k,n,r,s,l,b in csv.reader(open(f)):
            if s.endswith('full'):full[s,int(n),int(k)]=full.get((s,int(n),int(k)),0)+1
            else:D.setdefault((s,int(n),int(k)),[]).append((int(r),float(l),int(b)))
D={k:np.array(sorted(v)) for k,v in D.items()};R=len(D['spline',100,1]);assert len(D)==16*3*11 and all(len(v)==R and (v[:,0]==np.arange(1,R+1)).all() for v in D.values())
L=lambda s,n,k:D[s,n,k][:,1]
O=[];say=O.append;pc=lambda b:np.percentile(b,[2.5,97.5])
def table(head,rows):say('|'+'|'.join(head)+'|');say('|'+'---|'*len(head));O.extend('|'+'|'.join(map(str,r))+'|' for r in rows);say('')
rng=np.random.default_rng(1);W={(n,k):rng.multinomial(R,np.ones(R)/R,4000)/R for n in NS for k in LAWS}
M={(s,n,k):(L(s,n,k).mean(),W[n,k]@L(s,n,k)) for s in RULES+('spline','oracle') for n in NS for k in LAWS}
def ratios(s,n):return np.array([M[s,n,k][0]/M['spline',n,k][0] for k in LAWS]),np.array([M[s,n,k][1]/M['spline',n,k][1] for k in LAWS]).T
def crit(r):return np.median(r,-1),(r<=1.25).sum(-1),r.max(-1)
say(f'# Results of the third budget benchmark\n\nWritten by `report.py` from {R} draws per setting. See [SPEC.md](SPEC.md). `c cosine` has $x$, $x^2$ and at most $cn^{{1/3}}$ cosines, `4 mixed` is the mean of `4 cosine` and the string slope.\n\n## Decision\n\n$R$ is mean loss divided by the mean loss of the spline histogram. Intervals are 95% from a paired bootstrap.\n')
rows=[]
for s in(CAND,)+tuple(r for r in RULES if r!=CAND):
    ok=[];sure=[];part=[]
    for n in NS:
        a,b=ratios(s,n);p=crit(a);q=[pc(x) for x in crit(b)];g=p[0]<=1.10 and p[1]>=14 and p[2]<=1.5
        if n>100:ok.append(g);sure.append(q[0][1]<=1.10 and q[1][0]>=14 and q[2][1]<=1.5)
        part.append([s,n,f'{p[0]:.3f} ({q[0][0]:.3f}, {q[0][1]:.3f})',f'{p[1]} ({q[1][0]:.0f}, {q[1][1]:.0f})',f'{p[2]:.2f} ({q[2][0]:.2f}, {q[2][1]:.2f}), {NAME[int(a.argmax())+1]}','met' if g else 'not met',''])
    part[-1][-1]=('' if s==CAND else 'for reference: ')+('fails' if not all(ok) else 'passes' if all(sure) else 'inconclusive');rows+=part
table(['rule','$n$','median $R$ (at most 1.10)','laws with $R\\le1.25$ (at least 14)','largest $R$ (at most 1.50)','criteria','verdict'],rows)
for n in NS:
    say(f'## $R$ by law, $n={n}$\n\nLast column: share of draws in which `4 cosine` used all its cosines.\n');rows=[]
    for k in LAWS:rows.append([f'{k} {NAME[k]}']+[f'{M[s,n,k][0]/M["spline",n,k][0]:.2f}' for s in RULES]+[f'{M[s,n,k][0]:.4f}' for s in('spline','oracle')]+[f'{full.get(("4 full",n,k),0)/R:.2f}'])
    table(['law',*RULES,'spline loss','oracle loss','all used'],rows)
open('results.md','w').write('\n'.join(O))
S=('oracle','spline')+RULES
with gzip.GzipFile('draws.csv.gz','wb',mtime=0) as z:
    z.write(('law,n,rep,'+','.join(S)+'\n').encode())
    for k in LAWS:
        for n in NS:
            A=[L(s,n,k) for s in S]
            for r in range(R):z.write((f'{k},{n},{r+1},'+','.join('%.5g'%a[r] for a in A)+'\n').encode())
