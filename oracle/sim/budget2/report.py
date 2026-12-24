"""Tables and verdicts from the rows of run.sh. The decision rule is that of SPEC.md."""
import csv,glob,gzip,re,sys
import numpy as np
out=sys.argv[1];NS=(100,500,2000);LAWS=range(1,17);CAND=('cosine+x+x2','mixed+x+x2');RULES=('string','cosine','cosine+x+x2','mixed','mixed+x+x2')
NAME={int(a):b for a,b in re.findall(r'`(\d+)`=list\("([^"]+)"',open('laws.R').read())};assert len(NAME)==16
D={}
for f in glob.glob(out+'/rows_*'):
    if not f.endswith('.part'):
        for k,n,r,s,l,b in csv.reader(open(f)):D.setdefault((s,int(n),int(k)),[]).append((int(r),float(l),int(b)))
D={k:np.array(sorted(v)) for k,v in D.items()};R=len(D['spline',100,1]);assert len(D)==16*3*7 and all((v[:,0]==np.arange(1,R+1)).all() for v in D.values())
L=lambda s,n,k:D[s,n,k][:,1]
O=[];say=O.append;pc=lambda b:np.percentile(b,[2.5,97.5])
def table(head,rows):say('|'+'|'.join(head)+'|');say('|'+'---|'*len(head));O.extend('|'+'|'.join(map(str,r))+'|' for r in rows);say('')
rng=np.random.default_rng(1);W={(n,k):rng.multinomial(R,np.ones(R)/R,4000)/R for n in NS for k in LAWS}
M={(s,n,k):(L(s,n,k).mean(),W[n,k]@L(s,n,k)) for s in RULES+('spline','oracle') for n in NS for k in LAWS}
def ratios(s,t,n,ks=LAWS):return np.array([M[s,n,k][0]/M[t,n,k][0] for k in ks]),np.array([M[s,n,k][1]/M[t,n,k][1] for k in ks]).T
def crit(r):return np.median(r,-1),(r<=1.25).sum(-1),r.max(-1)
say(f'# Results of the second budget benchmark\n\nWritten by `report.py` from {R} draws per setting. See [SPEC.md](SPEC.md).\n\n## Decision\n\n$R$ is mean loss divided by the mean loss of the spline histogram. Intervals are 95% from a paired bootstrap.\n')
rows=[]
for s in RULES:
    ok=[];sure=[];part=[]
    for n in NS:
        a,b=ratios(s,'spline',n);p=crit(a);q=[pc(x) for x in crit(b)];g=p[0]<=1.10 and p[1]>=14 and p[2]<=1.5
        if n>100:ok.append(g);sure.append(q[0][1]<=1.10 and q[1][0]>=14 and q[2][1]<=1.5)
        part.append([s,n,f'{p[0]:.3f} ({q[0][0]:.3f}, {q[0][1]:.3f})',f'{p[1]} ({q[1][0]:.0f}, {q[1][1]:.0f})',f'{p[2]:.2f} ({q[2][0]:.2f}, {q[2][1]:.2f}), {NAME[int(a.argmax())+1]}','met' if g else 'not met',''])
    part[-1][-1]=('' if s in CAND else 'for reference: ')+('fails' if not all(ok) else 'passes' if all(sure) else 'inconclusive');rows+=part
table(['rule','$n$','median $R$ (at most 1.10)','laws with $R\\le1.25$ (at least 14)','largest $R$ (at most 1.50)','criteria','verdict'],rows)
say('## What the extra terms do\n\nGeometric mean over laws of the ratio of mean losses, with $x$ and $x^2$ against without.\n')
rows=[]
for s in('cosine','mixed'):
    for n in NS:
        row=[s,n]
        for ks in(range(1,9),range(9,17),LAWS):
            a,b=ratios(s+'+x+x2',s,n,ks);q=pc(np.exp(np.log(b).mean(-1)));row.append(f'{np.exp(np.log(a).mean()):.3f} ({q[0]:.3f}, {q[1]:.3f})')
        rows.append(row)
table(['slope','$n$','interior (1 to 8)','ends (9 to 16)','all'],rows)
for n in NS:
    say(f'## $R$ by law, $n={n}$\n');rows=[]
    for k in LAWS:rows.append([f'{k} {NAME[k]}']+[f'{M[s,n,k][0]/M["spline",n,k][0]:.2f}' for s in RULES]+[f'{M[s,n,k][0]:.4f}' for s in('spline','oracle')])
    table(['law',*RULES,'spline loss','oracle loss'],rows)
open('results.md','w').write('\n'.join(O))
S=('oracle','spline')+RULES
with gzip.GzipFile('draws.csv.gz','wb',mtime=0) as z:
    z.write(('law,n,rep,'+','.join(S)+'\n').encode())
    for k in LAWS:
        for n in NS:
            A=[L(s,n,k) for s in S]
            for r in range(R):z.write((f'{k},{n},{r+1},'+','.join('%.5g'%a[r] for a in A)+'\n').encode())
