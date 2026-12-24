"""Tables and verdicts from the rows of run.sh. The decision rule is that of SPEC.md."""
import glob,sys
import numpy as np
out=sys.argv[1];LAWS=[1,2,3,4,6,7,8,9,11,12,13,14];DIAG={101:'wave',102:'shifted wave',103:'uniform',104:'rising'}
NS=(100,500,2000);CAND=('adaptive residual','string slope','mixed slope')
raw={}
for f in glob.glob(out+'/rows_*'):
    if f.endswith('.part'):continue
    for l in open(f):
        k,n,r,lam,s,L,b,w,g,ms=l.split(',')
        raw.setdefault((lam,s,int(n),int(k)),[]).append((int(r),float(L),int(b),float(w),int(g),float(ms)))
D={}
for k,v in raw.items():
    v=np.array(sorted(v));assert (v[:,0]==np.arange(1,len(v)+1)).all(),k;D[k]=v
R=max(len(v) for v in D.values());bad=[k for k,v in D.items() if len(v)!=R];assert not bad,bad
def L(s,n,k,lam='1'):return D[lam,s,n,k][:,1]
names=[s for s in('spline','cosine slope',*CAND,'block residual','equal bins')]
for (lam,s,n,k),v in D.items():                    # the oracle is a lower bound on its own grid
    if lam!='free' and s not in('equal bins',) and 'native' not in s:assert (v[:,1]>=L('oracle',n,k,lam)-1e-9).all(),(lam,s,n,k)
O=[];say=lambda *a:O.append(' '.join(map(str,a)))
rng=np.random.default_rng(1);BOOT=4000
def crit(r):return np.median(r,axis=-1),(r<=1.25).sum(-1),r.max(-1)
def decide(s,lam='1'):
    res=[]
    for n in NS:
        r=np.array([L(s,n,k,lam).mean()/L('spline',n,k,lam).mean() for k in LAWS])
        bs=np.empty((BOOT,12))
        for j,k in enumerate(LAWS):
            w=rng.multinomial(R,np.ones(R)/R,BOOT)/R;bs[:,j]=(w@L(s,n,k,lam))/(w@L('spline',n,k,lam))
        p=crit(r);q=[np.percentile(c,[2.5,97.5]) for c in crit(bs)]
        ok=[p[0]<=1.10,p[1]>=10,p[2]<=1.5];sure=[q[0][1]<=1.10,q[1][0]>=10,q[2][1]<=1.5]
        res.append((n,p,q,ok,sure))
    d=[x for x in res if x[0]>100]
    return res,('fails' if not all(all(x[3]) for x in d) else 'passes' if all(all(x[4]) for x in d) else 'inconclusive')
def table(rows,head):
    say('|'+'|'.join(head)+'|');say('|'+'---|'*len(head));[say('|'+'|'.join(map(str,r))+'|') for r in rows];say()
f2=lambda z:f'{z:.2f}'
say(f'# Results of the bin budget benchmark\n\nWritten by `report.py` from {R} draws per setting. See [SPEC.md](SPEC.md) and [README.md](README.md).\n')
say('## Decision, $\\lambda=1$\n\n$R$ is mean loss divided by the mean loss of the spline histogram. Intervals are 95% from a paired bootstrap.\n')
rows=[]
for s in CAND:
    res,v=decide(s)
    for n,p,q,ok,_ in res:rows.append([s,n,f'{p[0]:.3f} ({q[0][0]:.3f}, {q[0][1]:.3f})',f'{p[1]} ({q[1][0]:.0f}, {q[1][1]:.0f})',f'{p[2]:.2f} ({q[2][0]:.2f}, {q[2][1]:.2f})','stress test only: '+('ok' if all(ok) else 'not met') if n==100 else 'ok' if all(ok) else 'not met',v if n==2000 else ''])
table(rows,['candidate','$n$','median $R$ (at most 1.10)','laws with $R\\le1.25$ (at least 10)','largest $R$ (at most 1.50)','criteria','verdict'])
for n in NS:
    say(f'## $R$ by law, $\\lambda=1$, $n={n}$\n\nIn brackets the mean paired difference in loss divided by its standard error. Last columns: mean loss of the spline histogram and of the best histogram on the grid.\n')
    rows=[]
    for k in LAWS+list(DIAG):
        b=L('spline',n,k);row=[DIAG.get(k,k)]
        for s in('cosine slope',*CAND,'block residual','equal bins'):
            a=L(s,n,k);d=a-b;se=d.std(ddof=1)/R**.5;row.append(f'{a.mean()/b.mean():.2f} ({d.mean()/se if se else 0:+.0f})')
        rows.append(row+[f'{b.mean():.4f}',f'{L("oracle",n,k).mean():.4f}'])
    table(rows,['law','cosine slope',*CAND,'block residual','equal bins','spline loss','oracle loss'])
say('## Summary over the 12 laws\n\nGeometric mean and largest value over laws of mean loss divided by mean oracle loss at the same budget, median over laws of the excess $n^{2/3}(\\text{loss}-\\text{oracle})$, the largest over laws of the 95th percentile of the loss divided by that of the spline histogram, mean number of bins, share of draws with a fallback or forced equal bins, median time in ms.\n')
rows=[]
for lam in('0.5','1','2','1 (256 cells)'):
    for n in NS:
        for s in names:
            if (lam,s,n,1) not in D:continue
            q=np.array([L(s,n,k,lam).mean()/L('oracle',n,k,lam).mean() for k in LAWS])
            ex=np.median([n**(2/3)*(L(s,n,k,lam)-L('oracle',n,k,lam)).mean() for k in LAWS])
            t=max(np.percentile(L(s,n,k,lam),95)/np.percentile(L('spline',n,k,lam),95) for k in LAWS)
            A=np.concatenate([D[lam,s,n,k] for k in LAWS])
            rows.append([lam,n,s,f2(np.exp(np.log(q).mean())),f2(q.max()),f2(ex),f2(t),f'{A[:,2].mean():.1f}',f'{A[:,4].mean():.2f}',f'{np.median(A[:,5]):.2g}'])
table(rows,['$\\lambda$','$n$','rule','geo. mean','largest','excess','95th pct.','bins','fallback','ms'])
say('## The residual rules on their own dyadic grid (16 cells for $n=100,500$, 64 for $n=2000$)\n\n$R$ against the spline histogram on 128 cells: median, number of laws with $R\\le1.25$, largest.\n')
rows=[]
for s in('adaptive residual native','block residual native'):
    for lam in('0.5','1','2'):
        for n in NS:
            r=np.array([L(s,n,k,lam).mean()/L('spline',n,k,lam).mean() for k in LAWS]);rows.append([s,lam,n,f2(np.median(r)),(r<=1.25).sum(),f2(r.max())])
table(rows,['rule','$\\lambda$','$n$','median','at most 1.25','largest'])
say('## No limit on the number of bins\n\nMean loss divided by the mean loss of the best histogram on the fine grid of `../slope/duel`. The taut string has heights equal to the counts.\n')
rows=[]
for n in NS:
    for s in('string slope','mixed slope','cosine slope','taut string','Freedman-Diaconis'):
        r=np.array([L(s,n,k,'free').mean()/L('oracle',n,k,'free').mean() for k in LAWS]);rows.append([n,s,f2(np.exp(np.log(r).mean())),f2(r.max()),f'{np.mean([D["free",s,n,k][:,2].mean() for k in LAWS]):.1f}',f'{np.mean([D["free","oracle",n,k][:,2].mean() for k in LAWS]):.1f}'])
table(rows,['$n$','rule','geo. mean','largest','bins','bins of the oracle'])
say('## Worst relative mean losses, $\\lambda=1$, $n\\ge500$\n')
bad=sorted(((L(s,n,k).mean()/L('spline',n,k).mean(),s,k,n) for s in CAND for n in NS[1:] for k in LAWS),reverse=True)[:6]
table([[s,k,n,f2(r),f2(D['1',s,n,k][:,4].mean()),f2(D['1',s,n,k][:,3].mean()),f2(D['1','oracle',n,k][:,3].mean())] for r,s,k,n in bad],['rule','law','$n$','$R$','fallback','longest bin','longest of the oracle'])
open('results.md','w').write('\n'.join(O))
import gzip
keys=sorted({(l,s) for l,s,_,_ in D})
with gzip.GzipFile('draws.csv.gz','wb',mtime=0) as z:
    z.write(('law,n,rep,'+','.join(f'{s} [{l}]' for l,s in keys)+'\n').encode())
    for k in LAWS+list(DIAG):
        for n in NS:
            M=[D[l,s,n,k][:,1] for l,s in keys]
            for r in range(R):z.write((f'{k},{n},{r+1},'+','.join('%.5g'%m[r] for m in M)+'\n').encode())
