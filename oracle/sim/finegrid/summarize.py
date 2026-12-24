import sys, math
# summarize finegrid output: per block mean and standard error of columns
f=sys.argv[1]
blocks=[];cur=None
for line in open(f):
    if line.startswith('## '):
        cur={'tag':line[3:].strip(),'rows':[]};blocks.append(cur)
    elif line.startswith('#') or line.startswith('rep'): 
        if line.startswith('# n=') and cur is not None: cur['hdr']=line.strip()
        continue
    elif cur is not None and line.strip():
        cur['rows'].append([float(x) for x in line.split()])
cols=['m/J','dead','null','prot_tube','maxN']
idx={'m/J':2,'dead':6,'null':7,'prot_tube':9,'maxN':3}
print('%-34s %4s %14s %8s %8s %9s %6s'%('case','reps','m/J (se)','dead','null','protTube','maxN'))
for b in blocks:
    R=b['rows']
    if not R: continue
    k=len(R)
    def ms(c):
        x=[r[idx[c]] for r in R]; m=sum(x)/k; s=math.sqrt(sum((y-m)**2 for y in x)/max(1,k-1)/k); return m,s
    m,s=ms('m/J'); d,_=ms('dead'); nu,_=ms('null'); p,_=ms('prot_tube'); mx=max(r[3] for r in R)
    print('%-34s %4d %7.4f (%.4f) %8.4f %8.4f %9.4f %6d'%(b['tag'],k,m,s,d,nu,p,mx))
