import sys, math, re
# markdown table of m/J by n and gamma from finegrid outputs (several files)
data={}
for f in sys.argv[1:]:
    cur=None
    for line in open(f):
        if line.startswith('## '):
            mm=re.match(r'## n=(\d+) gamma=([\d.]+) G=(\d+)',line); cur=(int(mm.group(1)),mm.group(2)); data[cur]=[]
        elif line.startswith('#') or line.startswith('rep') or not line.strip(): continue
        elif cur is not None: data[cur].append([float(x) for x in line.split()])
ns=sorted(set(k[0] for k in data)); gs=sorted(set(k[1] for k in data))
print('| $n$ | '+' | '.join('$\\gamma=%s$'%g for g in gs)+' |')
print('|---|'+'---|'*len(gs))
for n in ns:
    cells=[]
    for g in gs:
        R=data.get((n,g),[])
        if not R: cells.append('-'); continue
        k=len(R); x=[r[2] for r in R]; m=sum(x)/k; s=math.sqrt(sum((y-m)**2 for y in x)/max(1,k-1)/k)
        d=sum(r[6] for r in R)/k; nu=sum(r[7] for r in R)/k
        cells.append('%.3f (%.3f), %d; %.2f / %.2f'%(m,s,k,d,nu))
    print('| %d | '%n+' | '.join(cells)+' |')
