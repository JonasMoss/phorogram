"""Mean loss over the mean loss of the oracle, same samples. For own and eps the best number of blocks (and parts) in hindsight of the density, as in ../../../sim/learning/implicit.txt."""
import sys,collections,math
D=collections.defaultdict(list)
for l in open(sys.argv[1]):
    s,k,n,w,L,c=l.split(); D[int(s),int(k),int(n)].append((w,float(L)))
for key in sorted(D):
    R=collections.defaultdict(list); ch=collections.Counter()
    for w,L in D[key]:
        if w.startswith('chosen'): ch[w[6:]]+=1
        else: R[w].append(L)
    o=R['oracle']; N=len(o); mo=sum(o)/N
    def r(w):
        m=sum(R[w])/N; sd=math.sqrt(sum((a/mo-m/mo*b/mo)**2 for a,b in zip(R[w],o))/N/max(1,N-1)); return m/mo,sd,w
    row=[min(r(w) for w in R if w.startswith(p)) for p in ('own','eps')]+[r(w) for w in ('auto1','auto4') if w in R]
    print('s=%d'%key[0],['Beta(4,4)','two peaks'][key[1]],'n=%.0e'%key[2],'N=%d'%N,' | '.join('%s %.2f ~%.2f'%(w,m,e) for m,e,w in row),'| m-t',', '.join('%s (%d)'%x for x in ch.most_common(4)))
