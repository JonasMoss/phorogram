# Reads the output of implicit.cpp. For each rule: mean loss over the oracle's, for the best number of blocks (in brackets, chosen with f known), standard error of the ratio after the sign ~.
import sys,collections,math
d=collections.defaultdict(lambda:collections.defaultdict(list));name=['Beta(4,4)','two peaks','kink','jump']
for p in sys.argv[1:]:
    for l in open(p):
        s,k,n,w,L,c=l.split();d[int(s),int(k),int(n)][w].append(float(L))
print('The kink is at a block end for even m, the jump for multiples of 5. This flatters the rules there.')
for key in sorted(d):
    e=d[key];o=e['oracle'];N=len(o);O=sum(o)/N;out=[]
    for t in ('true','explicit','own-5','own-20','own-50'):
        a=t.split('-');f=[w for w in e if w.split('-')[0]==a[0] and w.split('-')[2:]==a[1:]]
        b=min(f,key=lambda w:sum(e[w]));r=sum(e[b])/N/O;se=math.sqrt(sum((x-r*y)**2 for x,y in zip(e[b],o))/N/(N-1))/O
        out.append(f"{t} {r:.2f} ~{se:.2f} ({b.split('-')[1]})")
    print(key[0],name[key[1]],f"n={key[2]:.0e}",f"N={N}",' | '.join(out))
