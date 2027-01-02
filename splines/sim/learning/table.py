# Reads the output of learn.cpp from the files given. Prints mean loss divided by the mean loss of the oracle, with a standard error of the ratio, and mean cells.
import sys,collections,math
d=collections.defaultdict(lambda:collections.defaultdict(list));cells=collections.defaultdict(list)
for p in sys.argv[1:]:
    for l in open(p):
        s,k,n,w,L,c=l.split();d[int(s),int(k),int(n)][w].append(float(L));cells[int(s),int(k),int(n),w].append(int(c))
name=['Beta(4,4)','two peaks','kink','jump'];cols=['fixed','oracle','smooth','by-smooth','tree','by-tree','fit','var']
print('ratio of mean losses to the oracle, standard error in brackets, mean number of cells after the slash. fit, var = the best of the prices for this row')
for key in sorted(d):
    e=d[key];o=e['oracle'];m=len(o);O=sum(o)/m;out=[]
    for w in cols:
        if w in('fit','var'):w=min((x for x in e if x.startswith(w)),key=lambda x:sum(e[x]))
        a=e[w];r=sum(a)/m/O;se=math.sqrt(sum((x-r*y)**2 for x,y in zip(a,o))/m/(m-1))/O
        out.append(f"{w} {r:.2f} ({se:.2f})"+(f" /{sum(cells[key+(w,)])/m:.0f}" if sum(cells[key+(w,)]) else ''))
    print(key[0],name[key[1]],f"n={key[2]:.0e}",f"N={m}",f"oracle={O:.3e}",' | '.join(out))
