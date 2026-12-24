# usage: python3 tol.py A B : two outputs of adapt in test mode, same seeds, other tolerances. Mean differences per unit length.
import sys
def rd(f):
    d={}
    for l in open(f):
        t=l.split('|')[0].split()
        if len(t)==36: d[tuple(t[:3])]=[float(x) for x in t[4:]]
    return d
a,b=rd(sys.argv[1]),rd(sys.argv[2])
for j in sorted({int(k[2]) for k in a}):
    K=[k for k in a if k in b and int(k[2])==j]; n=len(K)
    m=lambda f:sum(f(a[k])-f(b[k]) for k in K)/n
    print(j,n,"cost %.2e kinks %.2e net kinks(1/8) %.2e paths with another chain %d"%(m(lambda x:x[0]+x[1]),m(lambda x:x[3]),m(lambda x:x[8]),sum(abs(a[k][3]-b[k][3])>1e-9 for k in K)))
