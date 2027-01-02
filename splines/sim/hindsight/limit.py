"""Compare limit.txt (columns: density, n, grid G, mean loss, standard error, cells) with C* J_2 n^(-4/5), C* = 0.324."""
import math
def I(g,N=200000): return sum(g((i+.5)/N) for i in range(N))/N
z=2/(1-math.exp(-2));f={0:lambda x:140*(x*(1-x))**3,1:lambda x:3*x*x,2:lambda x:z*math.exp(-4*abs(x-.5))}
d={0:lambda x:140*abs(6*x*(1-x)*(1-5*x+5*x*x)),1:lambda x:6,2:lambda x:16*f[2](x)}
J={k:I(lambda x:(f[k](x)**2*d[k](x))**.4) for k in f}
for l in open('limit.txt'):
    k,n,G,L,se,m=l.split();k=int(k);n=int(n);a=.324*J[k]*n**-.8
    print(['beta(4,4)','3x^2     ','kink     '][k],f'n={n:<8} G={G:<5} loss/(C* J2 n^-.8)={float(L)/a:.3f} ({float(se)/a:.3f})  cells {m}  grid places per natural length {int(G)/J[k]/n**.2:.0f}')
