import numpy as np,sys,collections
d=collections.defaultdict(dict);k=collections.defaultdict(dict)
for f in sys.argv[1:]:
    for l in open(f):
        a=l.split()
        if len(a)==4: d[a[0]][int(a[1])]=float(a[2]);k[a[0]][int(a[1])]=float(a[3])
rs=sorted({r for x in d.values() for r in x});ids=[i for i in d if len(d[i])==len(rs)]
A=np.array([[d[i][r] for r in rs] for i in ids]);K=np.array([[k[i][r] for r in rs] for i in ids]);n=len(ids);print('paths',n)
D=A[:,:-1]-A[:,1:];m=D.mean(0);se=D.std(0,ddof=1)/n**.5
print('r phi | phi(r)-phi(2r) se | local p | knots/unit, local exponent')
for j,r in enumerate(rs[:-1]):
    p='' if j+1>=len(m) else '%.3f +- %.3f'%(np.log2(m[j]/m[j+1]),np.std([np.log2(D[b,j].mean()/D[b,j+1].mean()) for b in np.random.default_rng(0).integers(0,n,(300,n))]))
    print(r,'%.4f'%A[:,j].mean(),'| %.5f %.5f |'%(m[j],se[j]),p,'| %.3f %.3f'%(K[:,j].mean(),np.log2(K[:,j+1].mean()/K[:,j].mean())))
print(rs[-1],'%.4f se %.4f'%(A[:,-1].mean(),A[:,-1].std()/n**.5),'%.3f'%K[:,-1].mean())
