from math import expm1,exp,sqrt,log,pi
from collections import Counter
def frac(x,k):
    y=0
    for i in range(k,0,-1): y=i/(x+y)
    return x/(x+y)

def bivariate(z,r):
    return exp(-z/(1+r))*(1+r)**2/(pi*z*sqrt(1-r*r))*frac(sqrt(2*z/(1+r)),6)*frac(sqrt(z*(1-r)/(1+r)),6)
def explore(step,mm,lens):
    idx=[(j,k) for k in lens for j in range(mm-k+1)]
    counts = Counter(max(0,min(a+b,x+y)-max(a,x))/sqrt(b*y) for i,(a,b) in enumerate(idx) for (x,y) in idx[:i])
    ps=[]; p=0
    for j in range(48*16,0,-1):
        z=j/16
        p=max(p,len(idx)*sqrt(2/(z*pi))*exp(-z/2)*frac(sqrt(z),5)-sum(n*(bivariate(z,r)+bivariate(z,-r)) for r,n in counts.items()))
        ps.append(p)
    Hs=[sum(-expm1(-m*pj) for pj in ps)/16 for m in range(501)]
    for price in [2.6,2.75,3,3.5,4,4.5,5,6,7,8,8.35]:
        best=0
        for m in range(16,211):
            H=Hs[m]
            noise=(1-(2*log(m)+2)/(m-1))*(1-4/(m+1))
            for i in range(20,54):
                D=i/20
                cap={2.6:.943,2.75:.884,3:.788,3.5:.600,4:.418,4.5:.241,5:.069}.get(price,1.824-.352*price)
                if H+noise > 2*price+cap*D+D**3/8+.008:
                    w=D*step/mm/(m+1)
                    if w>best:best=w; ans=(price,m,D,H,noise,best)
        if best and best>data[price][0]:data[price]=best,(step,mm,lens,ans)
data={p:[0] for p in [2.6,2.75,3,3.5,4,4.5,5,6,7,8,8.35]}
for step in [2,3,4,5,6]:
 for bsize in (2,3,4,6,8):
    for lens in [[step]]:
        explore(step,step*bsize,lens)
 print(step,*list(data.values()),sep='\n')
