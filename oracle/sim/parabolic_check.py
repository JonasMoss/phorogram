"""Check exact active-radius intervals against brute force on small grids."""
from itertools import combinations
from random import Random

def all_parts(n):
    for k in range(n):
        for cuts in combinations(range(1,n),k):
            yield (0,)+cuts+(n,)

def data(p,w,h):
    B=Q=lo=0.
    hi=float('inf')
    for i,j in zip(p,p[1:]):
        a=(j-i)*h
        d=w[j]-w[i]
        B+=a**3/12
        Q+=d*d/a
        for k in range(i+1,j):
            q=h*h*(k-i)*(j-k)/2
            gap=w[k]-w[i]-d*(k-i)/(j-i)
            lo=max(lo,(q/gap)**2 if gap else float('inf'))
    for i,k,j in zip(p,p[1:],p[2:]):
        jump=(w[k]-w[i])/((k-i)*h)-(w[j]-w[k])/((j-k)*h)
        if jump:
            hi=min(hi,((j-i)*h/(2*jump))**2)
    return B,Q,lo,hi

def active(w,h):
    table={p:data(p,w,h) for p in all_parts(len(w)-1)}
    result=[]
    for p,(b,q,l,u) in table.items():
        if l>u: continue
        for other,(a,r,_,_) in table.items():
            if set(other)<=set(p) or set(p)<=set(other): continue
            if q<r: l=max(l,(b-a)/(r-q))
            elif q>r: u=min(u,(a-b)/(q-r))
            elif b>a: u=-1
        if l<u: result.append((l,u,b,q))
    result.sort()
    assert result[0][0]==0 and result[-1][1]==float('inf')
    for prev,nxt in zip(result,result[1:]):
        assert abs(prev[1]-nxt[0])<1e-7*(1+nxt[0])
    for lo,hi,b,q in result:
        x=lo+1 if hi==float('inf') else (lo+hi)/2
        best=min(a+x*r for a,r,_,_ in table.values())
        assert abs(b+q*x-best)<1e-8*(1+best)
    return len(result)

if __name__=='__main__':
    rng=Random(81923)
    count=0
    for n in range(2,10):
        for _ in range(25):
            w=[0.]
            for i in range(n): w.append(w[-1]+rng.gauss(0,1))
            w=[t-i*w[-1]/n for i,t in enumerate(w)]
            count+=active(w,1.)
    print('Checked 200 directions with',count,'active intervals')
