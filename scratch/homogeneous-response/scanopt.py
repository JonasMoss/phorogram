from pathlib import Path
src=Path('oracle/sim/homogeneous/check-bin-response.py').read_text()
exec(src[:src.index('H = scan_lower')])
for step in (4,5,6,7,8,9,10):
 for u in (1,):
    length=step*6
    idx=[(j,k) for k in range(step,step+u) for j in range(length-k+1)]
    counts = Counter(Q(max(0,min(a+b,x+y)-max(a,x))**2,b*y) for i,(a,b) in enumerate(idx) for (x,y) in idx[:i])
    ps=[]; p=0
    for j in range(440,0,-1):
        p=max(p,block(Q(j,8),counts,len(idx)))
        ps.append(float(p))
    import math
    def test(M):
        H=sum(-math.expm1(-M*pj) for pj in ps)/8
        # lower bound on noise retained via expected fraction of 2 missing blocks, harmonic averaging
        noise=(1-16/(M-1))*(1-4/(M+2))
        D=2.28
        return H+noise-(16.7 + (1.824-.352*8.35)*D+D**3/8),H,noise
    m=next(m for m in range(60,2000) if test(m)[0]>0)
    print(step,u,m,2.28/(m+2)/6,test(m))
