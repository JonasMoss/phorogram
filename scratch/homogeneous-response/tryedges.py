exec(open('/workspace/scanopt.py').read().split('for step in')[0])
from math import expm1,log
def explore(step,mm):
    counts=Counter()
    n=mm-step+1
    for j in range(1,n):counts[Q(max(0,step-j),step)**2]+=n-j
    ps=[]; p=0
    for j in range(440,0,-1):
        p=max(p,block(Q(j,8),counts,n))
        ps.append(float(p))
    for price in [4,5,6,7,8,8.35]:
        best=0
        for m in range(36,501,2):
            H=sum(-expm1(-m*pj) for pj in ps)/8
            # E max M Gaussian² ≤2log M+2 by union
            noise=(1-(2*log(m)+2)/(m-1))*(1-4/(m+1))
            for i in range(20,54):
                D=i/20
                cap=max(2.159-.352*min(5,price)+(2*min(5,price)-2*price)/D,1.824-.352*price)
                if H+noise > 2*price+cap*D+D**3/8+.005:
                    w=D*step/mm/(m+1)
                    if w>best:best=w; ans=(price,m,D,H,noise,best)
        if best:print(step,mm,ans)
for step,mm in [(5,30),(4,24),(4,16),(4,12),(3,9),(3,12)]:explore(step,mm)
