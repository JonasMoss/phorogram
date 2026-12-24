# The proved bounds of constant-c.md, section 4. Exact rational arithmetic with directed rounding for the lower bound.
from fractions import Fraction as F
from math import isqrt,exp,sqrt
R=10**20
def up(x): return F(isqrt(x.numerator*R*R//x.denominator)+1,R)      # sqrt, rounded up
def expup(x,n=60):                                                    # upper bound for exp(-x), x>0
    t=s=F(1)
    for k in range(1,n): t*=x/k; s+=t
    return 1/s                                                       # exp(x) >= partial sum
CL=F(30004,10**6); CU=F(4295,10**4); gam=F(5825,10**4)               # 0.030004 < C < 0.4295, gamma > 0.5825
N=2*CL/3
def beta(h,M,th):
    e1=expup(2*M*M)/(2*M); e2=expup(M*M)/(2*M)                       # E(K-M)^+ and the root of E((K-M)^+)^2
    tail=2*th*(e1+up(4*CU)*e2/h)
    return (N-up(N/h))/up(F(h))/M-tail/M
for th,name in ((F(1,2),"plain chain"),(F(3,2),"penalized chain")):
    b=max((beta(F(h),F(m,20),th),h,m/20) for h in range(120,320,10) for m in range(36,60))
    print(name,"beta >",float(b[0]),"at h,M =",b[1],b[2]," c >",float(2*gam*b[0]))
def fl(C,CU=.2262):
    N=2*C/3
    return max(((N-sqrt(N/h))/sqrt(h)-(exp(-2*M*M)/(2*M)+sqrt(4*CU)*exp(-M*M)/(2*M)/h))/M for h in range(5,200) for M in [x/50 for x in range(50,150)])
b=fl(.2075); print("with 0.2075 <= C <= 0.2262 (95% interval, not a proof): beta >",b," c >",2*.5825*b)
