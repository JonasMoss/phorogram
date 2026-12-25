"""First three harmonics of the profile of the middle rule, from its recursion (notes/greedy-period.md)."""
import math
def C(l,k=14):
    x=l/2**k; c=1/x+x*x/12
    for i in range(k):
        x=2*x; t=x**1.5/4
        p=math.erf(t/2**.5); d=2*t*math.exp(-t*t/2)/math.sqrt(2*math.pi)
        c=(1-p)*(1/x+x*x/12)+p*c-d/x
    return c
N=256; v=[C(32*2**(i/N)) for i in range(N)]
for k in (1,2,3):
    a,b=(sum(v[i]*g(2*math.pi*k*i/N) for i in range(N))*2/N for g in (math.cos,math.sin))
    print(k,"%.4g %.4g amplitude %.4g"%(a,b,math.hypot(a,b)))
print("mean %.5f"%(sum(v)/N))
