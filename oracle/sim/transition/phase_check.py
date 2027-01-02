"""Exact checks for the fixed-endpoint and phase calculations, standard library."""
from fractions import Fraction as F
from itertools import product
from random import Random
from math import exp, isqrt

def edges(gaps):
    t = [0]
    for k in gaps:
        t.append(t[-1] + k)
    return [(i, j) for j in t for i in t if i < j]

def free(gaps, z, U):
    dp = {0: (0, 0)}
    for i, j in edges(gaps):
        k = j-i
        x = k*(U-z*(i+j)/2)
        value = dp[i][0]+z*z*k**3/12+(x-round(x))**2/k
        dp[j] = min(dp.get(j,(float('inf'),0)),(value,dp[i][1]+1))
    return dp[sum(gaps)][1]

def constrained(gaps, z, A):
    """Full integer recursion. The direct path bounds every optimal residual."""
    T = sum(gaps)
    U = F(A,T)+z*T/2
    cap = z*z*T**3/12
    dp = {0: {0: (F(0),0)}}
    for i,j in edges(gaps):
        k = j-i
        ideal = k*(U-z*(i+j)/2)
        target = dp.setdefault(j,{})
        radius = isqrt(int(k*cap))+1
        for m in range(round(ideal)-radius,round(ideal)+radius+1):
            cost = z*z*k**3/12+(m-ideal)**2/k
            for offset,(prev,cnt) in dp[i].items():
                if cost+prev<=cap:
                    a = offset+m
                    target[a] = min(target.get(a,(cap,T+1)),(cost+prev,cnt+1))
    return dp[T][A]

def check_endpoint():
    # Compare with exact separable resource allocation when z > 1/2.
    # Splitting to all elementary gaps never increases cost in this range.
    cases = 0
    for z in [F(2,3), F(5,7), F(9,8)]:
        for g in product((1,2),repeat=3):
            T = sum(g)
            for A in range(T):
                v,c = constrained(g,z,A)
                U = F(A,T)+z*T/2
                y = [k*(U-z*(i+F(k,2))) for i,k in zip([0,g[0],sum(g[:2])],g)]
                # Test an explicit feasible correction of the freely rounded path.
                m = list(map(round,y))
                d = A-sum(m)
                best = g.index(max(g))
                def cost():
                    return sum(z*z*k**3/12+(a-b)**2/k for k,a,b in zip(g,m,y))
                unc = cost()
                m[best] += d
                assert unc <= v <= cost() <= unc+F(d*d+abs(d),max(g))
                assert constrained(g,z,A+T)==(v,c)
                cases += 1
    print(cases,"endpoint correction and shift checks passed")

def checks():
    rng = Random(747)
    for _ in range(1000):
        k = [rng.randrange(1,7) for _ in range(rng.randrange(1,8))]
        B = rng.randrange(25,100)
        l = [B*h+rng.randrange(-10,10) for h in k]
        theta = F(rng.randrange(1,5),B**3)
        raw = exact = 0
        i = x = 0
        for h, w in zip(k,l):
            m = w-B*h
            raw += F(h*h,w)-theta*h*(2*x+w)
            exact += F(m*m*B,w)+theta*B**3*m*(2*i+h)
            i += h
            x += w
        assert raw*B**3-exact == B**2*i-B*(x-B*i)+theta*B**3*(B*i*i-2*i*x)
    # Enumerate local partitions by DP, including phase-boundary ties.
    z = F(2,3)
    for g in product((1,2,3),repeat=5):
        for u in (F(1,6), F(1,6)+F(1,100), F(1,6)-F(1,100)):
            # Explicit matching, skipping the second edge of a chosen pair.
            i = saved = j = 0
            while j<len(g):
                if g[j:j+2]==(1,1) and F(1,6) <= (u-z*(i+F(1,2)))%1 <= F(1,2):
                    saved += 1
                    i += 2
                    j += 2
                else:
                    i += g[j]
                    j += 1
            assert free(g,z,u)==len(g)-saved
    p=exp(-1)
    print("1000 exact changes of variables and 729 rational phase checks passed")
    print("z=2/3, generic and resonant",1-p*p/3,1-(2*p*p-p**3)/3)

if __name__=='__main__':
    checks()
    check_endpoint()
