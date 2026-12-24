"""Independent deleted fits, plus exhaustive n=8 multinomial expectations."""
from math import factorial
from fractions import Fraction as F
import numpy as np
from adaptive import trend
from rank_one import design
from search_df import groups, search_df
from check_price import features


def slow(c):
    G,n = len(c),sum(c)-1
    out = 0.
    models = {}
    for j in np.flatnonzero(c):
        d = c.copy()
        d[j] -= 1
        x = np.repeat((np.arange(G)+.5)/G,d)
        _,k,_,B,K = design(x,1)
        b = 2**(min(B,K).bit_length()-1)
        k = min(k,b//2)
        M = tuple(trend(d.tolist(),k,radius=G//b,steep=np.inf))
        models.setdefault((k,M),[]).append(j)
        v = features(G,M)
        a = d@v/n
        correction = np.repeat(v,d,axis=0).var(0,ddof=1).sum()
        out += c[j]*(n*((a-v[j])@a)-correction)/(n+1)
    return models,out


def compositions(n,g):
    if g==1:
        yield (n,)
    else:
        for x in range(n+1):
            for tail in compositions(n-x,g-1):
                yield (x,*tail)


def probability(c,p):
    w = F(factorial(sum(c)))
    for a,b in zip(c,p):
        w *= b**a/factorial(a)
    return w


def exhaustive(p):
    # n=8, G=4. Compute both candidate scores and the expected gap
    # entirely in rationals, then compare to the 9-draw deletion estimator.
    n = 8
    kernels = [[[F(4,q)*(1+F(3*(2*(i%q)+1-q)*(2*(j%q)+1-q),q*q))
                 if i//q==j//q else F(0) for j in range(4)] for i in range(4)]
               for q in (4,2)]
    ans = freq = F(0)
    for c in compositions(n,4):
        w = probability(c,p)
        values = []
        for split,K in enumerate(kernels):
            A = [sum(a*b for a,b in zip(c,row))/n for row in K]
            E = sum(a*b for a,b in zip(c,A))/n
            D = sum(c[i]*K[i][i] for i in range(4))/n
            fee = F(6,n)+F((sum(c[:2])-sum(c[2:]))**2,n*n)
            score = -E+split*fee
            gap = n*(E-sum(a*b for a,b in zip(p,A))-(D-E)/(n-1))
            values.append((score,gap))
        win = int(values[1][0]<=values[0][0])
        freq += w*win
        ans += w*values[win][1]
    est = sum(float(probability(c,p))*search_df(c).sum() for c in compositions(n+1,4))
    print('split probability',freq,'search df',ans,float(ans),'deletion',est)
    assert abs(float(ans)-est)<1e-12
    if p[2:]==[0,0]:
        assert ans==27*p[0]*(1-p[0])**8


if __name__=='__main__':
    exhaustive([F(1,9),F(8,9),F(0),F(0)])
    exhaustive([F(1,4)]*4)
    exhaustive([F(i,10) for i in (1,2,3,4)])
    rng = np.random.default_rng(1223)
    switches = 0
    for n,G in [(125,16),(1000,64),(4096,64),(32768,128)]:
        for _ in range(12):
            x = np.arange(G)+.5
            p = (1+rng.uniform(0,.9)*np.cos(x*4*np.pi/G))/G
            c = rng.multinomial(n+1,p)
            models,val = slow(c)
            assert models==groups(c),(n,c,models,groups(c))
            assert abs(search_df(c).sum()-val)<1e-7
            switches += len(models)>1
    print('48 direct refit checks passed,',switches,'with switches')
