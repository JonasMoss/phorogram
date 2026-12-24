from itertools import combinations
from fractions import Fraction as F
import numpy as np
from relaxed import solve_width, fit


def objective(count, knots, cuts):
    G, n = len(count), sum(count)
    h = []
    for i, j in zip(cuts, cuts[1:]):
        h.extend([F(G*sum(count[i:j]), n*(j-i))]*(j-i))
    cost = F(0)
    for i,end in zip(knots,knots[1:]):
        q = end-i
        v = h[i:i+q]
        moment = sum((2*j+1-q)*u for j, u in enumerate(v))
        cost += sum(u*u for u in v)-sum(v)**2/q-3*moment**2/q**3
    return cost/(2*G)


def check():
    rng = np.random.default_rng(1231)
    for it in range(500):
        G = int(rng.choice([6,8,9,10,12]))
        k = int(rng.choice([j for j in range(1,G+1) if G%j==0]))
        m = int(rng.integers(1, G+1))
        pin = it%3 == 0
        knots = list(range(0,G+1,G//k))
        if it>=300:
            knots = [0]+[j for j in range(1,G) if rng.random()<.35]+[G]
            k = len(knots)-1
        need = sum((j-i+m-1)//m for i,j in zip(knots,knots[1:])) if pin else (G+m-1)//m
        B = int(rng.integers(need, G+2))
        count = rng.integers(0, 10, size=G).tolist()
        if it%23==0:
            count = [1]*G
        pins = set(knots) if pin else {0,G}
        free = set(range(G+1))-pins
        paths = (sorted(pins.union(cuts)) for j in range(max(0,need-len(pins)+1),
                 min(B,G)-len(pins)+2) for cuts in combinations(free, j))
        best = min(objective(count,knots,path) for path in paths
                   if max(b-a for a,b in zip(path,path[1:]))<=m)
        score, cuts = solve_width(count,k,B,m,pin,knots if it>=300 else None)
        assert set(cuts)>=pins and np.diff(cuts).max()<=m and len(cuts)-1<=B
        assert abs(score-float(best))<1e-12 and objective(count,knots,cuts.tolist())==best, (it,k,B,m,pin,score,cuts,best)
    for n in (2, 125, 1000, 4096):
        x = rng.random(n)
        t,h = fit(x)
        assert np.allclose(np.diff(t)*h, np.histogram(x,t)[0]/n)
    print("500 rational exhaustive comparisons and four fits passed")


if __name__ == '__main__':
    check()
