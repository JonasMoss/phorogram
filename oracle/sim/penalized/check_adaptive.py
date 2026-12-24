"""Independent brute-force tests of the trend search."""
from itertools import product
import numpy as np
from adaptive import trend, fit


def plans(L, start=0):
    if start == L:
        yield [L]
    for j in range(start+2, min(start+8,L)+1):
        for tail in plans(L,j):
            yield [start,*tail]


def cost(c,knots,k,price,cap):
    G,n = len(c),sum(c)
    h = G*c/n
    loss = 0.
    for i,j in zip(knots,knots[1:]):
        # Continuous L2 residual of the raw fine histogram, computed
        # from a midpoint least squares fit with within-cell correction.
        y = h[i:j]
        z = np.arange(j-i)+.5-(j-i)/2
        slope = (y@z)*12/(j-i)**3
        loss += (np.sum((y-y.mean()-slope*z)**2)+len(y)*slope**2/12)/G
        loss += price/n
        if i:
            r = min(i,G-i,G//(2*k))
            loss += min(cap/n,(h[i-r:i].mean()-h[i:i+r].mean())**2*r/(2*G))
    return loss


if __name__=='__main__':
    rng = np.random.default_rng(33)
    checks = 0
    for k,h in product((1,2,3),(1,2)):
        options = [np.array(p)*h for p in plans(4*k)]
        for _ in range(5):
            count = rng.integers(0,50,size=4*k*h)
            for fixed,price,cap in product((True,False),(0,6),(0,16)):
                knots = trend(count,k,fixed=fixed,charge=price,steep=cap)
                assert not fixed or len(knots)==k+1
                actual = cost(count,knots,k,price,cap)
                best = min(cost(count,p,k,price,cap) for p in options
                           if not fixed or len(p)==k+1)
                assert abs(actual-best)<1e-10
                checks += 1
    for n in (2,27,125,512,4096):
        x = rng.random(n)
        edges,heights,knots = fit(x)
        assert np.allclose(heights*np.diff(edges),np.histogram(x,edges)[0]/n)
        assert len(heights)**3<=n
    print(checks,'exhaustive comparisons and five fits passed')
