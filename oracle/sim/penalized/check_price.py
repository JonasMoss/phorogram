"""Check the block price with individual observations and exhaustive samples."""
from itertools import product
import numpy as np
from adaptive import trend
from check_adaptive import plans
from price_study import diagnostics


def features(G,knots):
    x = (np.arange(G)+.5)/G
    cols = []
    for a,b in zip(knots,knots[1:]):
        w = (b-a)/G
        mask = (a/G <= x)&(x < b/G)
        cols.extend([mask/np.sqrt(w),mask*(x-(a+b)/(2*G))*np.sqrt(12/w**3)])
    return np.array(cols).T


def score(c,p,r):
    X = np.repeat(features(len(c),p),c,axis=0)
    val = -np.sum(X.mean(0)**2)+2*X.var(axis=0,ddof=1).sum()/len(X)
    for i in p[1:-1]:
        diff = sum(c[i-r:i])-sum(c[i:i+r])
        val += (diff/len(X))**2*len(c)/(2*r)
    return val


if __name__=='__main__':
    truth = np.array([.1,.2,.3,.4])
    for p in ([0,4],[0,1,4],[0,2,4],[0,1,2,3,4]):
        phi = features(4,p)
        error = 0.
        for sample in product(range(4),repeat=4):
            c = np.bincount(sample,minlength=4)
            z = phi[list(sample)]
            est = -np.sum(z.mean(0)**2)+2*z.var(axis=0,ddof=1).sum()/4
            risk = np.sum((z.mean(0)-truth@phi)**2)-np.sum((truth@phi)**2)
            opt,corr = diagnostics(c,truth,p)
            assert abs(corr-2*z.var(axis=0,ddof=1).sum())<1e-10
            error += truth[list(sample)].prod()*(est-risk)
        assert abs(error)<1e-12
    rng = np.random.default_rng(28)
    for k,h,r in product((1,2,3),(1,2),(1,2)):
        options = [np.array(p)*h for p in plans(4*k)]
        for _ in range(4):
            c = rng.integers(0,9,4*k*h)
            p = trend(c,k,charge='ure',radius=r,steep=np.inf)
            assert abs(score(c,p,r)-min(score(c,q,r) for q in options))<1e-10
    print('4 exact expectation checks and 48 exhaustive partition checks passed')
