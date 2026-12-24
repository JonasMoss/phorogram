"""Exhaustive trend comparisons using direct continuous L2 calculations."""
import numpy as np
from adaptive import trend
from check_adaptive import plans, cost


def extra(c,p,rule,r):
    y = np.asarray(c)*len(c)/sum(c)
    G = len(y)
    total = 0.
    if rule=='slope':
        for l,h in zip(p,p[1:]):
            t = np.arange(h-l)+.5-(h-l)/2
            beta = 12*(y[l:h]@t)/(h-l)**3
            # Project the error from averaging an affine function back onto
            # the centered linear basis, including within-cell variation.
            step = np.concatenate([np.full(len(t[i:i+r]),t[i:i+r].mean())
                                   for i in range(0,h-l,r)])
            norm = (h-l)**3/12
            total += beta**2*(norm-step@t)**2/norm/G
    else:
        for x in p[1:-1]:
            step = np.repeat([y[x-r:x].mean(),y[x:x+r].mean()],r)
            step -= step.mean()
            energy = step@step
            if rule=='residual':
                t = np.arange(2*r)+.5-r
                energy -= (step@t)**2*12/(2*r)**3
            total += energy/G
    return total


if __name__=='__main__':
    rng = np.random.default_rng(313)
    checks = 0
    for k in (1,2,3):
        choices = [np.array(p)*2 for p in plans(4*k)]
        for _ in range(4):
            c = rng.integers(0,40,8*k)
            for rule in ('slope','haar','residual'):
                r = 3 if rule=='slope' else 2
                opts = dict(hidden=r) if rule=='slope' else dict(
                    radius=r,weight=.25 if rule=='residual' else 1.,steep=np.inf)
                p = trend(c,k,**opts)
                def score(q):
                    return cost(c,q,k,6,0)+extra(c,q,rule,r)
                assert abs(score(p)-min(map(score,choices)))<1e-10
                checks += 1
    print(checks,'geometric trend checks passed')
