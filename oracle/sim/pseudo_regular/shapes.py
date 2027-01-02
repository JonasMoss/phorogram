"""Paired pseudo-regular histogram comparisons on [0,1]."""
import numpy as np
from scipy.special import ndtr, ndtri
from scipy.integrate import quad
from runs import fit_blocks, heights, block_table, allocate, counts

class Mixture:
    def __init__(self, parts):
        self.p = np.array(parts)
        self.base = 1-self.p[:,0].sum()
        assert self.base >= 0
    def cdf(self, x):
        result = self.base*x
        for w,m,s in self.p:
            lo = ndtr(-m/s)
            result = result+w*(ndtr((x-m)/s)-lo)/(ndtr((1-m)/s)-lo)
        return result
    def pdf(self, x):
        result = self.base
        for w,m,s in self.p:
            result += w*np.exp(-.5*((x-m)/s)**2)/(s*np.sqrt(2*np.pi)*(ndtr((1-m)/s)-ndtr(-m/s)))
        return result
    def sample(self, rng, n):
        x = rng.random(n)
        u = rng.random(n)
        a = 0.
        for w,m,s in self.p:
            use = (u>=a)&(u<a+w)
            lo = ndtr(-m/s)
            x[use] = m+s*ndtri(lo+(ndtr((1-m)/s)-lo)*x[use])
            a += w
        return x

class Quadratic:
    def pdf(self, x): return 3*x*x
    def cdf(self, x): return x**3
    def sample(self, rng, n): return np.cbrt(rng.random(n))

shapes = dict(quadratic=Quadratic(),
              bell=Mixture([(1.,.5,.16)]),
              twins=Mixture([(.45,.27,.085),(.45,.71,.085)]),
              spike=Mixture([(.15,.417,.014)]),
              shoulder=Mixture([(.56,.31,.19),(.28,.43,.037)]))

def best_regular(model,n):
    best = np.inf
    k = 1
    square = quad(lambda x:model.pdf(x)**2,0,1,epsabs=1e-12,epsrel=1e-12)[0]
    while (k-square)/n < best:
        masses = np.diff(model.cdf(np.linspace(0,1,k+1)))
        risk = square+k/n-(1+1/n)*k*(masses@masses)
        if risk < best:
            best, d = risk, k
        k += 1
    return square,d,best

def grid_oracle(model,x,t):
    # Same charged restarts as the length 8 fit. True loss on its grid.
    blocks = t//8
    g = t*4
    cum = np.r_[0,counts(x,g).cumsum()]/len(x)
    true = model.cdf(np.arange(g+1)/g)
    tables = []
    for k in range(blocks):
        i,j = np.indices((33,33))+32*k
        p = cum[j]-cum[i]
        tables.append(block_table(p*(p-2*(true[j]-true[i]))*g/np.maximum(j-i,1)))
    _,paths = allocate(tables,t//2)
    edges = np.array([0]+[32*b+j for b,path in enumerate(paths) for j in path[1:]])/g
    return edges,heights(x,edges)

def experiment(key,n,reps,seed):
    model = shapes[key]
    rng = np.random.default_rng(seed)
    t = round(np.cbrt(n))
    square,d,best = best_regular(model,n)
    edges = np.linspace(0,1,d+1)
    data = []
    for _ in range(reps):
        x = model.sample(rng,n)
        row = [(edges,heights(x,edges))]
        for h in [8,4,2]:
            row.append(fit_blocks(x,.5,h,4*h))
        row.append(grid_oracle(model,x,t))
        data.append([(t*t*(square + y @ (np.diff(e)*y-2*np.diff(model.cdf(e)))),
                      len(y),1+np.count_nonzero(abs(np.diff(np.diff(e)))>1e-12)) for e,y in row])
    a = np.array(data)
    assert np.all(a[:,4,0,None] <= a[:,1:4,0]+1e-8)
    assert np.all(a[:,1:,2] <= t//2)
    for j,name in enumerate(['regular','H8','H4','H2','oracle']):
        y = a[:,j,0]
        diff = y-a[:,0,0]
        se = lambda z: z.std(ddof=1)/np.sqrt(reps)
        yield (key,n,reps,seed,name,d,*[round(v,7) for v in
               [best*t*t,y.mean(),se(y),diff.mean(),se(diff),*a[:,j,1:].mean(axis=0)]])

if __name__ == '__main__':
    import sys
    print('shape n reps seed method regular_d exact_regular risk se diff se_diff bins runs')
    for n,reps in [(4096,160),(32768,120)]:
        for i,key in enumerate(shapes):
            for row in experiment(key,n,reps,n+300+i):
                print(*row,flush=True)
