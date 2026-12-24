"""Small numerical checks, including exhaustive enumeration of grid partitions."""
from practical import dp, fit, integrals, pilot, refine, loss, compress
import numpy as np

rng = np.random.default_rng(135)
for cells in range(2,11):
    for rep in range(8):
        x = rng.beta(2,3,100)
        t = np.arange(cells+1)/cells
        p = np.r_[0,np.cumsum(np.histogram(x,t)[0])/len(x)]
        v = pilot(x)
        g,sq = integrals(v,t)
        assert abs(g[-1]-1)<1e-12
        def direct(k):
            # Integrated squared error using separate bin masses.
            w=np.diff(t[k])
            h=np.diff(p[k])/w
            return sq + h@(h*w-2*np.diff(g[k]))
        k = dp(p,g)
        best = min(direct([0]+[i for i in range(1,cells) if mask & (1<<(i-1))]+[cells])
                   for mask in range(1<<(cells-1)))
        assert abs(best-loss(k,p,g,sq))<1e-12
        for path in ([0,cells], np.arange(cells+1), k):
            a = refine(path,p,g)
            assert best-1e-12 <= direct(a) <= direct(path)+1e-12
            b = compress(a,p,g,sq)
            assert direct(b) <= 1.05*direct(a)+1e-12
for x in ([0,1],[0,.5,.5,1],rng.random(501),rng.beta(2,2,10000)):
    edges,h=fit(x)
    assert edges[0]==0 and edges[-1]==1 and np.all(np.diff(edges)>0)
    np.testing.assert_allclose(h*np.diff(edges),np.histogram(x,edges)[0]/len(x),atol=1e-12)
print('72 exhaustive grid checks and four empirical mass checks passed.')
from experiment import sample
for name in ('linear','beta','wave','cusp'):
    x,F,f2=sample(name,1000,rng)
    for method in ('hybrid','split','split_move','exact_grid'):
        t,h=fit(x,budget=0,method=method)
        np.testing.assert_allclose(h*np.diff(t),np.histogram(x,t)[0]/len(x),atol=1e-12)
print('All four fit methods preserve the empirical masses on all four densities.')
