import itertools
import numpy as np
from runs import block_table, allocate, fit, fit_grid, heights

rng = np.random.default_rng(175)
def partitions(n):
    for mask in range(1 << (n-1)):
        p = [0]+[i for i in range(1,n) if mask & (1 << (i-1))]+[n]
        yield 1+np.count_nonzero(np.diff(np.diff(p))), p

for m in range(1,10):
    for rep in range(4):
        cost = rng.normal(size=(m+1,m+1))
        table = block_table(cost)
        for k in range(1,m+1):
            best, (path,) = allocate([table],k)
            def score(p):
                return sum(cost[i,j] for i,j in zip(p,p[1:]))
            oracle = min(score(p) for r,p in partitions(m) if r<=k)
            assert np.isclose(best, oracle) and np.isclose(score(path), best)
            assert 1+np.count_nonzero(np.diff(np.diff(path)))<=k
x = rng.random(501)
s = np.array([-1.4, .8])
def loss(p):
    z = np.array(p)/10
    y = heights(x,z)
    centers = (z[:-1]+z[1:])/2
    target = np.where(centers < .5, s[0]*(centers-.25), s[1]*(centers-.75))
    return np.diff(z) @ (y*y-2*y*target)
for k in range(2,11):
    got = fit_grid(x,2,5,k,s)
    expect = min(loss(a+[j+5 for j in b[1:]]) for (i,a),(j,b)
                 in itertools.product(partitions(5),repeat=2) if i+j<=k)
    assert np.isclose(loss(got),expect)
for rho in [.01,.25,1.,3.]:
    p,y = fit(x,rho)
    assert np.isclose(np.diff(p)@y,1.)
    assert 1+np.count_nonzero(np.abs(np.diff(np.diff(p)))>1e-12)<=max(1,int(rho*np.cbrt(len(x))))
    assert np.allclose(y,heights(x,p))
print('Exhaustive one- and two-block checks and sample fitting checks passed.')
from runs import fit_blocks
e, y = fit_blocks(x)
assert np.isclose(np.diff(e)@y, 1.)
assert np.allclose(y, heights(x,e))
for name in ['samples.dat','brownian.dat']:
    data = np.genfromtxt(name, names=True, dtype=None, encoding='utf8')
    assert np.all(data['risk'] > 0)
    if name == 'brownian.dat':
        for h,d in set(zip(data['length'],data['mesh'])):
            a = data[(data['length']==h)&(data['mesh']==d)]
            assert np.all(np.diff(a['risk']) <= 0)
    else:
        assert np.all(data['mean_runs'] <= data['mean_bins'])
print('Checked fixed-block fitting and saved summaries.')
