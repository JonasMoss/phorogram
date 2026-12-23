"""Exhaustive small-grid tests for the sample-only fitter."""
import numpy as np
from practical import dp, loss, refine
from redraw import fit, partition

rng = np.random.default_rng(1928)
for n in range(2,11):
    for _ in range(15):
        p = np.r_[0.,np.cumsum(rng.multinomial(30,np.ones(n)/n))/30]
        g = np.r_[0.,np.cumsum(rng.dirichlet(np.ones(n)))]
        a = partition(p,g,'greedy')
        np.testing.assert_array_equal(a,refine([0,n],p,g))
        candidates = [np.array([0]+[i for i in range(1,n) if mask & (1<<(i-1))]+[n])
                      for mask in range(1<<(n-1))]
        def score(k):
            h = n*np.diff(p[k])/np.diff(k)
            return (h@(np.diff(p[k])-2*np.diff(g[k])))
        records = []
        for path in candidates:
            retained = np.where(np.isin(a,path))[0]
            # Bin [l,r) overlaps one plus the number of strictly interior cuts.
            span = max(1+np.count_nonzero((l<a)&(a<r)) for l,r in zip(path,path[1:]))
            records.append((score(path),max(np.diff(retained)),span))
        v,group,span = np.array(records).T
        for k in (1,2,4,8):
            np.testing.assert_allclose(score(partition(p,g,"verified",k)),min(v),atol=1.e-12)
            for method,limits in [('redraw',group),('span',span)]:
                path = partition(p,g,method,k)
                assert path[0]==0 and path[-1]==n and np.all(np.diff(path)>0)
                np.testing.assert_allclose(score(path),v[limits<=k].min(),atol=1.e-12)
        np.testing.assert_allclose(score(partition(p,g,'full')),min(v),atol=1.e-12)
        np.testing.assert_allclose(score(dp(p,g)),min(v),atol=1.e-12)

for x in ([0,1],[0,.5,.5,1],np.full(100,.25),rng.random(100),rng.beta(2,2,1000)):
    for method in ('greedy','redraw','span','verified','full'):
        edges,h = fit(x,method)
        assert edges[0]==0 and edges[-1]==1 and np.all(np.diff(edges)>0)
        assert np.all(h>=0)
        np.testing.assert_allclose(h*np.diff(edges),np.histogram(x,edges)[0]/len(x),atol=1e-12)
for x,method,k in [([0], 'span',8),([.1,np.nan],'full',8),([-1,.1],'span',8),
                   ([.1,.2],'other',8),([.1,.2],'redraw',0),([.1,.2],'span',.5)]:
    try:
        fit(x,method,k)
    except ValueError:
        continue
    raise AssertionError((x,method,k))
print('135 exhaustive grids × 4 limits × 2 restrictions, full grid, empirical masses and validation passed')

# A narrow spike where the eight-bin span rule misses a cheaper path.
from redraw_risk import draw
from redraw import prepare
x,_,_=draw('spike',10000,np.random.default_rng([583195,10000,72,4]))
edges,p,g,sq=prepare(x)
values={m:loss(partition(p,g,m),p,g,sq) for m in ('span','verified','full')}
assert values['span']>values['full']+.0005
np.testing.assert_allclose(values['verified'],values['full'],atol=1.e-12)
print('Verified fallback on narrow peak passed.')

# An affine pilot where one optimal bin spans nine greedy bins.
x,F,f2=draw('linear',100000,np.random.default_rng([583195,100000,45,0]))
edges,p,g,sq=prepare(x)
assert np.ptp(np.diff(g,2))<1e-13
a=partition(p,g,'greedy')
path=partition(p,g,'full')
assert max(1+np.count_nonzero((i<a)&(a<j)) for i,j in zip(path,path[1:]))==9
assert loss(partition(p,g,'span'),p,g,sq)>loss(path,p,g,sq)+1e-6
np.testing.assert_array_equal(partition(p,g,'verified'),path)
np.testing.assert_array_equal(partition(p,g,'span',9),path)
np.testing.assert_array_equal(partition(p,F(edges),'span'),partition(p,F(edges),'full'))
print('Affine pilot counterexample and true line comparison passed.')
