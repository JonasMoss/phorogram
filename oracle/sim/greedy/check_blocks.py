"""Compare every constraint in blocks.cpp with exhaustive search on small grids."""
from itertools import combinations
import numpy as np
from blocks import scores

rng=np.random.default_rng(5218)
for n in range(2,11):
    for _ in range(30):
        p=np.r_[0,rng.multinomial(25,np.ones(n)/n).cumsum()/25]
        g=np.r_[0,rng.dirichlet(np.ones(n)).cumsum()]
        a=[0]+[j for j in range(1,n) if rng.random()<.7]+[n]
        trial=scores(p,g,1/n,a)
        best=np.full(7,np.inf)
        for size in range(n):
            for cuts in combinations(range(1,n),size):
                path=[0,*cuts,n]
                w=np.diff(path)/n
                cost=(((np.diff(p[path])-np.diff(g[path]))**2-np.diff(g[path])**2)/w).sum()
                step=max(np.diff([j for j,k in enumerate(a) if k in path]))
                valid=[path==a,set(path)<=set(a),step<=1,step<=2,step<=4,step<=8,True]
                best[valid]=np.minimum(best[valid],cost)
        np.testing.assert_allclose(trial,best,atol=1e-12)
print("All seven comparisons match exhaustive search on 270 grids.")

# Pathwise identity with nonuniform gaps and jumps of either sign.
for _ in range(1000):
    t=np.r_[0.,np.sort(rng.random(10)),1.]
    q=t*(1-t)/2
    r=np.r_[0.,rng.normal(size=10),0.]
    gaps=np.diff(t)
    gain=np.sum((np.diff(q)**2-np.diff(r)**2)/gaps)
    singles=(q[1:-1]**2-r[1:-1]**2)/(2*q[1:-1])
    penalty=np.sum(q[1:-2]*q[2:-1]/gaps[1:-1]*np.diff(r[1:-1]/q[1:-1])**2)
    np.testing.assert_allclose(gain,(gaps[1:]+gaps[:-1])@singles-penalty,rtol=1e-11)
    assert gain<=2*max(0,singles.max())
print('1000 nonuniform partition identities passed.')

# Two simultaneous cuts in the nonmonotone example.
u=np.linspace(0,1,1001)
v=np.interp(u,[0,.50,.55,.60,1],[1,1,4.825,.55,.55])
g=np.r_[0.,np.cumsum((v[:-1]+v[1:])/2000)]
p=np.searchsorted([.2505,.4805],u)/2
base=lambda k:np.sum(np.diff(p[k])*np.diff((p-2*g)[k])/np.diff(u[k]))
assert all(base([0,i,1000])>base([0,1000]) for i in range(1,1000))
np.testing.assert_allclose(base([0,1000])-base([0,400,600,1000]),.025)
print('Two-cut example verified on the 1000-cell grid.')
