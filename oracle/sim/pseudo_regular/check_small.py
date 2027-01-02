"""Algebraic and numerical checks for the small-budget paper."""
from math import gcd
import numpy as np
from scipy.integrate import quad
from shapes import shapes, best_regular
from spectral import pilot, fit_cosine

for m in range(1,32):
    for k in range(m+1,44):
        x = np.arange(m+1)/m
        y = np.arange(k+1)/k
        w = np.maximum(0, np.minimum(x[1:,None],y[1:])-np.maximum(x[:-1,None],y[:-1]))
        trace = (w*w).sum()*m*k
        assert abs(trace-(m-(m*m-gcd(m,k)**2)/(3*k)))<1e-10
print("Projection trace checked including non-coprime pairs")
rng = np.random.default_rng(670)
for f in shapes.values():
    assert np.isclose(quad(f.pdf,0,1)[0],1)
    x = f.sample(rng,4096)
    assert 0 <= x.min() <= x.max() <= 1
    e,h,k = fit_cosine(x)
    c,d,r = best_regular(f,len(x))
    exact = c + h @ (h*np.diff(e)-2*np.diff(f.cdf(e)))
    direct = sum(quad(lambda t: (a-f.pdf(t))**2,l,b)[0] for a,l,b in zip(h,e,e[1:]))
    assert np.isclose(exact,direct,atol=1e-10)
    # Exact, independent variance + bias form for the regular comparator.
    u = np.diff(f.cdf(np.arange(d+1)/d))
    assert abs(c-d*(u@u)+d*(u@(1-u))/len(x)-r)<1e-11
    target,deg = pilot(x,64)
    assert 0<=deg<64 and abs(target.sum()-1)<1e-12
    z = (np.floor(256*x)+.5)/256
    phi = np.sqrt(2)*np.cos(np.pi*np.outer(z,np.arange(1,64)))
    crit = np.cumsum(2*phi.var(axis=0,ddof=1)/len(x)-phi.mean(axis=0)**2)
    assert deg==np.r_[0,crit].argmin()
print("All five density integrals, ISE, regular risk and cosine criteria checked")
def rows(key):
    return np.genfromtxt(key+'.dat',names=True,dtype=None,encoding='utf8')
a,b,s = map(rows,['shapes','spectral','scan'])
assert (len(a),len(b),len(s))==(50,10,5)
assert set(b['seed']).isdisjoint(set(a['seed']))
assert np.allclose(b['cosine']-b['regular'],b['diff'],atol=2e-6)
assert np.all(b['oracle']<=np.minimum(b['H8'],b['cosine']))
assert np.allclose(s['gain']/s['leading'],s['ratio'],atol=1e-5)
print("Tables, seed separation, paired differences and Brownian ratios checked")
