"""One-run check on a common Brownian path without a fixed knot mesh."""
import numpy as np
v = 6**(-1/3)
rng = np.random.default_rng(16472)
print("H reps m_min m_max gain se leading ratio trace_ratio",flush=True)
for H,reps in [(32,4000),(128,2000),(512,800),(2048,300),(8192,80)]:
    # The two extreme grids give a simple exact-covariance diagnostic.
    m = np.arange(max(1, int(v*H-H**.75)),int(v*H+H**.75)+1)
    knots = np.concatenate([np.arange(1,k+1)/k for k in m])
    idx = np.argsort(knots)
    sd = np.sqrt(np.diff(np.r_[0., knots[idx]]))
    inv = np.argsort(idx)
    ends = m.cumsum()-1
    start = np.r_[0,ends[:-1]+1]
    a = []
    for _ in range(reps):
        w = np.cumsum(sd*rng.normal(size=len(sd)))[inv]
        z = np.diff(w,prepend=0.)
        z[start] = w[start]
        noise = np.add.reduceat(z*z,start)*m
        a.append((1.5*v*H-(noise+H**3/(12*m*m)).min(),noise[0],noise[-1]))
    y,u,w = np.array(a).T
    trace = m[0] - (float(m[0])**2-np.gcd(m[0],m[-1])**2)/(3*m[-1])
    leading = np.sqrt(v*H*np.log(H))
    print(H,reps,m[0],m[-1],*[round(x,5) for x in
       [y.mean(),y.std(ddof=1)/np.sqrt(reps),leading,y.mean()/leading,
        (u-w).var(ddof=1)/(2*(m[0]+m[-1]-2*trace))]],flush=True)
