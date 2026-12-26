"""Independent dense Gram fit, direct deletion CV and occupied-bin checks."""
from study import draw
from line import select, scores, spline
import numpy as np
from numpy.testing import assert_allclose as close

for half in [False, True]:
    name = 'exponential' if half else 'normal'
    x, F, f2 = draw(name, np.random.default_rng(55), 2, 19)
    x[0,0] = 0
    for k in [.55, 4., 18.]:
        integral, cv, diag = spline(x,k,half)
        knots = np.arange(0 if half else -56, 56)/k
        G = np.diag(np.full(len(knots),4.))
        G[0,0] = G[-1,-1] = 2
        off = np.diag(np.ones(len(knots)-1),1)
        G = (G+off+off.T)/(6*k)
        for i, y in enumerate(x):
            B = np.maximum(0,1-k*abs(y[:,None]-knots))
            A = np.linalg.solve(G,B.T)
            g = A.mean(1)
            loo = [B[j] @ np.delete(A,j,axis=1).mean(1) for j in range(len(y))]
            close(cv[i],g@G@g-2*np.mean(loo),atol=1e-12)
            close(diag[i],np.trace(B@A)/len(y))
            edges = np.unique(np.r_[knots,y])
            z = np.interp(edges,knots,g)
            close(np.diff(integral(edges)[i]),np.diff(edges)*(z[1:]+z[:-1])/2,atol=1e-12)
    ms, ps, C, L = scores(x,half,(F,f2))
    for i,y in enumerate(x):
        for j,(m,p) in enumerate(zip(ms,ps)):
            cells,q = np.unique(np.floor(m*y-p),return_counts=True)
            q = q/len(y)
            prob = F((cells+p+1)/m)-F((cells+p)/m)
            close(L[j,i],f2+m*q@(q-2*prob),atol=1e-12)
        a = C[:,0,i].argmin()
        close(select(y*4,half=half),(4/ms[a],4*ps[a]/ms[a]))
        close(select(y*8+1,unit=8,origin=1,half=half),(8/ms[a],1+8*ps[a]/ms[a]))
print('Both domains passed')
