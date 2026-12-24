"""Small reference estimator for [0,1). Only NumPy is required."""
from functools import lru_cache
import numpy as np


def spline_cdf(x, grid, *, wide=False):
    """Least-squares CV over linear spline spaces of 1, 2, 4 and 8 intervals, optionally 16 and 32."""
    best = np.inf
    n = len(x)
    sizes = (1, 2, 4, 8, 16, 32) if wide else (1, 2, 4, 8)
    for j in sizes:
        b = np.maximum(1-np.abs(x[:, None]*j-np.arange(j+1)), 0.)
        gram = (np.diag([2]+[4]*(j-1)+[2]) + np.eye(j+1,k=1)+np.eye(j+1,k=-1))/(6*j)
        a = b @ np.linalg.inv(gram)
        coeff = a.mean(0)
        norm = coeff @ gram @ coeff
        cv = norm - 2*(n*norm - np.sum(a*b)/n)/(n-1)
        if cv < best:
            best = cv
            z = np.linspace(0,1,grid+1)[:,None]*j-np.arange(j+1)
            area = np.where(z<=0,.5*np.clip(1+z,0,1)**2,1-.5*np.clip(1-z,0,1)**2)
            q = ((area-area[0])/j) @ coeff
    return q


def fit(sample, *, grid=64, tenths=(3,5,7), method="Optimal", pilot=None, wide=False):
    """Return bin edges and empirical heights. Optional pilot is its primitive on the grid.

    wide=True extends the built-in spline CV search to 16 and 32 intervals.
    Optimal tries all reachable trees. Prune grows one greedy tree then prunes.
    Stop requires positive immediate gain. Empty tenths allow all interior cuts.
    """
    x = np.asarray(sample,dtype=float)
    if x.ndim!=1 or len(x)<2 or not np.all((0<=x)&(x<1)):
        raise ValueError("Expected at least two observations in [0,1)")
    if not isinstance(grid,int) or grid<2 or method not in ("Optimal","Prune","Stop"):
        raise ValueError("Invalid grid or method")
    if not all(isinstance(a,int) and 1<=a<=9 for a in tenths):
        raise ValueError("Use integer tenths from 1 through 9")
    knots = np.arange(grid+1)/grid
    p = np.searchsorted(np.sort(x),knots,side="left")/len(x)
    q = spline_cdf(x,grid,wide=wide) if pilot is None else np.asarray(pilot,dtype=float)
    if q.shape!=p.shape or not np.isfinite(q).all():
        raise ValueError("Invalid pilot primitive")
    eps = 2e-14

    def leaf(i,j):
        h = (p[j]-p[i])*grid/(j-i)
        return h*((p[j]-p[i])-2*(q[j]-q[i]))

    @lru_cache(None)
    def solve(i,j):
        value, split = leaf(i,j), None
        if j-i<2:
            return value,split
        choices = sorted({min(j-1,max(i+1,i+((j-i)*a+5)//10)) for a in tenths})
        if not choices:
            choices = range(i+1,j)
        if method!="Optimal":
            immediate = np.inf
            for k in choices:
                v = leaf(i,k)+leaf(k,j)
                if v < immediate-eps:
                    immediate, picked = v,k
            if method=="Stop" and immediate>=value-eps:
                return value,None
            choices = [picked]
        for k in choices:
            candidate = solve(i,k)[0]+solve(k,j)[0]
            if candidate < value-eps:
                value,split = candidate,k
        return value,split

    def ends(i,j):
        k = solve(i,j)[1]
        if k is None:
            yield j
        else:
            yield from ends(i,k)
            yield from ends(k,j)

    idx = [0,*ends(0,grid)]
    solve.cache_clear()
    return knots[idx],np.diff(p[idx])/np.diff(knots[idx])
