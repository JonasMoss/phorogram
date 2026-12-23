"""Small exhaustive reference for the capped, TV-penalized residual histogram.

Run with Python 3 and NumPy. The auxiliary string is computed on candidate
bin edges, with endpoint masses fixed. Only the empirical heights are returned.
"""
from itertools import combinations
from math import comb, floor
import numpy as np


def string_slope(edges, heights, radius):
    """Weighted TV prox. Restart construction as in tautstring/string.R."""
    if radius < 0:
        raise ValueError("negative radius")
    if radius == 0:
        return heights.copy()
    mass = np.r_[0., np.cumsum(np.diff(edges) * heights)]
    out = np.empty_like(heights, dtype=float)
    start, y = 0, 0.
    while start < len(heights):
        low, high = -np.inf, np.inf
        for i in range(start + 1, len(edges)):
            eps = radius if i < len(heights) else 0.
            dx = edges[i] - edges[start]
            a, b = (mass[i]-eps-y)/dx, (mass[i]+eps-y)/dx
            if a > high:
                end, z = upper, mass[upper]+radius
                break
            if b < low:
                end, z = lower, mass[lower]-radius
                break
            if a >= low:
                low, lower = a, i
            if b <= high:
                high, upper = b, i
        else:
            end, z = len(heights), mass[-1]
        out[start:end] = (z-y)/(edges[end]-edges[start])
        start, y = end, z
    return out


def variation(h):
    return np.abs(np.diff(h)).sum()


def selector(count):
    n = int(sum(count))
    level = 1
    while 8**level < n:
        level += 1
    scores = []
    for j in range(level):
        k = 2**j
        c = count.reshape(k, -1)
        q = c.shape[1]
        z = np.arange(q) + .5 - q/2
        v = (q*q-1)/12
        pairs = k * np.sum(c.sum(1)**2 + (c @ z)**2/v - c @ (1+z*z/v))
        scores.append(2*k/n - pairs/(n*(n-1)))
    j = int(np.argmin(scores))
    return 2**j, 2**(j+max(1, (level-j)//2))


def fit(sample, lam, c=1., max_paths=100000):
    """Return unpenalized, direct TV and string choices on the same menu."""
    x = np.asarray(sample, dtype=float)
    n = len(x)
    if n < 2 or lam <= 0 or c < 0 or not np.all((0 <= x) & (x < 1)):
        raise ValueError("need n >= 2, points in [0,1), lambda > 0, c >= 0")
    level = 1
    while 8**level < n:
        level += 1
    G = 2**(level + level//4 + 1)
    count = np.bincount((x*G).astype(int), minlength=G)
    k, d = selector(count)
    T = float(np.cbrt(n))
    B = max(1, floor(lam*T))
    if d > B:
        b = 2**(min(B, 2**level).bit_length()-1)
        t = np.linspace(0, 1, b+1)
        h = count.reshape(b, -1).sum(1)*b/n
        return [(t, h)]*3
    pins = set(range(0, G+1, G//d))
    free = sorted(set(range(G+1))-pins)
    extra = min(B-d, len(free))
    if sum(comb(len(free), j) for j in range(extra+1)) > max_paths:
        raise ValueError("menu too large for exhaustive reference")
    cum = np.r_[0, count.cumsum()]/n
    best = [np.inf]*3
    fits = [None]*3
    for j in range(extra+1):
        for cuts in combinations(free, j):
            idx = sorted(pins.union(cuts))
            t = np.array(idx)/G
            w, p = np.diff(t), np.diff(cum[idx])
            h = p/w
            mid = (t[1:]+t[:-1])/2
            block = (mid*k).astype(int)
            m = np.bincount(block, weights=p)
            u = np.bincount(block, weights=p*(mid-(block+.5)/k))
            base = .5*(h@p-k*(m@m)-12*k**3*(u@u))
            g = string_slope(t, h, 1/np.sqrt(n))
            energy = .5*(w @ (h-g)**2) + variation(g)/np.sqrt(n)
            scores = [base, base+c*n**(-.75)*variation(h), base+c*n**(-1/6)*energy]
            for i, value in enumerate(scores):
                if value < best[i]:
                    best[i], fits[i] = value, (t, h)
    return fits


if __name__ == "__main__":
    rng = np.random.default_rng(731)
    # KKT: cumulative residual is a feasible dual variable and saturates
    # with the sign of the slope change at every nonzero jump.
    for _ in range(400):
        w = rng.dirichlet(np.ones(rng.integers(2, 40)))
        h = rng.dirichlet(np.ones(len(w)))/w
        eps = 10**rng.uniform(-4, 0)
        g = string_slope(np.r_[0, w.cumsum()], h, eps)
        dual = np.cumsum(w*(g-h))
        assert abs(dual[-1]) < 1e-9 and max(abs(dual)) <= eps+1e-9
        jumps = np.diff(g)
        assert np.allclose(dual[:-1]*jumps, eps*abs(jumps), atol=1e-9)
    print("400 weighted TV optimality checks passed")
    # Beta(2,1) has density 2x. Integrate squared error exactly.
    losses, changed = [], []
    for _ in range(100):
        x = np.sqrt(rng.random(125))
        fits = fit(x, 1.)
        row = []
        for t, h in fits:
            assert len(h) <= 5
            assert np.allclose(np.diff(t)*h, np.histogram(x, t)[0]/len(x))
            row.append(25*(np.diff(t) @ h**2 - 2*np.diff(t**2) @ h + 4/3))
        losses.append(row)
        changed.append([not np.array_equal(t, fits[0][0]) for t, _ in fits])
    print("residual, direct TV, string")
    print("changed partitions", np.sum(changed, axis=0))
    print("mean scaled loss", np.mean(losses, axis=0))
