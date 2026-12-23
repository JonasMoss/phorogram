"""Histogram fitting on [0,1]. Only NumPy needed. Example: edges, heights = fit(x)."""
import numpy as np


def pilot(x):
    """Select a continuous piecewise linear projection by leave-one-out L2 CV."""
    n = len(x)
    best, values = -1., np.ones(2)  # constant candidate
    m = 1
    while m <= np.cbrt(n) + 1e-10:
        # Gram matrix for linear hat functions. Each observation hits two hats.
        j = np.minimum((m*x).astype(int), m-1)
        t = m*x-j
        rhs = np.bincount(j, 1-t, m+1) + np.bincount(j+1, t, m+1)
        gram = 4*np.eye(m+1) + np.eye(m+1, k=1) + np.eye(m+1, k=-1)
        gram[0, 0] = gram[m, m] = 2
        inv = np.linalg.inv(gram/(6*m))
        v = inv @ (rhs/n)
        diag = ((1-t)**2*inv[j,j] + 2*t*(1-t)*inv[j,j+1] + t*t*inv[j+1,j+1])
        norm = v @ rhs/n
        score = norm - 2*(n*norm - diag.mean())/(n-1)
        if score < best:
            best, values = score, v
        m *= 2
    return values


def integrals(v, u):
    """Primitive of the spline and integral of its square. Negative values allowed."""
    m = len(v)-1
    s = np.r_[0., np.cumsum(v[1:] + v[:-1])/(2*m)]
    i = np.minimum((m*u).astype(int), m-1)
    t = u*m-i
    primitive = s[i] + t*(v[i] + t*(v[i+1]-v[i])/2)/m
    square = (v[:-1]**2 + v[:-1]*v[1:] + v[1:]**2).mean()/3
    return primitive, square


def dp(p, g):
    """Optimal partition of a regular grid. p and g are empirical and pilot CDFs."""
    size = len(p)
    # Edge cost up to an additive constant, divided by number of grid cells.
    q = p-2*g
    idx = np.arange(size)
    prev = np.zeros(size, int)
    val = np.zeros(size)
    for j in range(1, size):
        costs = val[:j] + (p[j]-p[:j])*(q[j]-q[:j])/(j-idx[:j])
        prev[j] = np.argmin(costs)
        val[j] = costs[prev[j]]
    path = [size-1]
    while path[-1]:
        path.append(prev[path[-1]])
    return np.array(path[::-1])


def refine(path, p, g):
    """One forward pass moving or deleting cuts, then recursive best splits."""
    q = p-2*g
    def cut(a, b):
        if b-a < 2:
            return None
        i = np.arange(a+1, b)
        costs = ((p[i]-p[a])*(q[i]-q[a])/(i-a)
                 + (p[b]-p[i])*(q[b]-q[i])/(b-i))
        k = np.argmin(costs)
        if costs[k] < (p[b]-p[a])*(q[b]-q[a])/(b-a) - 1e-16:
            return i[k]
        return None

    out = [0]
    for b in path[2:]:
        s = cut(out[-1], b)
        if s is not None:
            out.append(s)
    pending = [path[-1]] + out[:0:-1]
    result = [0]
    while pending:
        b = pending.pop()
        s = cut(result[-1], b)
        if s is None:
            result.append(b)
        else:
            pending.extend([b, s])
    return np.array(result)


def loss(k, p, g, square):
    return square + (len(p)-1)*np.sum(np.diff(p[k])*np.diff((p-2*g)[k])/np.diff(k))


def compress(k, p, g, square, budget=.05):
    """Merge consecutive bins while the added pilot loss fits a per-length budget."""
    cells = len(p)-1
    q = p-2*g
    prefix = np.r_[0., np.cumsum(cells*np.diff(p[k])*np.diff(q[k])/np.diff(k))]
    delta = budget*max(0., square+prefix[-1])
    out = [0]
    a = 0
    for b in range(2, len(k)):
        w = (k[b]-k[a])/cells
        merged = (p[k[b]]-p[k[a]])*(q[k[b]]-q[k[a]])/w
        if merged-(prefix[b]-prefix[a]) > delta*w:
            out.append(k[b-1])
            a = b-1
    return np.array(out+[k[-1]])


def fit(x, budget=.05, method="hybrid"):
    """Empirical histogram. Interior knots belong to the bin on their right."""
    x = np.asarray(x, dtype=float)
    if x.ndim != 1 or len(x)<2 or not np.all((x>=0) & (x<=1)) or budget<0:
        raise ValueError("Need at least two observations on [0,1] and nonnegative budget")
    cells = 8*int(np.ceil(8*np.cbrt(len(x))))
    edges = np.arange(cells+1)/cells
    p = np.r_[0., np.cumsum(np.histogram(x, bins=edges)[0])/len(x)]
    g, square = integrals(pilot(x), edges)
    if method == "hybrid":
        k = refine(8*dp(p[::8], g[::8]), p, g)
    elif method in ("split", "split_move"):
        k = refine([0, cells], p, g)
        if method == "split_move":
            k = refine(k, p, g)
    elif method == "exact_grid":
        k = dp(p, g)
    else:
        raise ValueError("Unknown fit method")
    if budget:
        k = compress(k, p, g, square, budget)
    return edges[k], np.diff(p[k])/np.diff(edges[k])
