"""Floating-point reference for oracle/lean/LinearTime on the unit interval.

Only NumPy is required. Inputs are in [0, 1) under the project's half-open
bin convention. The exact arithmetic statement for fit is in Theorem.lean.
The least-squares CIC scorers implement sections 10 and 12 of count-optimism.md.
The likelihood scorer uses observation cuts with allocation to the left.
"""
from dataclasses import dataclass
import numpy as np


@dataclass(frozen=True)
class Fit:
    edges: np.ndarray
    heights: np.ndarray
    scores: np.ndarray
    level: int
    pilot_nodes: np.ndarray
    grid_cells: int
    loss: float


def _inverse(j):
    """Inverse of the hat Gram matrix by two sweeps, one RHS per row."""
    a = np.empty(j)
    b = np.eye(j + 1) * (6 * j)
    a[0] = 0.5
    b[:, 0] *= 0.5
    for k in range(1, j):
        a[k] = 1.0 / (4.0 - a[k - 1])
        b[:, k] = (b[:, k] - b[:, k - 1]) * a[k]
    b[:, j] = (b[:, j] - b[:, j - 1]) / (2.0 - a[j - 1])
    for k in reversed(range(j)):
        b[:, k] -= a[k] * b[:, k + 1]
    return b


def _query(inv, x, y):
    """Kernel at broadcast-compatible coordinates, using four entries."""
    j = len(inv) - 1
    a, b = j * x, j * y
    i = np.minimum(a.astype(np.intp), j - 1)
    k = np.minimum(b.astype(np.intp), j - 1)
    u, v = a - i, b - k
    left = (1 - u) * inv[i, k] + u * inv[i + 1, k]
    right = (1 - u) * inv[i, k + 1] + u * inv[i + 1, k + 1]
    return (1 - v) * left + v * right


def _grid(g):
    """Smallest binary64 cut >= i/g, so float x < cut iff x < i/g."""
    t = np.arange(g+1)/g
    for i in range(1, g):
        a, b = float(t[i]).as_integer_ratio()
        if a*g < b*i:
            t[i] = np.nextafter(t[i], np.inf)
    return t


def _scatter(x, m, g, grid=None):
    """Vectorized indexed additions. One fixed amount of work per point."""
    z = m * x
    i = z.astype(np.intp)
    u = z - i
    weights = np.array([(1 - u) * (1 - 2*u), 4*u*(1 - u), u*(2*u - 1)])
    w = np.stack([np.bincount(i, weights=row, minlength=m) for row in weights], axis=1)
    # For non-dyadic grids, rounding g*x can move a point across a knot.
    # Compare with the same floating-point edges as the returned histogram.
    if grid is None:
        grid = _grid(g)
    cell = (g * x).astype(np.intp)
    cell -= x < grid[cell]
    cell += x >= grid[cell + 1]
    counts = np.bincount(cell, minlength=g)
    return w.ravel(), counts


def _pilot(n, m, w, levels):
    t = ((np.arange(m)[:, None] + np.array([0.0, 0.5, 1.0])) / m).ravel()
    scores = []
    winner = None
    for level in range(levels):
        inv = _inverse(1 << level)
        kernel = _query(inv, t[:, None], t[None, :])
        total = w @ (kernel @ w)
        diagonal = w @ np.diag(kernel)
        score = total / n**2
        if n > 1:
            score -= 2 * (total - diagonal) / (n * (n - 1))
        if winner is None or score < scores[winner]:
            winner, selected = level, inv
        scores.append(score)
    nodes = _query(selected, np.arange(m+1)[:, None] / m, t[None, :]) @ w / n
    return np.asarray(scores), winner, nodes


def _fit_grid(counts, nodes, levels, grid):
    g = len(counts)
    m = len(nodes) - 1
    i = np.arange(g + 1)
    k = np.minimum(i // levels, m - 1)
    q = nodes[k] + (nodes[k+1] - nodes[k]) * (i - k * levels) / levels
    p = np.r_[0, np.cumsum(counts)] / counts.sum()
    a, b = q[:-1], q[1:]
    u = np.r_[0., np.cumsum((a+b) / (2*g))]
    v = np.r_[0., np.cumsum((a*a + a*b + b*b) / (3*g))]
    value = np.zeros(g + 1)
    parent = np.zeros(g + 1, dtype=np.intp)
    for j in range(1, g+1):
        dp, du = p[j] - p[:j], u[j] - u[:j]
        cost = v[j] - v[:j] + ((dp-du)**2 - du**2) * g / (j - i[:j])
        trial = value[:j] + cost
        parent[j] = np.argmin(trial)
        value[j] = trial[parent[j]]
    path = [g]
    while path[-1] > 0:
        path.append(parent[path[-1]])
    idx = np.array(path[::-1])
    edges = grid[idx]
    return edges, np.diff(p[idx]) / np.diff(edges), float(value[g])


def _prepare(sample, multiplier):
    if not isinstance(multiplier, int) or multiplier not in (1, 4):
        raise ValueError("multiplier must be 1 or 4")
    x = np.asarray(sample, dtype=float)
    if x.ndim != 1 or not x.size or not np.all((0 <= x) & (x < 1)):
        raise ValueError("Expected a nonempty vector of observations in [0, 1)")
    n = x.size
    m, levels = 1, 1
    while (2*m)**3 <= n:
        m, levels = 2*m, levels+1
    m *= multiplier
    g = m * levels
    grid = _grid(g)
    w, counts = _scatter(x, m, g, grid)
    scores, level, nodes = _pilot(n, m, w, m.bit_length())
    return x, levels, grid, counts, scores, level, nodes


def fit(sample, *, multiplier=1):
    """Select the dyadic spline by leave-one-out CV and fit the histogram.

    The default is the Lean rule. multiplier=4 multiplies both the finest
    spline resolution and histogram grid by four, as in the holdout study.
    """
    _, levels, grid, counts, scores, level, nodes = _prepare(sample, multiplier)
    g = len(grid) - 1
    edges, heights, loss = _fit_grid(counts, nodes, levels, grid)
    return Fit(edges, heights, scores, level, nodes, g, loss)


def _edges(edges):
    e = np.asarray(edges, dtype=float)
    if (e.ndim != 1 or len(e) < 2 or e[0] != 0 or e[-1] != 1
            or not np.all(np.diff(e) > 0)):
        raise ValueError("Expected increasing bin edges from 0 to 1")
    return e


def cic_scores(sample, partitions):
    """Score full-sample empirical histograms by distance to the CV spline.

    Each partition is a strictly increasing vector of edges from 0 to 1.
    Cuts belong to the bin on their right. Return the squared distances
    in input order. Minimize over the supplied fits, with no grid rounding.
    """
    x, _, _, _, _, _, nodes = _prepare(sample, 1)
    x = np.sort(x)
    knots = np.arange(len(nodes)) / (len(nodes) - 1)
    scores = []
    for edges in partitions:
        e = _edges(edges)
        mass = np.diff(np.searchsorted(x, e)) / len(x)
        # Integrate on the common refinement. Subtract the histogram
        # before squaring to avoid cancellation for nearly identical fits.
        t = np.union1d(e, knots)
        pos = np.searchsorted(t, e)
        q = np.interp(t, knots, nodes)
        height = np.repeat(mass / np.diff(e), np.diff(pos))
        left = q[:-1] - height
        right = q[1:] - height
        # Scale before squaring for very narrow, high bins.
        scale = np.sqrt(np.diff(t))
        a, b = left * scale, right * scale
        scores.append(np.sum(a*a + a*b + b*b) / 3)
    if not scores:
        raise ValueError("Expected at least one partition")
    return np.asarray(scores)


def split_cic_scores(sample, width, fit_list):
    """Fit twice and return (full partitions, scores) in matching order.

    Supply unsorted iid data. fit_list(x, width) must return empirical
    least-squares partitions as edge vectors, one per feasible count in
    increasing order. The caller supplies the optimizer. Minimize scores.
    """
    x = np.asarray(sample, dtype=float)
    if x.ndim != 1 or x.size < 3 or not np.all((0 <= x) & (x < 1)):
        raise ValueError("Expected at least three observations in [0, 1)")
    if not 0 < width <= 1:
        raise ValueError("Expected a width in (0, 1]")
    n = x.size
    b = n - int(n / np.log(n))
    cutoff = 1/n if n*n*width <= n**(1/8) else 0.
    train, valid = np.sort(x[:b]), np.sort(x[b:])
    full = np.sort(x)
    partitions, scores = [], []
    for k, (a, t) in enumerate(zip(fit_list(x.copy(), width),
                                   fit_list(x[:b].copy(), width),
                                   strict=True), 1):
        a, t = _edges(a), _edges(t)
        if len(a) != k+1 or len(t) != k+1:
            raise ValueError("Expected consecutive counts starting at one")
        # Reverse the short-bin rewards without subtracting huge totals.
        mass = np.diff(np.searchsorted(full, a)) / n
        lengths = np.diff(a)
        reward = mass**2 / lengths
        score = np.where(lengths <= cutoff, reward, -reward).sum()
        # The training cutpoints, including the set of short bins, may differ.
        lengths = np.diff(t)
        keep = lengths > cutoff
        p = np.diff(np.searchsorted(train, t))[keep] / b
        q = np.diff(np.searchsorted(valid, t))[keep] / (n-b)
        score += 2 * np.sum((p-q) * p / lengths[keep])
        partitions.append(a.copy())
        scores.append(score)
    if not scores:
        raise ValueError("Expected at least one partition")
    return partitions, np.asarray(scores)


def rmg_cic_scores(sample, partitions):
    """Return (total penalties, scores to minimize) in input order.

    Supply exact likelihood partitions as edge vectors with endpoints 0, 1,
    interior cuts at observations assigned left, and minimum width 1/n.
    See likelihood-count.md for the linear pilot and the scope of the result.
    """
    from math import lgamma, log

    x = np.sort(np.asarray(sample, dtype=float), axis=None)
    n = len(x)
    if np.ndim(sample) != 1 or n < 3 or not np.all((0 < x) & (x < 1)):
        raise ValueError("Expected at least three observations in (0, 1)")
    slope = np.clip(12 * (x.mean() - .5), -1.5, 1.5)
    # Integral of q log q. Avoid division by a small slope near uniformity.
    if abs(slope) < .001:
        entropy = slope**2 / 24 + slope**4 / 960
    else:
        a, b = 1 - slope/2, 1 + slope/2
        entropy = (b*b*log(b) - a*a*log(a)) / (2*slope) - .5
    offset = np.log1p(slope * (x - .5)).sum() - n * entropy
    penalties, scores = [], []
    for edges in partitions:
        e = _edges(edges)
        width = np.diff(e)
        k = len(width)
        ranks = np.searchsorted(x, e, side="right")
        counts = np.diff(ranks)
        if (np.any(counts == 0) or np.any(width < 1/n - 4*np.finfo(float).eps)
                or not np.array_equal(x[ranks[1:-1]-1], e[1:-1])):
            raise ValueError("Expected occupied bins with admissible observation cuts")
        log_height = np.log(counts / (n * width))
        pilot_mass = width * (1 + slope * ((e[:-1] + e[1:]) / 2 - .5))
        price = (lgamma(n) - lgamma(k) - lgamma(n-k+1)
                 + k - 1 + log(k)**2.5)
        penalty = price/log(n) + (counts - n*pilot_mass) @ log_height - offset
        penalties.append(penalty)
        scores.append(penalty - counts @ log_height)
    if not scores:
        raise ValueError("Expected at least one partition")
    return np.asarray(penalties), np.asarray(scores)
