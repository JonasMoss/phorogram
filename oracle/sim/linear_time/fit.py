"""Floating-point reference for oracle/lean/LinearTime on the unit interval.

Only NumPy is required. Inputs are in [0, 1) under the project's half-open
bin convention. The exact arithmetic statement is in Theorem.lean.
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


def _scatter(x, m, g):
    """Vectorized indexed additions. One fixed amount of work per point."""
    z = m * x
    i = z.astype(np.intp)
    u = z - i
    weights = np.array([(1 - u) * (1 - 2*u), 4*u*(1 - u), u*(2*u - 1)])
    w = np.stack([np.bincount(i, weights=row, minlength=m) for row in weights], axis=1)
    # For non-dyadic grids, rounding g*x can move a point across a knot.
    # Compare with the same floating-point edges as the returned histogram.
    cell = (g * x).astype(np.intp)
    cell -= x < cell / g
    cell += x >= (cell + 1) / g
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


def _fit_grid(counts, nodes, levels):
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
    edges = idx / g
    return edges, np.diff(p[idx]) / np.diff(edges), float(value[g])


def fit(sample):
    """Select the dyadic spline by leave-one-out CV and fit the histogram."""
    x = np.asarray(sample, dtype=float)
    if x.ndim != 1 or not x.size or not np.all((0 <= x) & (x < 1)):
        raise ValueError("Expected a nonempty vector of observations in [0, 1)")
    n = x.size
    m, levels = 1, 1
    while (2*m)**3 <= n:
        m, levels = 2*m, levels+1
    g = m * levels
    w, counts = _scatter(x, m, g)
    scores, level, nodes = _pilot(n, m, w, levels)
    edges, heights, loss = _fit_grid(counts, nodes, levels)
    return Fit(edges, heights, scores, level, nodes, g, loss)
