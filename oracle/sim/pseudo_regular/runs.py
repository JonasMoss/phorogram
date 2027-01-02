"""Pseudo-regular histograms on equal elementary grids, support [0,1]."""
import numpy as np


def block_table(cost):
    """cost[i,j] is the additive edge cost for elementary cells i,...,j-1.

    Return best cost and partition for each exact number of charged runs.
    Permitting redundant run boundaries preserves every at-most optimum.
    """
    m = len(cost) - 1
    run = np.full_like(cost, np.inf, dtype=float)
    step = np.zeros_like(cost, dtype=int)
    for i in range(m):
        for d in range(1, m-i+1):
            total = 0.
            for j in range(i+d, m+1, d):
                total += cost[j-d, j]
                if total < run[i, j]:
                    run[i, j], step[i, j] = total, d
    val = np.full(m+1, np.inf)
    val[0] = 0.
    parent = []
    table = [None]
    for r in range(1, m+1):
        matrix = val[:, None] + run
        parent.append(matrix.argmin(axis=0))
        val = matrix.min(axis=0)
        j = m
        knots = []
        for pred in reversed(parent):
            i = pred[j]
            knots.extend(range(j, i, -step[i, j]))
            j = i
        table.append((val[m], [0] + knots[::-1]))
    return table


def allocate(tables, budget):
    """Combine independent block tables. Charge a new run at each block."""
    if budget < len(tables):
        raise ValueError("Each block needs a run")
    budget = min(budget, sum(len(t)-1 for t in tables))
    prev = np.full(budget+1, np.inf)
    prev[0] = 0.
    choices = []
    for table in tables:
        cur = np.full_like(prev, np.inf)
        choice = np.zeros(len(cur), dtype=int)
        for j in range(1, min(len(table), budget+1)):
            alt = prev[:-j] + table[j][0]
            take = alt < cur[j:]
            cur[j:][take] = alt[take]
            choice[j:][take] = j
        prev = cur
        choices.append(choice)
    b = int(prev.argmin())
    result = prev[b]
    paths = []
    for tab, ch in zip(reversed(tables), reversed(choices)):
        r = ch[b]
        paths.append(tab[r][1])
        b -= r
    return result, paths[::-1]


def counts(x, cells):
    return np.bincount(np.minimum((x*cells).astype(int), cells-1), minlength=cells)


def fit_grid(x, blocks, cells, budget, slopes):
    """Minimize loss to blockwise affine targets. Return integer edges."""
    g = blocks*cells
    hist = counts(x, g).reshape(blocks, cells)
    tables = []
    i, j = np.indices((cells+1, cells+1))
    for slope, row in zip(slopes, hist):
        cum = np.r_[0, row.cumsum()]/len(x)
        p = cum[j]-cum[i]
        cost = p*p*g/np.maximum(j-i, 1) - slope*p*(i+j-cells)/g
        tables.append(block_table(cost))
    _, paths = allocate(tables, budget)
    return np.array([0]+[b*cells+j for b, path in enumerate(paths) for j in path[1:]])


def heights(x, edges):
    y = np.searchsorted(edges[1:-1], x, side='right')
    return np.bincount(y, minlength=len(edges)-1)/(len(x)*np.diff(edges))


def fit(x, rho, grids=None):
    """Hold out the final ceil(n^(5/6)) iid observations, then recount.

    Optional grids are (scaled block length, cells per block).
    """
    x = np.asarray(x, dtype=float)
    n = len(x)
    if n < 8 or rho <= 0 or x.ndim != 1 or not np.all((x >= 0) & (x <= 1)):
        raise ValueError("Need n >= 8, rho > 0 and observations on [0,1]")
    v = int(np.ceil(n**(5/6)))
    train, valid = x[:-v], x[-v:]
    m = len(train)
    t = np.cbrt(m)
    budget = max(1, int(np.floor(rho*t)))
    pilot = max(1, int(m**.2))
    dif = np.diff(counts(train, 2*pilot).reshape(-1, 2), axis=1).ravel()
    slopes = 4*pilot**2*dif/m
    if grids is None:
        limit = max(2, int(np.log(m)))
        grids = [(h, d) for h in range(1, limit+1)
                 for d in range(1, limit+1)]
    def candidates():
        yield np.linspace(0, 1, max(1, round(t))+1)
        for h, d in grids:
            if h <= 0 or d < 1:
                raise ValueError("Grid parameters must be positive")
            blocks = int(np.ceil(t/h))
            if blocks <= budget:
                s = slopes[((np.arange(blocks)+.5)*pilot/blocks).astype(int)]
                yield fit_grid(train, blocks, d, budget, s)/(blocks*d)
    def score(edges):
        z = heights(train, edges)
        return z**2 @ np.diff(edges) - 2*z[np.searchsorted(edges[1:-1], valid, side='right')].mean()
    edges = min(candidates(), key=score)
    return edges, heights(x, edges)


def fit_blocks(x, rho=.5, length=8, cells=32):
    """Direct full-sample fit. Fixed defaults are experimental."""
    x = np.asarray(x, dtype=float)
    if (x.ndim != 1 or len(x) == 0 or not np.all((x >= 0) & (x <= 1))
            or rho <= 0 or length <= 0 or cells < 1):
        raise ValueError("Need observations on [0,1] and positive parameters")
    t = np.cbrt(len(x))
    budget = max(1, int(np.floor(rho*t)))
    blocks = min(budget, max(1, int(np.floor(t/length))))
    halves = counts(x, 2*blocks).reshape(-1, 2)
    slopes = 4*blocks**2*(halves[:,1]-halves[:,0])/len(x)
    e = fit_grid(x, blocks, cells, budget, slopes)/(blocks*cells)
    return e, heights(x, e)
