"""Compare mandatory and optional run boundaries using one pilot and one grid."""

import numpy as np
from runs import allocate, block_table, counts, heights
from spectral import pilot


def edge_costs(x, cells):
    """Pilot squared error up to a common additive constant."""
    target, _ = pilot(x, cells)
    a = np.r_[0., np.cumsum(target)]
    z = np.r_[0., np.cumsum(counts(x, cells)) / len(x)]
    p = z[None, :] - z[:, None]
    i = np.arange(cells + 1)
    w = i[None, :] - i[:, None]
    cost = p * (p - 2 * (a[None, :] - a[:, None])) * cells / np.maximum(w, 1)
    cost[w <= 0] = np.inf
    return cost


def run_tables(cost, blocks):
    """Each block boundary is mandatory. Starts count afresh in every block."""
    cells = len(cost) - 1
    if not 1 <= blocks <= cells or cells % blocks:
        raise ValueError("The positive number of blocks must divide the grid")
    width = cells // blocks
    return [block_table(cost[i:i+width+1, i:i+width+1])
            for i in range(0, cells, width)]


def choose(tables, budget):
    value, paths = allocate(tables, budget)
    width = len(tables[0]) - 1
    return value, np.array([0] + [b*width+j for b, path in enumerate(paths) for j in path[1:]])


def fit_placement(x, budget, cells, blocks=1):
    """Return edges and empirical heights, with a cap on charged runs.

    Set blocks=1 to choose every interior boundary, blocks=budget to put a
    regular histogram on each of budget equal regions, or use a divisor of
    cells in between. This searches all grid subdivisions within each block.
    """
    x = np.asarray(x, dtype=float)
    if x.ndim != 1 or len(x) < 2 or not np.all((x >= 0) & (x <= 1)):
        raise ValueError("Need at least two observations on [0,1]")
    if not all(isinstance(v, (int, np.integer)) and v > 0 for v in (budget, cells, blocks)):
        raise ValueError("Use positive integers for budget, cells and blocks")
    if blocks > budget or cells % blocks:
        raise ValueError("Blocks must divide cells and fit within the run budget")
    _, path = choose(run_tables(edge_costs(x, cells), blocks), budget)
    edges = path / cells
    return edges, heights(x, edges)


def bin_paths(cost, caps):
    """Ordinary bins on the same grid, with one charge for every interval."""
    value = np.full(len(cost), np.inf)
    value[0] = 0.
    parents = []
    best = np.inf
    paths = {}
    for k in range(1, max(caps)+1):
        scores = value[:, None] + cost
        parents.append(scores.argmin(axis=0))
        value = scores.min(axis=0)
        if value[-1] < best:
            best, best_k = value[-1], k
        if k in caps:
            edges = [len(cost)-1]
            for row in reversed(parents[:best_k]):
                edges.append(row[edges[-1]])
            paths[k] = best, np.array(edges[::-1])
    return paths


def experiment(name, model, n, reps, seed):
    from shapes import best_regular
    rng = np.random.default_rng(seed)
    t = round(np.cbrt(n))
    assert t**3 == n and t % 8 == 0
    g = 4*t
    caps = (t//2, t, 2*t)
    square, _, regular = best_regular(model, n)
    true = model.cdf(np.arange(g+1)/g)
    rows = {k: [] for k in caps}

    for _ in range(reps):
        x = model.sample(rng, n)
        cost = edge_costs(x, g)
        z = np.r_[0, counts(x, g).cumsum()] / n
        bins = bin_paths(cost, caps)
        free = run_tables(cost, 1)
        coarse = run_tables(cost, t//8)

        def loss(path):
            width = np.diff(path)/g
            mass = np.diff(z[path])
            return t*t*(square + (mass/width) @ (mass-2*np.diff(true[path])))

        for k in caps:
            b, pb = bins[k]
            f, pf = choose(run_tables(cost, k), k)
            c, pc = choose(coarse, k)
            m, pm = choose(free, k)
            # These orderings concern pilot loss only.
            assert m <= min(c, b) + 1e-10 and c <= f + 1e-10
            assert len(pb)-1 <= k
            assert set(range(0, g, g//k)).issubset(pf)
            assert set(range(0, g, 32)).issubset(pc)
            for path in (pf, pc, pm):
                assert 1 + np.count_nonzero(np.diff(path, 2)) <= k
            rows[k].append([loss(path) for path in (pb, pf, pc, pm)])

    for k in caps:
        a = np.asarray(rows[k])
        differences = a[:, 3:4] - a[:, :3]
        yield [name, n, reps, seed, g, k, t//8, *np.round(
            [t*t*regular, *a.mean(axis=0), *differences.mean(axis=0),
             *(differences.std(axis=0, ddof=1) / np.sqrt(reps))], 7)]


if __name__ == '__main__':
    from shapes import shapes
    print('shape n reps seed cells cap blocks regular bins fixed coarse free',
          'free_bins free_fixed free_coarse se_bins se_fixed se_coarse')
    for n, reps in [(4096, 160), (32768, 120)]:
        for i, (name, model) in enumerate(shapes.items()):
            for row in experiment(name, model, n, reps, 810260+i+n):
                print(*row, flush=True)
