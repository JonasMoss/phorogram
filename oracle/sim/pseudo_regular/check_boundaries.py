"""Exact small-grid checks for mandatory boundaries and the bin comparator."""
from itertools import combinations
from pathlib import Path

import numpy as np
from placement import bin_paths, choose, edge_costs, fit_placement, run_tables
from runs import heights
from spectral import fit_cosine

rng = np.random.default_rng(882012)
for g in range(1, 10):
    for trial in range(3):
        cost = rng.normal(size=(g+1, g+1))
        cost[np.tril_indices(g+1)] = np.inf

        def score(path):
            return cost[path[:-1], path[1:]].sum()

        paths = [np.array([0, *p, g]) for i in range(g)
                 for p in combinations(range(1, g), i)]
        caps = list(range(1, g+1))
        for k, (value, edges) in bin_paths(cost, caps).items():
            assert len(edges)-1 <= k
            best = min(score(path) for path in paths if len(path)-1 <= k)
            assert np.isclose(value, best) and np.isclose(score(edges), best)

        for b in caps:
            if g % b:
                continue
            walls = set(range(g//b, g, g//b))

            def charge(path):
                if not walls.issubset(path):
                    return np.inf
                # A wall costs one start even if it separates two equal widths.
                return 1 + sum(i in walls or i-l != r-i
                               for l, i, r in zip(path, path[1:], path[2:]))

            candidates = [(charge(path), score(path)) for path in paths]
            tables = run_tables(cost, b)
            for k in range(b, g+1):
                value, path = choose(tables, k)
                best = min(v for c, v in candidates if c <= k)
                assert charge(path) <= k
                assert np.isclose(value, best) and np.isclose(score(path), best)
print("All boundary and bin constraints checked against enumeration through nine cells.")

# The coarse setting replicates the earlier cosine fit, including its cap.
for n in (4096, 32768):
    x = rng.random(n)
    t = round(np.cbrt(n))
    e, y = fit_placement(x, t//2, 4*t, t//8)
    a, z, _ = fit_cosine(x)
    assert np.array_equal(e, a) and np.allclose(y, z)
    x[:5] = [0., 0.25, 0.5, 0.75, 1.]
    for b in [1, t//8, t//2]:
        e, y = fit_placement(x, t//2, 4*t, b)
        assert set(np.arange(b)/b).issubset(e)
        assert np.isclose(np.diff(e) @ y, 1.)
        assert np.allclose(y, heights(x, e))
        # Each mandatory block receives its empirical probability.
        mass = np.diff(np.r_[0., np.cumsum(y*np.diff(e))][np.searchsorted(e, np.arange(b+1)/b)])
        assert np.allclose(mass, np.histogram(x, bins=b, range=(0., 1.))[0]/n)
        i = np.rint(e*4*t).astype(int)
        cost = edge_costs(x, 4*t)
        assert np.isclose(cost[i[:-1],i[1:]].sum(), choose(run_tables(cost, b), t//2)[0])
print("Cosine fit, endpoints, normalization and block masses checked.")

data = np.genfromtxt(Path(__file__).with_name('placement.dat'), names=True, dtype=None, encoding='utf8')
assert len(data) == 30 and len(set(data['seed'])) == 10
for name in ('bins', 'fixed', 'coarse'):
    assert np.allclose(data['free'] - data[name], data['free_'+name], atol=2e-7)
    assert np.all(data['se_'+name] >= 0)
for seed in set(data['seed']):
    group = data[data['seed'] == seed]
    assert np.array_equal(group['cap'], group['blocks'] * [4, 8, 16])
print("Paired summaries and cap schedules checked.")
