"""Checks on the comparison code and saved data. Build both libraries first."""
from pathlib import Path
import sys

import numpy as np
import pandas as pd

from benchmark import capped
from test_estimator import cost, partitions
from estimator import _empirical, fit


def check_cap():
    rng = np.random.default_rng(125)
    for g in range(1, 11):
        x = np.r_[0., rng.random(20), 1.]
        m = _empirical(x, np.arange(g+1)/g)/len(x)
        q = np.r_[0., rng.normal(size=g).cumsum()]
        for r in range(1, g+1):
            ix = capped(m, q, r)
            assert len(ix) <= r+1 and ix[0] == 0 and ix[-1] == g
            opt = min(cost(p, m, q, 0) for p in partitions(g, 1) if len(p) <= r+1)
            assert abs(cost(ix, m, q, 0)-opt) < 1e-10


def check_draws(root, extended=False):
    raw = pd.read_csv('followup.csv.gz' if extended else 'draws.csv.gz')
    assert (root/'names').read_text() == Path('laws.txt').read_text()
    selected = raw.rename(columns={'extended': 'ise'}) if extended else raw[raw.method == 'runs']
    tab = selected.set_index(['law', 'n', 'draw'])
    for k in range(1, 21):
        law = np.fromfile(root/f'law{k}')
        t, F = np.split(law[1:], 2)
        for n in [100, 500, 2000]:
            data = np.fromfile(root/f'samples{k}_{n}')
            samples = data[2:].reshape(int(data[0]), -1)
            for rep in [1, 167, len(samples)]:
                x = samples[rep-1, :n]
                h = fit(x, legendre=extended)
                row = tab.loc[k, n, rep]
                assert len(h.counts) == row.bins and h.runs == row.runs
                np.testing.assert_array_equal(h.counts, np.histogram(x, h.edges)[0])
                # Recompute via integration by parts, avoiding the DP cost.
                y = h.heights
                cross = y[-1]-np.diff(y)@np.interp(h.edges[1:-1], t, F)
                risk = law[0]+(y*y)@np.diff(h.edges)-2*cross
                assert abs(row.ise-risk) < 2e-9
    print('Verified 180 fits, counts and integrated squared errors.')


if __name__ == '__main__':
    check_cap()
    if len(sys.argv) > 1:
        check_draws(Path(sys.argv[1]), '--extended' in sys.argv)
