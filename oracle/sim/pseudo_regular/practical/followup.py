"""Post-benchmark pilot extension. Uses samples.R with a separate seed."""
import csv
import gzip
from multiprocessing import Pool
from pathlib import Path
import sys

import numpy as np

import estimator as e
from benchmark import capped, loss, pool_fit


def setting(task):
    root, k, n = task
    law = np.fromfile(root/f'law{k}')
    t, F = np.split(law[1:], 2)
    data = np.fromfile(root/f'samples{k}_{n}')
    reps, g = map(int, data[:2])
    assert g == e._cells(n)
    grid = np.arange(g+1)/g
    truth = np.interp(grid, t, F)
    result = []
    for rep, row in enumerate(data[2:].reshape(reps, n+g+138), 1):
        x, s, _, r = np.split(row, [n, n+g+1, n+g+130])
        m = e._empirical(x, grid)/n
        q = e._pilot(x, g, True)
        path = e._path(m, q, .1/n)
        runs = 1+np.count_nonzero(np.diff(path, 2))
        if rep == 1:
            np.testing.assert_array_equal(path, e.fit(x, legendre=True).indices)
        match = capped(m, q, runs)
        assert loss(path, m, q) <= loss(match, m, q)+1e-10
        fits = dict(extended=path, original=e.fit(x).indices, matched=match,
                    free=e._path(m, q, 0.), spline=e._path(m, s, 0.))
        pm, ix = pool_fit(x)
        if rep == 1:
            pooled_truth = np.interp(np.arange(len(pm))/(len(pm)-1), t, F)
        scores = [law[0]+loss(z, m, truth) for z in fits.values()]
        scores.extend([law[0]+loss(ix, pm, pooled_truth), r[0], r[1]])
        assert np.isfinite(scores).all() and min(scores) >= -1e-8
        result.append([k, n, rep, runs, len(path)-1]+[f'{max(0., v):.11g}' for v in scores])
    return result


if __name__ == '__main__':
    root, cores = sys.argv[1:]
    tasks = [(Path(root), k, n) for k in range(1, 21) for n in (100, 500, 2000)]
    with Pool(int(cores)) as pool, gzip.open('followup.csv.gz', 'wt') as f:
        writer = csv.writer(f, lineterminator='\n')
        writer.writerow(['law','n','draw','runs','bins','extended','original','matched',
                         'free','spline','pool','cv_linear','sliding'])
        for i, rows in enumerate(pool.imap(setting, tasks), 1):
            writer.writerows(rows)
            if i % 12 == 0:
                print(f'{i}/{len(tasks)} settings', flush=True)
