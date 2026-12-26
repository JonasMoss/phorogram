"""Paired comparisons. See SPEC.md for the frozen experiment."""
import csv
import ctypes
import gzip
import sys
from multiprocessing import Pool
from pathlib import Path

import numpy as np

import estimator as e

reference = ctypes.CDLL(str(Path(__file__).resolve().with_name('_reference.so')))
vec = np.ctypeslib.ndpointer(dtype=np.float64, ndim=1, flags='C_CONTIGUOUS')
out = np.ctypeslib.ndpointer(dtype=np.int32, ndim=1, flags='C_CONTIGUOUS')
reference.pooled.argtypes = [ctypes.c_int, vec, ctypes.c_int, vec]
reference.capped.argtypes = [ctypes.c_int, vec, vec, ctypes.c_int, out]


def capped(m, q, cap):
    out = np.empty(cap+1, dtype=np.int32)
    k = reference.capped(len(m)-1, m, q, cap, out)
    if not k:
        raise MemoryError('bin cap')
    return out[:k][::-1]


def pool_fit(x):
    n = len(x)
    level = int(np.log2(np.cbrt(n)))+(2 if n <= 500 else 1)
    g = 16*(level+1)*2**level
    m = e._empirical(x, np.arange(g+1)/g)/n
    q = np.empty(g+1)
    if not reference.pooled(n, x, g, q):
        raise ValueError('pooled order exceeded')
    return m, e._path(m, q, 0.)


def loss(ix, m, q):
    p = np.diff(m[ix])
    return (p*(len(m)-1)/np.diff(ix))@(p-2*np.diff(q[ix]))


def evaluate(x, g, s, small, r, check):
    """No target information. Return paths, empirical CDFs and R results."""
    n = len(x)
    m = e._empirical(x, np.arange(g+1)/g)/n
    q = e._pilot(x, g)
    path = e._path(m, q, .1/n)
    runs = 1+np.count_nonzero(np.diff(path, 2))
    match = capped(m, q, runs)
    if loss(path, m, q) > loss(match, m, q)+1e-10:
        raise AssertionError('matched bin fit should be feasible')
    if check:
        h = e.fit(x)
        np.testing.assert_array_equal(h.indices, path)
        np.testing.assert_array_equal(h.counts, np.histogram(x, h.edges)[0])
    m128 = e._empirical(x, np.arange(129)/128)/n
    paths = dict(runs=(m, path), free=(m, e._path(m, q, 0.)),
                 compact=(m, e._path(m, q, .3/n)), matched=(m, match),
                 spline=(m, e._path(m, s, 0.)), spline_runs=(m, e._path(m, s, .1/n)),
                 budget=(m128, capped(m128, small, int(np.cbrt(n)))),
                 pool=pool_fit(x))
    results = dict(cv_linear=(r[0],), sliding=(r[1],),
                   quarter=r[2:5], regular=r[5:8])
    return paths, results


def setting(task):
    root, k, n = task
    law = np.fromfile(root/f'law{k}')
    t, F = np.split(law[1:], 2)
    truth = {}
    data = np.fromfile(root/f'samples{k}_{n}')
    reps, g = map(int, data[:2])
    if e._cells(n) != g:
        raise ValueError('grid mismatch')
    rows = []
    for rep, row in enumerate(data[2:].reshape(reps, n+g+1+129+8), 1):
        x, s, small, r = np.split(row, [n, n+g+1, n+g+130])
        paths, results = evaluate(x, g, s, small, r, rep == 1)
        for name, (m, ix) in paths.items():
            size = len(m)-1
            if size not in truth:
                truth[size] = np.interp(np.arange(size+1)/size, t, F)
            ise = law[0]+loss(ix, m, truth[size])
            results[name] = (ise, len(ix)-1, 1+np.count_nonzero(np.diff(ix, 2)))
        for name, values in results.items():
            if not np.all(np.isfinite(values)) or values[0] < -1e-8:
                raise ArithmeticError((task, rep, name, values))
            counts = [int(i) for i in values[1:]] or ['', '']
            rows.append([k, n, rep, name, f'{max(0., values[0]):.11g}', *counts])
    return rows


if __name__ == '__main__':
    root, cores, dest = sys.argv[1:]
    tasks = [(Path(root), k, n) for k in range(1, 21) for n in (100, 500, 2000)]
    if e._native() is None:
        raise RuntimeError('compile runs.c for the simulation')
    with Pool(int(cores)) as pool, gzip.GzipFile(dest, 'wb', mtime=0) as f:
        import io
        with io.TextIOWrapper(f, newline='') as stream:
            writer = csv.writer(stream, lineterminator='\n')
            writer.writerow(['law', 'n', 'draw', 'method', 'ise', 'bins', 'runs'])
            for i, rows in enumerate(pool.imap(setting, tasks), 1):
                writer.writerows(rows)
                if i % 6 == 0:
                    print(f'{i}/{len(tasks)} settings', flush=True)
