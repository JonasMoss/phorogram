"""Fixed-design paired range experiment for both constants (constant-c.md §3)."""
import argparse
import gzip
import os
from pathlib import Path
import subprocess
from time import monotonic

import numpy as np

import ranges

HERE = Path(__file__).resolve().parent
HEADER = 'seed,T,R,r,cost,anchor,beta,central,pinned,free'
# Paths, first seed, full horizon, finest and coarsest resolution, free, nested.
RUNS = [
    (4096, 24100000, 256, 16, 16, 0, 1),
    (4096, 24200000, 64, 32, 16, 0, 1),
    (1536, 24300000, 64, 64, 32, 0, 1),
    (512, 24400000, 64, 128, 64, 0, 1),
    (192, 24500000, 64, 256, 128, 0, 1),
    (80, 24600000, 64, 512, 256, 0, 1),
    (24, 24700000, 64, 1024, 512, 0, 1),
]
POWERS = (0.5, 0.75, 1., 1.25, 1.5)


def run(executable, args):
    env = os.environ.copy()
    env.setdefault('OMP_NUM_THREADS', '4')
    data = subprocess.check_output([executable, *map(str, args)], env=env)
    header, *body = data.splitlines()
    if header.decode() != HEADER:
        raise ValueError('unexpected solver output')
    return sorted(body, key=lambda s: tuple(map(int, s.split(b',')[:4])))


def reproduce(executable, folder, design=RUNS):
    """Write sorted per-level files. Resume from complete, validated levels."""
    folder.mkdir(parents=True, exist_ok=True)
    subprocess.run([executable, '--check'], check=True)
    start = monotonic()
    blocks = []
    for args in design:
        file = folder / f'{args[1]}.csv.gz'
        if not file.exists():
            print(f'Starting {args}', flush=True)
            rows = run(executable, args)
            data = b'\n'.join([HEADER.encode(), *rows, b''])
            checked(data, args)
            file.write_bytes(gzip.compress(data, mtime=0))
        data = gzip.decompress(file.read_bytes())
        checked(data, args)
        blocks.extend(data.splitlines()[1:])
        print(f'Validated {file.name} after {monotonic()-start:.1f}s', flush=True)
    return gzip.compress(b'\n'.join([HEADER.encode(), *blocks, b'']), mtime=0)


def checked(data, args):
    """Check the full key set and coupling. Axes are path, horizon, resolution, field."""
    from io import BytesIO
    n, seed, T, fine, coarse, both, nested = args
    if data.split(b'\n', 1)[0] != HEADER.encode():
        raise ValueError('missing header')
    times = [T//2,T] if nested else [T]
    levels = [coarse,fine] if fine != coarse else [fine]
    x = np.loadtxt(BytesIO(data), delimiter=',', skiprows=1, ndmin=2)
    if x.shape != (n*len(times)*len(levels), 10) or not np.isfinite(x).all():
        raise ValueError('incomplete or nonfinite level')
    x = x.reshape(n, len(times), len(levels), 10)
    keys = [np.arange(seed,seed+n)[:,None,None], np.array(times)[:,None], fine, levels]
    if not all((x[...,i] == k).all() for i,k in enumerate(keys)):
        raise ValueError('incorrect path, duration or grid')
    if not (x[...,5] == x[:,:,:1,5]).all():
        raise ValueError('paired paths disagree at the control grid')
    if not ((x[...,8]>0) & (x[...,9]>=0) & (x[...,9]<=x[...,8]+1e-10)).all():
        raise ValueError('invalid boundary costs')
    if fine == 2*coarse and np.any(
            np.abs(np.diff(np.sqrt(x[...,8:10]),axis=2)) > 1/fine + 1e-10):
        raise ValueError('change exceeds the midpoint displacement bound')
    if both and np.any(x[...,9] <= 0):
        raise ValueError('missing free cost')
    if not both and np.any(x[...,9] != 0):
        raise ValueError('unexpected free cost')
    for col, trim in [(6,10),(7,20)]:
        if not ((x[...,col]>=0) & (x[...,col] <= x[...,1]/(x[...,1]-trim)+1e-9)).all():
            raise ValueError('invalid total variation')
    if nested:
        start = x[...,1]*x[...,8] - (x[...,1]-10)*x[...,4]
        if not np.allclose(start[:,0], start[:,1], rtol=0, atol=1e-9):
            raise ValueError('paired horizons use different prefixes')
    return x


def load(path, design=RUNS):
    """Recheck the entire packed file, including ordering and trailing rows."""
    header, *rows = gzip.decompress(path.read_bytes()).splitlines()
    blocks = []
    pos = 0
    for args in design:
        n, _, _, fine, coarse, _, nested = args
        end = pos+n*(1+nested)*(1+(fine!=coarse))
        blocks.append(checked(b'\n'.join([header, *rows[pos:end]]), args))
        pos = end
    if pos != len(rows):
        raise ValueError('unexpected rows')
    return blocks


def datasets(doc, *plans):
    parser = argparse.ArgumentParser(description=doc)
    parser.add_argument('executable', nargs='?', type=Path)
    parser.add_argument('folder', nargs='?', type=Path)
    args = parser.parse_args()
    if (args.executable is None) != (args.folder is None):
        parser.error('supply both executable and output folder, or neither')
    for name, design in plans:
        path = HERE / name
        if args.executable is not None:
            path = args.folder / name
            cache = args.folder / name.split('.')[0]
            path.write_bytes(reproduce(args.executable.resolve(), cache, design))
        yield load(path, design)


def contributions(blocks):
    """Columns for full and half horizons, their paired difference and no control."""
    base, *levels = blocks
    control = base[:,:,0,4]-base[:,:,0,5]
    terms = [np.column_stack((control[:,-1], control[:,0],
                              control[:,-1]-control[:,0], base[:,-1,0,4]))]
    for block in levels:
        delta = block[:,:,1,4]-block[:,:,0,4]
        terms.append(np.column_stack((delta[:,-1], delta[:,0],
                                      delta[:,-1]-delta[:,0], delta[:,-1])))
    return terms


def combine(terms, phi, phi_var, power=None):
    # Each batch contributes one independent vector of sample means.
    # A repeated final change must be scaled *before* taking its variance.
    weights = np.ones(len(terms))
    if power is not None:
        weights[-1] += 1/(2**power-1)
    mean = np.array([phi, phi, 0., 0.])
    var = np.array([phi_var, phi_var, 0., 0.])
    for w, term in zip(weights, terms):
        m, v = ranges.estimate(term)
        mean += w*m
        var += w*w*v
    return mean, var


def prediction(held, prior, power):
    """Residual quadratic with a shared, independently estimated change to 128."""
    mean, var = np.array([ranges.estimate(x) for x in held]).T
    m, v = ranges.estimate(prior)
    w = 2.**(-power*np.arange(1, len(held)+1))
    residual = mean-m*w
    covariance = np.diag(var)+v*np.outer(w, w)
    return m*w, residual @ np.linalg.solve(covariance, residual)


def analyze(blocks):
    phi, phi_var = ranges.anchor()
    terms = contributions(blocks)
    old = ranges.load(HERE / 'ranges.csv.gz')[3]
    prior = old[1][:,1]-old[0][:,1]
    held = [x[:,0] for x in terms[-3:]]
    print(f'phi(16) {phi:.7f} ({phi_var**.5:.7f})')
    print('base contrast then changes, full / half / paired difference / no control')
    for args, term in zip(RUNS, terms, strict=True):
        ranges.show(f'r={args[3]}', *ranges.estimate(term))
    print('held-out forecasts at r=256,512,1024 and joint residual quadratic (3 df)')
    for power in POWERS:
        preds, q = prediction(held, prior, power)
        print(f'p={power:4.2f}', *(f'{v:.7f}' for v in preds), f'{q:.3f}')
    print('C, full / half / paired difference / no control, sampling SE only')
    ranges.show('r=1024', *combine(terms, phi, phi_var))
    for power in POWERS:
        ranges.show(f'p={power:g}', *combine(terms, phi, phi_var, power))
    print('direct c at fine resolution, trims 5 / 10 / difference / full minus half (5)')
    for args, block in zip(RUNS, blocks, strict=True):
        tv = block[:,:,-1,6:8]*2*ranges.GAMMA
        x, y = tv[:,1,:].T
        ranges.show(f'r={args[3]}', *ranges.estimate(
            np.column_stack((x, y, x-y, x-tv[:,0,0]))))
    print('paired changes of c (trim 5) and their cumulative estimate, exploratory')
    m = v = 0.
    for args, block in zip(RUNS, blocks, strict=True):
        z = block[:,1,:,6]*2*ranges.GAMMA
        dm, dv = ranges.estimate(z[:,0] if z.shape[1] == 1 else z[:,1]-z[:,0])
        m += dm
        v += dv
        ranges.show(f'r={args[3]}', [dm, m], [dv, v])


if __name__ == '__main__':
    analyze(*datasets(__doc__, ('precision.csv.gz', RUNS)))
