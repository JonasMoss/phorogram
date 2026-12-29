"""Fixed 95% confidence interval without extrapolation. See brownian-constant.md §6."""
from math import exp, fsum, log, log1p, sqrt

import numpy as np

from precision import dataset

T = 1024
H = 0.625
M = 0.49
RATE = 6450
ALPHA = 0.025
CENTERS = (0.217, 0.219)  # free and pinned at the base, then zero
RUNS = [(4096, 26100000, T, 16, 16, 1, 0)] + [
    (8192//r, 26200000+i*100000, T, r, r//2, 1, 0)
    for i, r in enumerate((32, 64, 128, 256, 512, 1024))
]


def check_design():
    end = 0
    r = 0
    for n, seed, t, fine, coarse, both, nested in RUNS:
        if (seed < end or (t, both, nested) != (T, 1, 0) or
                (r and (fine != 2*r or coarse != r)) or
                (not r and coarse != fine)):
            raise ValueError('invalid telescoping design')
        # Worst downward movement from the two base centers, or worst
        # signed change of a pair. Strict positivity permits log1p.
        risk = 2*H/fine if r else max(CENTERS[0], H**2-CENTERS[1])
        if n <= RATE*risk:
            raise ValueError('a probability factor can vanish or change sign')
        r, end = fine, seed+n


def endpoint(samples, center, sign):
    """One tail for the expectation of the clipped finest cost."""
    terms = []
    for i, x in enumerate(samples):
        a = 0 if i else center
        terms.extend(log1p(sign*RATE*(float(v)-a)/len(x)) for v in x)
    return center + sign*(fsum(terms)+log(ALPHA))/RATE


def continuum(lower, upper, r):
    """Move the clipped roots, then pay for the upper tail on the true path."""
    lo = max(0., sqrt(max(0., lower))-1/r)**2
    root = sqrt(max(0., upper))+1/r
    tail = exp(-T*(H-M)**2/2)/(T*(H-M))
    if root >= M-tail:
        return lo, float('inf')
    return lo, root*root + 2*H*tail


def analyze(blocks):
    check_design()
    samples = []
    print('r  n  clipped free and pinned means (changes after the base), clips')
    for args, block in zip(RUNS, blocks, strict=True):
        n, _, _, r, coarse, _, _ = args
        costs = block[:,0,:,8:10][:,:,::-1]
        if costs.shape != (n, 1+(r!=coarse), 2):
            raise ValueError('invalid sample shape')
        clipped = np.minimum(costs, H**2)
        change = clipped[:, -1, :].copy()
        if r != coarse:
            change -= clipped[:, 0, :]
            if np.abs(change).max() > 2*H/r + 1e-10:
                raise ValueError('out of support')
        samples.append(change)
        print(r, n, *(f'{v:.9f}' for v in change.mean(axis=0)), (costs>H**2).sum())
    bounds = [endpoint([x[:,j] for x in samples], center, sign)
              for j,(center,sign) in enumerate(zip(CENTERS, (1,-1)))]
    print('clipped means', np.sum([x.mean(axis=0) for x in samples], axis=0))
    print('clipped confidence limits', *bounds)
    lo, hi = continuum(*bounds, RUNS[-1][3])
    print(f'95% continuum limits {lo:.10f} {hi:.10f} width {hi-lo:.10f}')
    return lo, hi


if __name__ == '__main__':
    check_design()
    analyze(dataset('bracket.csv.gz', RUNS, __doc__))
