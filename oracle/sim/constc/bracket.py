"""Fixed 95% confidence interval without extrapolation. See brownian-constant.md §6."""
from math import exp, fsum, log, log1p, sqrt

import numpy as np

import precision
import ranges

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


# An independent repeat of the 128-to-256 horizon comparison, using
# prefixes of these same long base paths. Excluded from the interval.
PREFIX = [(RUNS[0][0], RUNS[0][1], 256, 16, 16, 0, 1)]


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


def implications(lo, hi):
    """Transfer the outward-rounded interval using already certified inputs."""
    from fractions import Fraction as F
    from math import ceil, floor, isfinite
    from bound import AVERAGED, GAMMA, down, up

    if lo <= 0 or not isfinite(hi):
        return
    # Round the endpoints before applying the monotone formulas. All of
    # the statistical statements below use the same coverage event.
    a = F(floor(lo*100000), 100000)
    b = F(ceil(hi*100000), 100000)
    print(f'outward 95% interval [{float(a):.5f}, {float(b):.5f}]')
    print('risk ratios', *(float(x)/(1.5/6**(1/3)) for x in (a,b)))
    print('sample size factors', *(0.75/float(x)**1.5 for x in (b,a)))
    # constant-c.md, averaged test and Proposition 12 respectively.
    k, cost, error, norm, _, _ = map(F, AVERAGED)
    beta = (k-(cost+b/3)/2-up(2*b*error/3))/norm
    gap = max(0, down(F('0.8678')/3)-up(b))
    deficit = max(0, (gap**2-F('0.000121'))/6)
    print('statistical c lower limit', float(2*F(GAMMA)*beta))
    print('with ground state uniqueness, c upper limit', float(F('1.1652')*(1-deficit)))


def diagnostics(blocks, prefix):
    """Independent replication of the horizon check, then the longer contrast."""
    long = blocks[0][:,0,0,:]
    short = prefix[0][:,:,0,:]
    paths = np.column_stack((short[:,:,0], long[:,0]))
    def start(x):
        return x[...,1]*x[...,8] - (x[...,1]-10)*x[...,4]

    if np.any(paths != paths[:,:1]) or not np.allclose(
            start(short), start(long)[:,None], rtol=0, atol=1e-9):
        raise ValueError('long and short paths have different prefixes')
    contrast = np.column_stack((short[:,:,4]-short[:,:,5], long[:,4]-long[:,5]))
    ranges.show('base 128/256/1024', *ranges.estimate(contrast))
    ranges.show('paired changes', *ranges.estimate(np.diff(contrast, axis=1)))
    print('T=1024 diagnostics. Sampling SE only. The adjusted cost shares phi(16).')
    terms = precision.contributions(blocks)
    for power in (None, 1.):
        m, v = precision.combine(terms, *ranges.anchor(), power=power)
        ranges.show('grid' if power is None else 'p=1', m[[0,3]], v[[0,3]])
    print('c, direct trims 5 and 10, paired increment (5), cumulative (5)')
    m = v = 0.
    for args, block in zip(RUNS, blocks, strict=True):
        tv = block[:,0,:,6:8]*2*ranges.GAMMA
        direct, var = ranges.estimate(tv[:,-1,:])
        dm, dv = ranges.estimate(tv[:,-1,0] if tv.shape[1] == 1 else
                                 tv[:,1,0]-tv[:,0,0])
        m += dm
        v += dv
        ranges.show(f'r={args[3]}', [*direct, dm, m], [*var, dv, v])


if __name__ == '__main__':
    check_design()
    blocks, prefix = precision.datasets(__doc__, ('bracket.csv.gz', RUNS),
                                        ('prefix.csv.gz', PREFIX))
    implications(*analyze(blocks))
    diagnostics(blocks, prefix)
