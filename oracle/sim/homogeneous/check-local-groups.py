"""Integer lower sums for 'Grouping paths by height barriers' in knot-noise.md.

Run with Python 3, no packages. Heights and times are in hundredths.
Every transition includes the destination cell width and has denominator D.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import isqrt

D = 10**18
EARLY, LATE = 48, 65
X = range(-200, EARLY)  # time 0.25
I = range(LATE, 250)   # times 0.48 and 1.48
Y = range(LATE, 400)   # times 0.52 and 1
Z = range(LATE, 600)   # time 2


def score_checks():
    """Check the uniform bounds for the three-bin comparison."""
    A = Q(19, 10)**3 / 12
    lo, hi = Q(261, 100), Q(262, 100)
    assert lo**2 < 12*A < hi**2
    w, m, s, a = Q(1, 4), Q(102, 100), Q(77, 100), Q(108, 100)
    budget = Q(2, 100)
    assert A*(m*m-1) > budget and m-w == s
    assert (1-s)*A*(a*a-1) > budget and s+a < 2
    gap = Q(LATE-EARLY, 100)
    assert gap**2 < A and (1-w)*gap**2 > budget
    cubic = 3*A*(m+m*m-3*w*(1-w)+s*(1+s/2)*(a*a-1))
    quadratic = budget*max(m, a/(1-s))
    K = ((a*(2*s+a))**2/(1-s) + (a*(m+a))**2/(1-m/2)
         + ((m-2*w)*m)**2)
    assert cubic < Q(288, 100) and quadratic < Q(10, 100)
    assert K < 46 and hi**2*budget*46 < Q(252, 100)**2
    L = Q(LATE, 100)
    assert lo*L > 4*L*L/9 and 3*lo*L+4*L*L/3 > Q(565, 100)


def up(x):
    return (x+D-1)//D


@lru_cache(None)
def kernel(t):
    # One height cell times the Gaussian density at distance k/100
    # is exp(-k^2/(200*t))/sqrt(200*pi*t). Bound pi on both sides.
    n = 200*t
    low = isqrt(D**2*10**6//(n*3141593))
    high = isqrt(D**2*10**6//(n*3141592))+1
    # Cubic and quadratic Taylor bounds at 1/n, then repeated squaring.
    den = 6*n**3
    p = den-6*n*n+3*n
    powers = [(D*(p-1)//den, (D*p+den-1)//den)]
    for _ in range(21):
        l, u = powers[-1]
        powers.append((l*l//D, up(u*u)))

    @lru_cache(None)
    def density(k):
        assert 0 <= k and k*k < 2**len(powers)
        l, u, j = low, high, k*k
        for a, b in powers:
            if j & 1:
                l, u = l*a//D, up(u*b)
            j >>= 1
            if not j:
                break
        return l, u

    return density


def step(i, j, time, barrier=None):
    """Uniform lower probability from cell i to cell j, optionally killed."""
    x, y = (0, 0) if i is None else (i, i+1)
    density = kernel(time)
    lower = density(max(abs(x-j-1), abs(y-j)))[0]
    if barrier is None:
        return lower
    # Both cells are on the same side. The closest reflected endpoints
    # give the largest density to subtract by the reflection principle.
    assert max(y, j+1) <= barrier or min(x, j) >= barrier
    dist = min(abs(x+j-2*barrier), abs(y+j+1-2*barrier))
    return max(0, lower-density(dist)[1])


def masses(X=X, I=I, Y=Y, Z=Z):
    early = [step(None, x, 25, EARLY) for x in X]

    def after_early(j, time):
        return sum(p*step(x, j, time) for x, p in zip(X, early))

    # No constraints between 0.25 and 1 in the larger event.
    side = sum(after_early(y, 75)*sum(step(y, z, 100, LATE) for z in Z)
               for y in Y)

    # For the smaller event, work backwards from 2 to 1.48 to 1.
    # Keep only paths with the cell at 1.48 below that at 0.48.
    tail = [sum(step(k, z, 52, LATE) for z in Z) for k in I]
    below = []
    for y in Y:
        partial = [0]
        for k, value in zip(I, tail):
            partial.append(partial[-1]+step(y, k, 48, LATE)*value)
        below.append(partial)
    # Given the cell at 0.52, sum over the cell at 1.
    middle = [[step(r, y, 48) for y in Y] for r in Y]
    assert I.start == Y.start and I.stop <= Y.stop and I.step == Y.step == 1
    table = []
    for idx, i in enumerate(I):
        from_start = after_early(i, 23)
        continuation = [row[idx] for row in below]
        by_r = [from_start*step(i, r, 4)*sum(a*b for a, b in zip(row, continuation))
                for r, row in zip(Y, middle)]
        # The cell at 0.52 must exceed the OTHER side's cell at 0.48.
        # I is an initial segment of Y.
        total = sum(by_r)
        row = []
        for j in range(len(I)):
            total -= by_r[j]
            row.append(total)
        table.append(row)
    both = sum(p*table[j][i] for i, row in enumerate(table)
               for j, p in enumerate(row))
    return Q(side**2, D**6), Q(both, D**12)


def check_small_grid():
    """Compare the grouped calculation with direct cell enumeration."""
    xs, cells, ys, zs = range(42, 45), range(90, 94), range(90, 97), range(115, 118)
    large, small = masses(xs, cells, ys, zs)
    side = sum(step(None, x, 25, EARLY)*step(x, y, 75)*step(y, z, 100, LATE)
               for x, y, z in product(xs, ys, zs))
    assert large == Q(side**2, D**6)
    bins = {}
    for x, i, r, y, k, z in product(xs, cells, ys, ys, cells, zs):
        if k < i:
            mass = (step(None, x, 25, EARLY)*step(x, i, 23)*step(i, r, 4)
                    * step(r, y, 48)*step(y, k, 48, LATE)*step(k, z, 52, LATE))
            bins[i, r] = bins.get((i, r), 0)+mass
    both = sum(p*q for (i, r), p in bins.items() for (j, s), q in bins.items()
               if i < s and j < r)
    assert both > 0 and small == Q(both, D**12)


if __name__ == '__main__':
    score_checks()
    check_small_grid()
    large, small = masses()
    assert large > Q(13, 10000) and small > Q(1, 10**8)
    assert small/190 > Q(5, 10**11)
    print('Barrier event, lower bound in billionths:', large*10**9//1)
    print('With zero-increment cover, lower bound in trillionths:', small*10**12//1)
    print('Mean gain over G, lower bound in trillionths:', small*10**12//190)
