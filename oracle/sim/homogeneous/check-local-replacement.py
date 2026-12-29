"""One new cut in place of two, in the paired-point test at d=1.9."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

groups = run_path(str(Path(__file__).with_name("check-local-groups.py")))
D, kernel = groups["D"], groups["kernel"]
d = Q("1.9")
A = d**3 / 12
T0, T1 = Q("2.6189"), Q("2.619")
assert T0**2 < 12*A < T1**2


def verify(v, L, rho):
    """The lower score bound is positive on the full box in a,b,c,h."""
    assert L**2 >= 1 + 2*v/A and 2*v < A
    assert T0*Q("1.2") + 2*(rho - Q("2.6")) > 0

    def cover(lo, hi, g, depth=0):
        a, b, c, h = lo
        x, y, z, j = hi
        w = 2*v - A*(a*a + b*b - 2)
        if w < 0:
            return
        # The cubic cost is increasing in the widths and convex in h.
        cost = A*(max((x+l)**3 + (y+z-l)**3 for l in (h, j)) - x**3 - y**3 - z**3)
        linear = T0*(a+b+c)*rho - max(T0*(b-j)*g, T1*(y-h)*g)
        J = linear - cost + rho**2/(x+j) + (rho+g)**2/(y+z-h) - g*g/c - max(x, y)*w
        F = 2*(rho+g)/(y+z-h if g+rho < 0 else b+c-j)
        u = x*(T1*(x+y+z+j) + F)
        t = y*(T1*(z+j) + F)
        if J > 0 and J*J > w*(u*u + t*t):
            return
        assert depth < 35
        k = max(range(4), key=lambda i: hi[i] - lo[i])
        left, right = hi.copy(), lo.copy()
        left[k] = right[k] = (lo[k] + hi[k])/2
        cover(lo, left, g, depth+1)
        cover(right, hi, g, depth+1)

    for g in (Q("-2.6"), Q("2.2")):
        cover([Q(1), Q(1), Q(1), Q(".2")], [L, L, Q(2), Q(1)], g)


def propagate(t, starts, dests, low=None, high=None, above=None, below=None, initial=False):
    """Keep inside low/high and require a visit above/below if specified."""
    density = kernel(t)
    ans = {}
    for i in starts:
        end = i if initial else i+1
        count = 0
        for j, weight in dests.items():
            u = j+1
            if above is not None and max(end, u) <= above:
                val = density(2*above-i-j)[0]
            elif below is not None and min(i, j) >= below:
                val = density(end+u-2*below)[0]
            else:
                val = density(max(abs(i-u), abs(end-j)))[0]
            if low is not None:
                assert min(i, j) >= low
                val -= density(i+j-2*low)[1]
            if high is not None:
                assert max(end, u) <= high
                if below is not None and min(i, j) >= below:
                    # Paths visiting both levels, in either order.
                    span = 2*(high-below)
                    val -= density(span+i-u)[1] + density(span+j-end)[1]
                else:
                    val -= density(2*high-end-u)[1]
            count += max(0, val)*weight
        ans[i] = count//D
    return ans


def masses(j, L, s, p, rho):
    # All times and heights below in hundredths. Translate the starting
    # height to -m. The infimum on [1,2] must now lie in [0,.05].
    v = Q(j, 20)**2
    verify(v, Q(L, 100), Q(rho, 100))
    assert Q(p, 100)**2 > 2*v and (1+Q(s, 100))**2 >= 1+v/A
    starts = range(-300, -p, 5)
    right = propagate(L-100, range(400), dict.fromkeys(range(500), D), low=0)
    right = propagate(100, range(400), right, low=0, below=5)
    right = propagate(50, range(-400, -p), right)
    right = propagate(20, range(-400, -p), right, high=-p)
    right = propagate(30, starts, right, high=-p, below=-rho, initial=True)

    top = 220-10*j
    last = range(-200, top)
    left = propagate(L+50, last, dict.fromkeys(last, D), low=-200, high=top)
    left = propagate(150-L, range(-450, 60), left, above=5-5*(j-1))
    left = propagate(L-50-s, range(-450, -5*j), left, high=60)
    left = propagate(s, starts, left, high=-5*j, initial=True)
    return Q(2*sum(left[i]*right[i] for i in starts), D**2)


def shared_mass(j, L, s, p, rho, first):
    """Add paths disjoint from the two-increment test for each paired layer."""
    # Same score and width checks as in masses(), with the same heights m.
    starts = range(-300, -p, 5)
    w = Q(first, 80)
    assert 0 < w <= Q(1, 2) < A

    def threshold(q):
        # Square-root cap rounded up in 48ths, then down to hundredths.
        k = 1+isqrt((48**2*q.numerator-1)//q.denominator)
        assert Q(k-1, 48)**2 < q <= Q(k, 48)**2
        return 100*k//48

    # The first right panel can use the left maximum up to .56,
    # and its far test covers [1.5, 1.5+r] in the pair coordinates.
    early = 5-threshold(w/2)
    late = 5-threshold(2*w)
    horizon = isqrt(10000*(1+w/A)//1)
    end = min(56, L-50, horizon-50)
    r = min(24, horizon-88)
    assert -5*j < early < 60 and late < 60 and -p-late < threshold(w)
    assert 25 < end and Q(end+50, 100) < Q(17, 16)
    assert Q(end+50, 100)**2 <= 1+w/A
    assert 0 < r < 25 and (Q(150+r, 100)-Q(5, 8))**2 <= 1+w/A

    after = propagate(L-50-r, range(400), dict.fromkeys(range(500), D), low=0)

    def right(hit_early, need_late):
        # The early interval either hits the band or stays above it.
        at_split = range(0 if hit_early else 5, 400)
        a = propagate(r, range(400), after, low=0, below=5 if need_late else None)
        a = propagate(25, at_split, a, low=0)
        a = propagate(25, at_split, a, low=at_split.start, below=5 if hit_early else None)
        a = propagate(50, range(-400, -p), a)
        a = propagate(20, range(-400, -p), a, high=-p)
        return propagate(30, starts, a, high=-p, below=-rho, initial=True)

    top = 220-10*j
    last = range(-200, top)
    tail = propagate(L+50, last, dict.fromkeys(last, D), low=-200, high=top)
    tail = propagate(150-L, range(-450, 60), tail)
    if end < L-50:
        tail = propagate(L-50-end, range(-450, 60), tail, high=60)

    def left(event):
        # If the early visit is not required, insist on the late one.
        high = early if event == 'miss' else 60
        a = propagate(end-25, range(-450, high), tail, high=60,
                      above=None if event == 'hit' else late)
        a = propagate(25-s, range(-450, -5*j), a, high=high,
                      above=early if event == 'hit' else None)
        return propagate(s, starts, a, high=-5*j, initial=True)

    def pair(x, y):
        return Q(2*sum(x[i]*y[i] for i in starts), D**2)

    # Both early, or both late with either the right or just the left
    # missing its early visit. Count the intersection only once.
    return (pair(right(True, False), left('hit'))
            + pair(right(False, True), left('any'))
            + pair(right(True, True), left('miss')))


rows = [
    (101, 1, 8, 108), (102, 1, 15, 116), (104, 2, 22, 124),
    (107, 4, 29, 132), (111, 6, 36, 140), (115, 8, 43, 151),
    (120, 11, 50, 163), (125, 14, 57, 174), (131, 17, 64, 186),
    (137, 20, 71, 198),
]
# Lower bounds in billionths, indexed by j starting at 1 (empty first group).
bounds = [0, 1051419, 812831, 617487, 489268, 341014, 192660, 106775, 59066, 30183]
gain = Q(0)
extra = Q(0)
count = 0
for j, row in enumerate(rows, 1):
    prob = masses(j, *row)
    print("Layer and event probability in millionths, down", j, prob*10**6//1)
    if j == 4:
        assert prob > Q(".0044")
    if j == 10:
        assert prob > Q(".000277")
    gain += prob*(2*j-1)/(400*d)
    # (j-1)^2/200 < i/80 <= j^2/200 for the sum of the two excesses.
    layer = [i for i in range(1, 41) if 2*(j-1)**2 < 5*i <= 2*j**2]
    if layer:
        add = shared_mass(j, *row, layer[0])
        print("First and last pair index, additional billionths", layer[0], layer[-1],
              add*10**9//1)
        assert add >= Q(bounds[j-1], 10**9)
        extra += len(layer)*Q(bounds[j-1], 10**9)/(80*2*d)
        count += len(layer)
print("Additional mean bound in millionths, down", gain*10**6//1)
assert gain > Q(".000248")
assert count == 40 and extra == Q(10109546, 304*10**9)
mean = d**2/12+Q(7087379159, 80*10**9)/(2*d)+extra
print("Extra mean and combined bound in billionths, down", extra*10**9//1, mean*10**9//1)
assert mean > Q(".3241803")


def strict_gap():
    # Sixth row. Use m=rho=1.51, r=0 and the cutoff .2 instead of .5.
    assert rows[5] == (115, 8, 43, 151)
    def first(t, dests, high):
        return {j: propagate(t, [-151], {j: D}, high=high, initial=True)[-151]
                for j in dests}

    # Cells at -.5, .5, and 1.5 relative to m.
    X, Y, Z = range(-60, 60), range(-30, 80), range(80)
    # Cell kernels are symmetric. Propagate forward from 0 up to +/- .5.
    left = propagate(42, X, first(8, range(-400, -30), -30), high=60)
    middle = propagate(30, Y, first(20, range(-400, -43), -43))
    # Also enforce the two exterior barriers on the left.
    far = range(-200, 160)
    end = propagate(195, far, dict.fromkeys(far, D), low=-200, high=160)
    more = propagate(5, range(-400, 60), end)
    after = propagate(45, X, more, high=60)
    for i in X:
        left[i] = left[i]*after[i]//D
    finish = propagate(65, Z, dict.fromkeys(range(400), D), low=0)
    gain = prob = 0
    for k in Z:
        one = propagate(50, range(300), {k: finish[k]}, low=0)
        through = propagate(50, Y, one)
        for j in Y:
            # d(Z-U) >= .045 - (two squared increments)/2.
            allowance = 900-(abs(k-j)+1)**2
            if allowance > 0:
                gain += middle[j]*through[j]*sum(
                    left[i]*max(0, allowance-(abs(i-j)+1)**2) for i in X)
                prob += middle[j]*through[j]*sum(
                    left[i] for i in X if allowance-(abs(i-j)+1)**2 >= 380)
    # Include the other orientation.
    return Q(2*gain, 20000*D**3)/d, Q(2*prob, D**3)


advantage, chance = strict_gap()
print("Mean lower bound over the common score-free minimum, trillionths", advantage*10**12//1)
print("Probability of advantage .01, billionths", chance*10**9//1)
assert advantage > Q("6.9e-9")
assert chance > Q("3e-7")
