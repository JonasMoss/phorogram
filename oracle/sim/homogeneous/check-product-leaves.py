"""Arithmetic for the obstruction from a product partition of the cells."""
from fractions import Fraction as F
from math import prod
from pathlib import Path
from random import Random
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

HERE = Path(__file__).resolve().parent
cells = run_path(str(HERE / "check-finite-scores.py"))


def check_products():
    h = cells["H"]
    assert F(".0409")**2 < h**3 < F(".041")**2
    assert (F("2.5")*56*F(".0409")*F("6.66"))**7 > F("5.5")**7*(2*F("2.719"))**8
    assert F(".041")*15*64/2 < 20
    for grid in (16, 128, 512):
        cdf, _ = cells["tables"](grid)
        # The zero atom keeps the mass at zero. Each other mass splits in half.
        assert 5*grid*cdf[0] <= 2*cells["MASS"]
        assert all(5*grid*(b-a) <= 4*cells["MASS"] for a, b in zip(cdf, cdf[1:]))

    # A step contributes its left endpoint and its interior, truncated at k.
    gaps = range(16, 33)
    data = {(q, t): [0] + [abs(q-2*i) for i in range(1, t)]
            for q in gaps for t in range(1, q+1)}
    sums = [0]
    for n in range(1, 513):
        sums.append(max(sums[max(0, n-q)] + sum(data[q, min(n, q)]) for q in gaps))
    for k in (64, 512):
        assert sums[k] <= 15*k
    # After integration the first gap starts at zero but only its entries
    # at positions 16 and beyond contribute to the product estimate.
    cases = [(64, F("6.63"), 769, F(".2"), (22, 16, 17)),
             (512, F("6.747"), 7489, F(".03")*512*h, (512, 433, 476))]
    check_endpoint_costs(cases)
    for k, _, b, _, _ in cases:
        assert max(sum(data[q, q][16:])+sums[k-q] for q in gaps) <= b
    for r in range(1, 31):
        cost = {pair: prod(max(r, a) for a in row) for pair, row in data.items()}
        best = [1]
        for n in range(1, 513):
            best.append(min(best[max(0, n-q)]*cost[q, min(n, q)] for q in gaps))
        for k in (64, 512):
            m = 7*k//8
            assert best[k] >= r**(k-m)*F("6.66")**m
        for k, c, _, _, _ in cases:
            a = k-16
            m = 7*a//8
            for q in gaps:
                partial = prod(max(r, x) for x in data[q, q][16:])
                assert partial*best[k-q] >= r**(a-m)*c**m

    for k, grid, gap, exponent in [
            (64, 0, F(".2"), 80), (64, 128, F(".2"), 66),
            (64, 512, F(".2"), 76), (512, 0, F(".03")*512*h, 619),
            (512, 16, F(".03")*512*h, 255), (512, 128, F(".03")*512*h, 517)]:
        cost = gap*64/k + (F(20, grid) if grid else 0)
        assert (F("5.5")/cost)**(7*k//8) > 10**exponent


def check_endpoint_costs(cases):
    """Product leaves after integrating the first sixteen cells."""
    h, mass = cells["H"], cells["MASS"]
    lo, hi = F(".04092"), F(".04093")
    assert lo**2 < h**3 < hi**2
    # Continuous half-normal and Gaussian sum, with pi > 3.141 and pi < 22/7.
    assert (1+(1-F(14, 22))/30)**2*15 < F("1.57")**2*2*F("3.141")
    assert 16*hi*F("1.57") < F("1.03")
    for grid in (128, 512):
        z, v = cells["tables"](grid)

        def second(cdf):
            return sum(F(i*i*(b-a), grid**2*mass)
                       for i, (a, b) in enumerate(zip([0]+cdf, cdf)))

        z2, v2 = second(z), second(v)
        assert z2+v2+F(36, cells["UNIT"]) < F("3.02")
        assert 15*z2+(F("3.02")+z2)/4 < F("16.1")
    assert (8*hi)**2*F("16.1") < F("1.32")**2

    for k, c, b, target, exponents in cases:
        a = k-16
        m = 7*a//8
        for grid, exponent in zip((0, 128, 512), exponents):
            cost = target+(F("1.32")+hi*b/(2*grid) if grid else F("1.03"))
            assert (F("2.5")*lo*m*c/cost)**m > 10**exponent*(2*F("2.719"))**a


def check_periods():
    h = cells["H"]
    for n, target in [(16, F("1.125")), (22, F(".888"))]:
        t = n*h
        assert F("3.14159") * t / 2 > (target+t*t/6)**2

    rng = Random(314159)
    for n in range(16, 33):
        x = [F(rng.randint(-104, 104), 49) for _ in range(n)]
        c = sum((1-F(2*a, n))*u for a, u in enumerate(x))
        for i in range(n):
            shift = sum((1-F(2*a, n))*x[(i+a)%n] for a in range(n))
            assert shift == c+2*(i*sum(x)/n-sum(x[:i]))
            for r in range(n):
                for q in (16+r, 16+n-1-r):
                    assert 16 <= q <= 32 or 16 <= q-16 <= 32


H = cells["H"]
MASS = cells["MASS"]
log_lo, log_hi = (cells["pressure"][name] for name in ("log_lo", "log_hi"))
ENTROPY = F("1.418")


def check_entropy():
    # The Gaussian differential entropy and the entropy after uniform jitter.
    assert (1+log_lo(2*F("3.14159")))/2 > ENTROPY
    for grid in (128, 512):
        table, _ = cells["tables"](grid)
        lower = 0
        for j, (a, b) in enumerate(zip([0]+table, table)):
            prob = F(b-a, MASS)  # Combined probability of the two signs.
            y = grid*prob/(2 if j else 1)
            assert 0 < y <= 1
            shift = 0
            while y < F(1, 2):
                y *= 2
                shift += 1
            z = (1-y)/(1+y)
            neg = shift*log_lo(F(2))+2*sum(z**r/r for r in range(1, 10, 2))
            lower += (10**10*prob*neg).__floor__()
        assert lower > ENTROPY*10**10


def check_paths(k, exponent, groups=1):
    paths = [[16]*(k//16)] + [
        [16+u]+[16]*(k//16-3)+[32-u] for u in range(2, 16, 2)]
    assert len(paths) == 8 and all(sum(row) == k for row in paths)
    slopes = [[] for _ in range(k+1)]
    cost = 0
    for path in paths:
        left = 0
        for q in path:
            assert 16 <= q <= 32
            cost += q**3
            for j in range(1, q):
                slopes[left+j].append(q-2*j)
            left += q
    total = 0
    for row in slopes[1:k]:
        row.sort()
        r = len(row)
        assert 2 <= r <= 8 and row[0] < row[-1]
        knots = [F(j*sum(row)-r*sum(row[:j]), r*r) for j in range(1, r)]
        assert min(knots) > 0
        logs = [log_lo(w) for w in knots]
        total += log_lo(F(r, 8))+(sum(logs)+(logs[0]+logs[-1])/2-2)/r
    lo, hi = F(".04092"), F(".041")
    assert lo**2 < H**3 < hi**2
    m = k-1
    base = lo*F("1.59")*k-H**3*cost/48
    needed = groups*(F(".872")*k*H-base)+hi*m*30/(4*128)
    assert needed > 0
    assert m*(ENTROPY-log_hi(needed/(lo*m)))+total > exponent*log_hi(F(10))


if __name__ == "__main__":
    check_entropy()
    check_paths(64, 9)
    check_paths(512, 200)
    check_paths(512, 48, 2)
    check_periods()
    check_products()
    print("Product partition bounds passed")
