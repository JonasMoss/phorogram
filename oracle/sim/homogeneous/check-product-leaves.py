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
    for r in range(1, 31):
        cost = {pair: prod(max(r, a) for a in row) for pair, row in data.items()}
        best = [1]
        for n in range(1, 513):
            best.append(min(best[max(0, n-q)]*cost[q, min(n, q)] for q in gaps))
        for k in (64, 512):
            m = 7*k//8
            assert best[k] >= r**(k-m)*F("6.66")**m

    for k, grid, gap, exponent in [
            (64, 0, F(".2"), 80), (64, 128, F(".2"), 66),
            (64, 512, F(".2"), 76), (512, 0, F(".03")*512*h, 619),
            (512, 16, F(".03")*512*h, 255), (512, 128, F(".03")*512*h, 517)]:
        cost = gap*64/k + (F(20, grid) if grid else 0)
        assert (F("5.5")/cost)**(7*k//8) > 10**exponent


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


if __name__ == "__main__":
    check_periods()
    check_products()
    print("Product partition bounds passed")
