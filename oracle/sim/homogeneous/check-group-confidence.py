"""A one-sided statistical test for grouped upper scores. See knot-noise.md."""
from fractions import Fraction as F
from functools import cache
from math import isqrt
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

GRID = 2**64
UNIT = 2**30
V = F(1006, 1000)
H = F(19, 160)


def sqrt_lo(x):
    return F(isqrt(int(x * 2**184)), 2**92)


pi = F("3.1415926535897932384626433832795028")
ROOT = sqrt_lo(2/(pi+F(1,10**34)))
STEP = sqrt_lo(H**3/V)
ERR = F(2, 2**92)


def bounds(i):
    """Maxwell CDF and exp(-x^2/2) at x=i/GRID, 0 <= x <= 4."""
    unit = 10**55
    lo = hi = unit
    a = b = c = d = 0
    # Integrate the exponential series with and without the radial x^2.
    for j in range(90):
        l, r = (lo, hi) if not j % 2 else (-hi, -lo)
        a += l
        b += r
        c += l//(2*j+3)
        d -= -r//(2*j+3)
        den = 2*GRID**2*(j+1)
        lo = lo*i*i//den
        hi = -(-hi*i*i//den)
    # The first omitted term is positive and subsequent magnitudes decrease.
    x = F(i, GRID)
    return (ROOT*x**3*F(c,unit), (ROOT+ERR)*x**3*F(d+hi,unit),
            F(a,unit), F(b+hi,unit))


@cache
def tail(j):
    """Enclose the two boundary terms for the conditional moments."""
    if j == 256:
        return 0, 0, 0, 0
    low, high = 0, 4*GRID
    if not j:
        high = 0
    while low+1 < high:
        m = (low+high)//2
        a, b, _, _ = bounds(m)
        if a*256 > j:
            high = m
        else:
            assert b*256 <= j
            low = m
    l, r = F(low, GRID), F(high, GRID)
    _, fl, _, e1 = bounds(low)
    fr, _, e2, _ = bounds(high)
    assert fl*256 <= j <= fr*256
    return (ROOT*(2+l*l)*e2, (ROOT+ERR)*(2+r*r)*e1,
            ROOT*l**3*e2, (ROOT+ERR)*r**3*e1)


def table():
    for j in range(256):
        a,b,c,d = tail(j)
        e,f,g,h = tail(j+1)
        xl,xr = 256*STEP*(a-f), 256*(STEP+ERR)*(b-e)
        rl,rr = (3-(3+256*(d-g))/V)/2, (3-(3+256*(c-h))/V)/2
        x = (UNIT*xl).__floor__()
        r = (UNIT*rl).__floor__()
        assert 0 < x <= UNIT//4 and -10*UNIT <= r <= 2*UNIT
        assert UNIT*xr <= x+2 and UNIT*rr <= r+2
        yield f"{x} {r}\n"

def main():
    seed = Path(__file__).with_name("local-group-seed.bin")
    assert seed.stat().st_size == 2*40*(73728+1152)
    source = Path(__file__).with_suffix(".cpp")
    with TemporaryDirectory() as work:
        binary = Path(work) / "group-confidence"
        run(["g++", "-std=c++17", "-O3", "-Wall", "-Wextra",
             "-fsanitize=undefined,float-cast-overflow", "-fno-sanitize-recover=all",
             source, "-o", binary], check=True)
        run([binary, seed], input="".join(table()), text=True, check=True)


if __name__ == "__main__":
    main()
