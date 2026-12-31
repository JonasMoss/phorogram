"""Upper confidence bound for the upper graph pressure. See knot-noise.md."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

SITES = 6_000_000
UNIT = 1 << 28
GRID = 1 << 40
H, TEMP = F(19, 160), 20
SCALE = 10**58


def ceil(x, y):
    return -((-x)//y)


def root(x):
    n = isqrt(int(x*SCALE**2))
    return F(n, SCALE), F(n+1, SCALE)


def maxwell(x):
    """Enclose P(L<=x) and E[L 1_{L>x}] for a unit Maxwell variable."""
    assert 0 <= x <= 5
    pi = F("3.1415926535897932384626433832795028841971")
    c, d = root(2/(pi+F(1, 10**40)))[0], root(2/pi)[1]
    low = high = SCALE
    f = g = a = b = 0
    for j in range(120):
        p, q = (-high, -low) if j % 2 else (low, high)
        f += p//(2*j+3)
        g += ceil(q, 2*j+3)
        a += p
        b += q
        low = low*x.numerator**2//(2*(j+1)*x.denominator**2)
        high = ceil(high*x.numerator**2, 2*(j+1)*x.denominator**2)
    # First omitted term positive, then decreasing in absolute value.
    return (c*x**3*f/SCALE, d*x**3*(g+high)/SCALE,
            c*(2+x*x)*a/SCALE, d*(2+x*x)*(b+high)/SCALE)


def classes():
    """Dyadic thinning of each radius interval. Use a separate residual class."""
    step, upper = root(H**3)
    cumulative = 0
    a, b, c, d = maxwell(F(0))
    for j in range(1, 322):
        if j <= 320:
            e, f, g, i = maxwell(F(j, 64))
        else:
            e, f, g, i = F(1), F(1), F(0), F(0)
        p, q = e-b, f-a
        assert 0 < p <= q
        lo, hi = (c-i)/q, (d-g)/p
        assert 0 < lo <= hi <= 6
        if j == 321:
            lo = hi = F(5)
        value = int(UNIT*step*lo)
        assert value > 0 and UNIT*upper*hi <= value+1
        count = int(GRID*p)
        cumulative += count
        assert count > 0 and cumulative <= GRID
        # U intervals with 2*max(L)/2^bits <= 1/64 after clipping.
        bits = (2*min(j, 320)-1).bit_length()
        assert 2*min(j, 320) <= 1 << bits
        yield cumulative, bits, value
        a, b, c, d = e, f, g, i
    assert 0 < GRID-cumulative <= 322
    yield GRID, 0, 0


def logadd():
    """Upper table for log(1+exp(-i/1024))/TEMP, in units 1/UNIT."""
    u = 1 << 58
    decay = sum(F(1, 1024**i*f) for i, f in enumerate([1, 1, 2, 6]))
    x = u
    assert 2*u*9 < 41*3**41*8
    for _ in range(24*1024+1):
        r = ceil(x*u, 2*u+x)
        power, bound = r, 1  # one rounding unit for the tail after order 39
        for j in range(1, 40, 2):
            bound += 2*ceil(power, j)
            power = ceil(power*r*r, u*u)
        yield ceil(bound*UNIT, TEMP*u)
        x = ceil(x*decay.denominator, decay.numerator)


def penalties():
    for q in range(16, 33):
        cost = (q*H)**3/6
        # Hoeffding charge per unit of squared coefficient, summed over one bin.
        charge = TEMP*H**3*q*(q+1)*(q+2)/(12*64**2)
        yield ((cost-charge)*UNIT).__floor__()


def main():
    source = Path(__file__).with_suffix(".cpp")
    seed = source.with_name("local-pressure-seed.bin")
    assert seed.stat().st_size == 14_000_000
    length = SITES*H
    # Close the list cyclically for the bound at cuts. Restore at most
    # one squared endpoint coefficient after opening the cycle again.
    def interior(q):
        return q*(q-1)*(q-2)//3

    for p in range(16, 33):
        for q in range(16, 33):
            assert interior(p)+interior(q)+2*max(p, q)**2 <= 342*(p+q)
    squared = H**3*(342*SITES+1024)
    margin = F(".0195")
    assert (margin*length)**2 > 2*squared*28
    assert (F(2718, 1000))**28 > 10**12
    assert 2*F("1.9")*64*root(3*H)[1] < 160
    assert 32*root(H**3)[1]*6 < 10
    inputs = "".join(f"{count} {bits} {x}\n" for count, bits, x in classes())
    inputs += "".join(f"{x}\n" for x in (*penalties(), *logadd()))
    with TemporaryDirectory() as work:
        binary = Path(work) / "pressure"
        run(["g++", "-std=c++17", "-O3", "-Wall", "-Wextra",
             "-fsanitize=undefined", "-fno-sanitize-recover=all",
             source, "-o", binary], check=True)
        result = run([binary, seed, str(SITES)], input=inputs, text=True,
                     check=True, stdout=-1).stdout.strip()
    mean_upper = F(int(result), UNIT)/length
    upper = mean_upper+160/length+margin
    print("Conditional score bound in millionths", (10**6*mean_upper).__ceil__())
    print("Pressure upper endpoint in millionths", (10**6*upper).__ceil__())
    print("Passes at 0.872" if upper < F(".872") else "Does not pass at 0.872")


if __name__ == "__main__":
    main()
