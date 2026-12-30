# /// script
# requires-python = ">=3.11"
# dependencies = ["python-flint==0.9.0"]
# ///
"""Replay the lower score validation from knot-noise.md using uv run."""
from fractions import Fraction as F
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from flint import arb, ctx

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
ctx.prec = 150

N = 16384
BATCHES = 20
SIZE = 1536
UNIT = 160**3 * 8
K = 19**3 * 8
H = F(19, 160)
T = N * H
PHASE = 1024
RADIAL = 2048


def lower(x):
    """Nonnegative lower integer with strict error below one."""
    y = int(x.lower().floor().unique_fmpz())
    assert 0 <= y and y <= x and x < y+1
    return y


def cells():
    h = arb(19)/160
    width = arb.pi()/(2*PHASE)
    for i in range(PHASE):
        a, b = width*i, width*(i+1)
        root = (a.cos()-b.cos())/width
        w = ((2*b).sin()-(2*a).sin())/(4*width)
        p = arb(1)/2-w
        pp = arb(3)/8-w+((4*b).sin()-(4*a).sin())/(32*width)
        yield lower(root*(1 << 25)), lower(p*K), lower(pp*K)

    # E[R 1_{R>=r}], Rayleigh law with unit scale.
    def tail(j):
        if j == RADIAL:
            return arb(0)
        u = arb(RADIAL-j)/RADIAL
        x = (-2*u.log()).sqrt()
        return x*u+(arb.pi()/2).sqrt()*(x/arb(2).sqrt()).erfc()

    prev = tail(0)
    for i in range(1, RADIAL+1):
        value = tail(i)
        r = RADIAL*(prev-value)
        assert 0 < r < 5
        yield (lower(UNIT*(h**3).sqrt()*r*(1 << 11)),)
        prev = value
    assert 5*UNIT*(h**3).sqrt()/(1 << 25)+arb(1)/(1 << 11) < 1


def run_batches(source, seed):
    assert seed.stat().st_size == BATCHES * (2*N*4+2)
    data = "".join(" ".join(map(str, row))+"\n" for row in cells())
    with TemporaryDirectory() as temp:
        prog = Path(temp)/"check"
        run(["g++", "-O3", "-std=c++17", "-fsanitize=signed-integer-overflow",
             "-fno-sanitize-recover=all", source, "-o", prog], check=True)
        result = run([prog, seed, str(BATCHES), str(SIZE)], input=data,
                     text=True, stdout=-1, check=True)
    scores = list(map(int, result.stdout.split()))
    assert len(scores) == BATCHES
    return [x/(SIZE*T*UNIT) for x in scores]


def test(scores, z):
    assert F("2.032")**2 > F("1.72")+2*F("1.9")**2/3
    assert F(".069")**2 > H**2/3 and 4*F("2.101")**2 < 18
    tau = 700
    var = F(18, SIZE)/T
    value = F(1)
    for x in scores:
        value *= max(F(0), 1+tau*(x-z))**2/(1+tau**2*var)
    return value


if __name__ == "__main__":
    prog = Path(__file__)
    scores = run_batches(prog.with_suffix(".cpp"), prog.with_name("local-lower-seed.bin"))
    print("Batch scores, rounded down in millionths")
    print(*[x*10**6//1 for x in scores])
    print("Mean in millionths", (sum(scores)*10**6//BATCHES))
    # Largest rejected value on the predeclared grid.
    low, high = 1679999, 1720001
    while high-low > 1:
        mid = (low+high)//2
        if test(scores, F(mid, 10**6)) > 10**12:
            low = mid
        else:
            high = mid
    if low < 1680000:
        raise SystemExit("No rejection")
    print("Lower endpoint in millionths", low)
    print("Product rounded down", test(scores, F(low, 10**6))//1)
    if high <= 1720000:
        print("Product one step higher rounded up", -(-test(scores, F(high, 10**6))//1))
