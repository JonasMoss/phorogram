# /// script
# requires-python = ">=3.10"
# dependencies = ["python-flint==0.9.0"]
# ///
"""Deterministic integration of (27) and (28) in brownian-constant.md §3m."""
from fractions import Fraction
from math import comb
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory, TemporaryFile
from time import monotonic

from flint import arb, ctx

from bound import CHAIN_CUBIC, CHAIN_NOISE, UPPER
from excursion import moment_bounds

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

# Per depth, give the terminal and detached cell counts, then the number
# of equal curvature bins on [0,2]. The length ranges are set in mesh().
GRIDS = [(800, 1, 180), (168, 48, 42), (54, 20, 18), (28, 11, 11), (18, 7, 7)]


def up(x):
    n = int((x.upper()*2**46).ceil().unique_fmpz())
    assert 0 <= n < 2**53 and x <= arb(n)/2**46
    return n


def down(x):
    n = int((x.lower()*2**46).floor().unique_fmpz())
    assert 0 <= n < 2**53 and x >= arb(n)/2**46
    return n


def area_sd(x, mesh):
    """Lower bound for the standard deviation of the harmonic area."""
    one = arb(1)

    def S(y):
        return (x*y).sinh()/x if not x.is_zero() else y

    den = S(one)

    def factors(s):
        a, b = S(s), S(1-s)
        r = a/b
        h = a*(r/den).sqrt()
        return h, h*r, h*r*r

    # Keep degrees 2, 4 and 6. On a triangle inside one cell,
    # both factors are at least their values at the outer endpoints.
    left = [factors(a) for a in mesh[:-1]]
    mid = [factors((a+b)/2) for a, b in zip(mesh, mesh[1:])]
    prefix = [arb(0)]*3
    total = arb(0)
    coefficients = (arb(4)/3, one/15, one/70)
    for i, (a, b) in enumerate(zip(mesh, mesh[1:])):
        width = b-a
        for j, c in enumerate(coefficients):
            total += c*width*(2*prefix[j]*mid[-i-1][j]+width*left[i][j]*left[-i-1][j])
            prefix[j] += width*mid[i][j]
    return (total/arb.pi()).sqrt()


def harmonic_table(m=80):
    half = [arb(j*j)/(2*m*m) for j in range(m+1)]
    mesh = half + [1-s for s in reversed(half[:-1])]

    def quadrature(a, b, k):
        # Integrals of s^n (s-s^2)^k. Use the weighted center for Jensen.
        def weight(n):
            return sum((-1)**r*comb(k, r)*(b**p-a**p)/p
                       for r in range(k+1) for p in [k+r+n+1])
        w = weight(0)
        return w, weight(1)/w

    rules = [[quadrature(a, b, k) for a, b in zip(mesh, mesh[1:])] for k in range(3)]
    for j in range(1025):
        x = arb(j)/64

        def mean(s):
            v = (x*s).sinh()*(x*(1-s)).sinh()/(x*x.sinh()) if j else s*(1-s)
            return (8*v/arb.pi()).sqrt()

        mu, mp, mpp = (sum(w*mean(s) for w, s in rule) for rule in rules)
        A, B, G, R = moment_bounds(x, mesh, True)
        mean_lo = sum((b-a)*(mean(a)+mean(b))/2 for a,b in zip(mesh,mesh[1:]))
        sd = area_sd(x, mesh)
        tr = 3*(x/x.tanh()-1)/(2*x*x) if j else arb(1)/2
        entropy = -(3*(x/x.sinh()).log()+x*x*tr)/2 if j else arb(0)
        var = R-mean_lo**2
        if j <= 363:  # maximum comparison frequency for leg lengths up to four
            assert mu >= arb(3)/8 and mu < arb(3)/4
        assert var > 0
        yield [up(v) for v in (mu, mp, mpp, A, B, G, var, tr, entropy)] + [down(sd)]


def length_cell(a, b, alpha):
    # Base density D^(alpha-1). All boundaries are exact binary rationals.
    a, b = arb(a)/2**20, arb(b)/2**20
    alpha = arb(alpha)/2

    def mass(p):
        return (b**p-a**p)/p

    def power_mean(p, tilt=0):
        n = alpha+tilt
        return (mass(n+p)/mass(n)).root(p)

    log_mean = (b.log()*b**alpha-(a.log()*a**alpha if not a.is_zero() else 0))/(b**alpha-a**alpha)-1/alpha
    m = power_mean(1)
    var = power_mean(2)**2-m**2
    # Inside a piece, split D^r evenly between the two path factors.
    # A monomial D^a on one side then uses sqrt(E[D^(r+2a)]/E[D^r]).
    def ratio(r, twice_a):
        return (mass(alpha+r+twice_a)/mass(alpha+r)).sqrt()

    def factors(r):
        excess = ratio(r, 2)-power_mean(2*r)
        assert excess > 0
        return up(excess), up(ratio(r, 4)), up(ratio(r, 1))

    return [down(a), up(b), down(mass(alpha)), down(m), up(m), down(log_mean.exp()),
            up(var), *(up(power_mean(p)) for p in [2, 3, 4, 5, 8]),
            *factors(1), *factors(2), up(ratio(6, 2)),
            *(up(power_mean(4, k)) for k in [4, 8, 16, 32])]


def mesh(n, detached, j):
    def endpoint(i):
        u = Fraction(i, n)
        # Concentrate cells near the short pieces.
        if detached:
            f = (12*u/(15-7*u))**2 if j <= 3 else (11*u/(12-4*u))**2
        else:
            f = (20*u/(11-6*u) if j <= 2 else
                 3*u/(2-u) if j == 3 else 5*u/(4-2*u))
        return int(2**20*f)
    return [length_cell(endpoint(i), endpoint(i+1), 1 if detached else 3)
            for i in range(n)]


def inputs(grids):
    def lines():
        yield from harmonic_table()
        for j, (n, m, q) in enumerate(grids, 1):
            yield [j, n, m, q]
            yield from mesh(n, False, j)
            yield from mesh(m, True, j)
    return ''.join(' '.join(map(str, row))+'\n' for row in lines())


def compile_integrator(exe):
    src = Path(__file__).with_suffix('.cpp')
    subprocess.run([os.environ.get('CXX', 'g++'), '-std=c++17', '-O3', '-fopenmp',
                    '-fno-math-errno', '-ffp-contract=off', str(src), '-o', str(exe)],
                   check=True)


def run(data, *, progress=False):
    with TemporaryDirectory() as tmp, TemporaryFile(mode='w+') as source:
        exe = Path(tmp)/'integrate'
        compile_integrator(exe)
        env = {**os.environ, "OMP_NUM_THREADS": os.getenv("OMP_NUM_THREADS", "4")}
        # The input can exceed a pipe buffer. Read each completed depth as
        # it arrives, but return no credits until the integrator exits cleanly.
        source.write(data)
        source.seek(0)
        start = monotonic()
        sums = []
        with subprocess.Popen([exe], stdin=source, text=True, stdout=subprocess.PIPE,
                              env=env) as process:
            for line in process.stdout:
                sums.append(int(line))
                if progress:
                    print(f"Integrated hull depth {len(sums)} after {monotonic()-start:.1f}s",
                          flush=True)
            if process.wait():
                raise subprocess.CalledProcessError(process.returncode, process.args)
    return sums


def combine(sums, cubic, noise):
    floors = [5576109, 1679974, 411658, 78579, 10041]
    units = 10**8
    if len(sums) != len(floors) or any(type(v) is not int or not 0 < v < 2**53 for v in sums):
        raise ValueError("Invalid chain integrals")
    h = Fraction(7, 4)
    pi = arb.pi()
    for j, (credit, floor) in enumerate(zip(sums, floors), 1):
        saving = arb(credit)*(1 if j == 1 else 2)/2**38
        saving /= 7*pi*(2*(2*pi).sqrt())**j
        print(f"Depth {j}, raw units {credit}, saving at least {saving.lower()}", flush=True)
        assert saving > arb(floor)/units, f"insufficient depth {j} saving"
    cost = Fraction(cubic)*h*h+Fraction(noise)/h-Fraction(sum(floors), units)
    assert 0 < cost < Fraction(UPPER), "rounded savings do not imply the stated bound"
    print(f"Using the rounded savings gives C <= {cost} < {UPPER}", flush=True)
    return UPPER


def certify(cubic=CHAIN_CUBIC, noise=CHAIN_NOISE):
    with ctx.workprec(120):
        return combine(run(inputs(GRIDS), progress=True), cubic, noise)


if __name__ == '__main__':
    certify()
