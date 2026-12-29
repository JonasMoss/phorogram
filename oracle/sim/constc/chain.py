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
from tempfile import TemporaryDirectory

from flint import arb, ctx

from bound import CHAIN_CUBIC, NOISE, UPPER
from excursion import moment_bounds

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

# (number of terminal length cells on [0,4], number of detached length
# cells in the square-root coordinate on [0,1.5], number of curvature bins on [0,2])
GRIDS = [(960, 1, 192), (176, 48, 44), (56, 20, 18), (28, 11, 11)]


def up(x):
    n = int((x.upper()*2**46).ceil().unique_fmpz())
    assert 0 <= n < 2**53 and x <= arb(n)/2**46
    return n


def down(x):
    n = int((x.lower()*2**46).floor().unique_fmpz())
    assert 0 <= n < 2**53 and x >= arb(n)/2**46
    return n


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
        S = (lambda y:(x*y).sinh()/x) if j else (lambda y:y)
        def H(y):
            return (S(y)**3/(S(1-y)*S(1))).sqrt()
        # Integrate the degree-two covariance on distinct cells.
        vals = [(b-a)*H((a+b)/2) for a,b in zip(mesh, mesh[1:])]
        acc = v = arb(0)
        for h, r in zip(vals, reversed(vals)):
            v += acc*r
            acc += h
        sd = (8*v/(3*arb.pi())).sqrt()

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
    return [down(a), up(b), down(mass(alpha)), down(m), up(m), down(log_mean.exp()),
            up(var), *(up(power_mean(p)) for p in [2, 3, 5, 8]),
            *(up(power_mean(4, k)) for k in [4, 8, 16, 32])]


def mesh(n, detached):
    def endpoint(i):
        u = Fraction(i, n)
        # Concentrate cells near the short pieces.
        f = (30*u/(33-13*u))**2 if detached else 20*u/(11-6*u)
        return int(2**20*f)
    return [length_cell(endpoint(i), endpoint(i+1), 1 if detached else 3)
            for i in range(n)]


def inputs(grids):
    def lines():
        yield from harmonic_table()
        for j, (n, m, q) in enumerate(grids, 1):
            yield [j, n, m, q]
            yield from mesh(n, False)
            yield from mesh(m, True)
    return ''.join(' '.join(map(str, row))+'\n' for row in lines())


def compile_integrator(exe):
    src = Path(__file__).with_suffix('.cpp')
    subprocess.run([os.environ.get('CXX', 'g++'), '-std=c++17', '-O3', '-fopenmp',
                    '-fno-math-errno', '-ffp-contract=off', str(src), '-o', str(exe)],
                   check=True)


def run(data):
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/'integrate'
        compile_integrator(exe)
        env = {**os.environ, "OMP_NUM_THREADS": os.getenv("OMP_NUM_THREADS", "4")}
        result = subprocess.run([exe], input=data, text=True, stdout=subprocess.PIPE,
                                env=env, check=True)
    return [int(s) for s in result.stdout.splitlines()]


def combine(sums, cubic, noise):
    floors = [55726, 16735, 4005, 695]
    if len(sums) != len(floors) or any(type(v) is not int or not 0 < v < 2**53 for v in sums):
        raise ValueError("Invalid chain integrals")
    h = Fraction(7, 4)
    pi = arb.pi()
    for j, (credit, floor) in enumerate(zip(sums, floors), 1):
        saving = arb(credit)*(1 if j == 1 else 2)/2**38
        saving /= 7*pi*(2*(2*pi).sqrt())**j
        print(f"Depth {j}, raw units {credit}, saving at least {saving.lower()}", flush=True)
        assert saving > arb(floor)/10**6, f"insufficient depth {j} saving"
    cost = Fraction(cubic)*h*h+Fraction(noise)/h-Fraction(sum(floors), 10**6)
    assert 0 < cost < Fraction(UPPER), "rounded savings do not imply the stated bound"
    print(f"Using the rounded savings gives C <= {cost} < {UPPER}", flush=True)
    return UPPER


def certify(cubic=CHAIN_CUBIC, noise=NOISE):
    with ctx.workprec(120):
        return combine(run(inputs(GRIDS)), cubic, noise)


if __name__ == '__main__':
    certify()
