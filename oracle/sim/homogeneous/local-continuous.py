# /// script
# requires-python = ">=3.10"
# dependencies = ["python-flint==0.9.0"]
# ///
"""Replay the continuous-cut statistical test in knot-noise.md."""
import argparse
from array import array
from fractions import Fraction as Q
from math import isqrt, prod
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from flint import arb, ctx

HERE = Path(__file__).resolve().parent
P = 2**31 - 1
WORDS = 24 * 65536
ROWS = 12288
ALPHA_DEN = 10**12
OFFSET = 80
UNITS = 10**6
SEED = HERE / 'local-continuous-seed.bin'


def tables():
    """Quantile and negative-log secants on dyadic probability bands."""
    with ctx.workprec(110):
        table = array('d')
        g = 4096
        for normal in [True, False]:
            for k in range(31 - normal):
                for i in range(g, 2*g):
                    p = arb(i)*2**k / (g*2**31)
                    z = (1-2*p).erfinv()*arb(2).sqrt() if normal else -p.log()
                    v = float(z)
                    assert abs(z-v) < arb(2)**-44
                    table.append(v)
            table.append(0.)
        assert len(table) == 61*g+2 and table.itemsize == 8
        assert 1/(4*g*g) + 2**-39 < 2e-8
        assert (arb(2)**15).log() > 10
        assert (-arb(26)).exp()*(WORDS//2) < arb(5)/10**6
        return table.tobytes()


def confidence(rows):
    """Invert the product test. Round down after all error allowances."""
    assert len(rows) == ROWS
    assert all(len(row) == 10 and -1 <= row[0] <= 9 and
               0 <= row[1] <= 32 and all(a <= b <= 32 for a, b in zip(row[1:], row[2:]))
               for row in rows)
    assert not any(P % j == 0 for j in range(2, isqrt(P)+1))
    totals = [sum(row[j] for row in rows) for j in range(1, 10)]
    print('Cumulative level totals at 8 through 2048 cells per unit:', *totals)
    print('Rows dropped:', sum(row[0] < 0 for row in rows))
    print('Rows ending early below 32:', sum(0 <= row[0] < 9 and row[-1] < 32 for row in rows))
    print('Mean credit:', totals[-1]/ROWS)
    lhs = prod(OFFSET+row[-1] for row in rows)*UNITS**ROWS
    lo, hi = 0, (OFFSET+32)*UNITS
    while hi-lo > 1:
        mid = (lo+hi)//2
        if ALPHA_DEN*mid**ROWS <= lhs:
            lo = mid
        else:
            hi = mid
    penalty = (OFFSET+32)*Q(WORDS-1, P)**2 + 32*Q(5, 10**6)
    return max(0, lo - OFFSET*UNITS + (-penalty*UNITS // 1))


JOINT_WORDS = 36 * 16384
JOINT_ROWS = 10240
JOINT_SEED = HERE / 'local-joint-seed.bin'
SCALE = 2**17


def extra_table():
    with ctx.workprec(110):
        values = array('q', (int(((-arb(j)/2048).exp()*2**60).floor().unique_fmpz())
                             for j in range(48*2048+1)))
        assert values.itemsize == 8
    return values.tobytes()


def check_series(lines):
    """Cross-check the image sums against the killed heat kernel."""
    with ctx.workprec(220):
        pi = arb.pi()

        def cdf(d, u, v):
            if u == 0:
                return arb(0)
            r = d+u+v
            a = pi*u/r
            b = pi*(d+u)/r
            c = -(pi*64/r)**2/2
            n = 1+r//10
            tail = (c*(n+1)**2).exp() / (1-(c*(2*n+3)).exp())
            main = sum((a*j).sin()*(b*j).sin()*(c*j*j).exp() for j in range(1, n+1))
            return ((2*pi).sqrt() * (arb(d)**2/8192).exp() * 128/r *
                    (main+arb(0, tail)))

        assert len(lines) == 600
        for line in lines:
            d, u, v, joint, lo, hi = map(int, line.split())
            f = cdf(d, u, v)
            assert abs(f*2**60 - joint) < 2048
            def survival(i):
                return (-arb(i)*(i+d)/2048).exp()
            ratio = P*(f-cdf(d, u-1, v))/(survival(u-1)-survival(u))
            # CDF in [0,1] also holds when too near 0 or 1 to resolve.
            assert (lo == 0 or lo < ratio) and (hi == P or ratio < hi)


def joint_confidence(rows):
    """Two fixed tests on the same second sample. No pooling."""
    assert len(rows) == JOINT_ROWS
    assert all(len(r) == 14 and -1 <= r[0] <= 11 and
               0 <= r[1] <= 12*SCALE and 0 <= r[2] <= 48*SCALE and
               0 <= r[3] <= 32 and all(a <= b <= 32 for a, b in zip(r[3:], r[4:]))
               and r[-1] == min(32, max(0, r[2]-1)//SCALE)
               and (r[0] >= 0 or r[2] == 0) for r in rows)
    assert not any(P % j == 0 for j in range(2, isqrt(P)+1))
    print('Cumulative level totals at 8 through 8192 cells per unit:',
          *(sum(r[j] for r in rows) for j in range(3, 14)))
    print('Rows dropped:', sum(r[0] < 0 for r in rows))
    print('Completed resolutions histogram:',
          *(sum(r[0] == i for r in rows) for i in range(12)))
    eta = Q(JOINT_WORDS-1, P)**2
    for name, cap in [('Count', 32), ('Loss', 48)]:
        raw = [r[-1]*SCALE if cap == 32 else r[2] for r in rows]
        product = prod(96*SCALE + x - 3*r[1] for x, r in zip(raw, rows))
        correction = (96+cap)*eta - 3*Q(998, 1000)
        numerator = product * UNITS**JOINT_ROWS
        denominator = ALPHA_DEN * SCALE**JOINT_ROWS
        lo, hi = 0, (96+cap)*UNITS
        while hi-lo > 1:
            mid = (lo+hi)//2
            if denominator*mid**JOINT_ROWS <= numerator:
                lo = mid
            else:
                hi = mid
        lower = max(0, lo - 96*UNITS + (-correction*UNITS // 1))
        print(name, 'raw total in units of 1/131072:', sum(raw))
        print(name, 'mean credit:', sum(raw)/(JOINT_ROWS*SCALE))
        print(name, f'statistical lower endpoint {lower//UNITS}.{lower%UNITS:06d}')
        # At the specific null mean <= 8, report an upper p bound.
        reference = (96+8+correction)*SCALE
        a = reference.numerator**JOINT_ROWS
        b = product * reference.denominator**JOINT_ROWS
        e = 0
        while a*10 <= b:
            e += 1
            a *= 10
        print(name, f'p-value upper bound at 8: 10^(-{e})')
    print('Endpoint error at most 1e-12 each under uniform independent seed words.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='tables and small tests only')
    parser.add_argument('--joint', action='store_true', help='separate two-extrema test')
    args = parser.parse_args()
    if not __debug__ or sys.byteorder != 'little':
        sys.exit('Enable assertions and use a little-endian host.')
    with TemporaryDirectory() as tmp:
        binary = Path(tmp)/'continuous'
        flags = ['-fsanitize=undefined', '-fno-sanitize-recover=all'] if args.check else []
        if args.joint:
            flags += ['-DJOINT']
        subprocess.run(['g++', '-std=c++17', '-O3', '-fopenmp', '-fno-fast-math',
                        '-ffp-contract=off', '-Wall', '-Wextra', *flags,
                        HERE/'local-continuous.cpp', '-o', binary], check=True)
        data = tables() + (extra_table() if args.joint else b'')
        env = os.environ.copy()
        env.setdefault('OMP_NUM_THREADS', '4')
        examples = subprocess.check_output([binary, '0'], input=data, env=env)
        if args.joint:
            check_series(examples.splitlines())
        print('Passed small tests', flush=True)
        if args.check:
            return
        if args.joint:
            seed = JOINT_SEED.read_bytes()
            assert len(seed) == 4*(JOINT_WORDS+4*(JOINT_ROWS-1))
            result = subprocess.check_output([binary, str(JOINT_ROWS)], input=data+seed, env=env)
            joint_confidence([list(map(int, line.split())) for line in result.splitlines()])
            return
        seed = SEED.read_bytes()
        assert len(seed) == 4*(WORDS+4*(ROWS-1))
        result = subprocess.check_output([binary, str(ROWS)], input=data+seed, env=env)
    endpoint = confidence([list(map(int, line.split())) for line in result.splitlines()])
    print(f'Statistical lower endpoint {endpoint//UNITS}.{endpoint%UNITS:06d}')
    print('One-sided error at most 1e-12 under uniform independent seed words.')


if __name__ == '__main__':
    main()
