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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='tables and small tests only')
    args = parser.parse_args()
    if not __debug__ or sys.byteorder != 'little':
        sys.exit('Enable assertions and use a little-endian host.')
    with TemporaryDirectory() as tmp:
        binary = Path(tmp)/'continuous'
        flags = ['-fsanitize=undefined', '-fno-sanitize-recover=all'] if args.check else []
        subprocess.run(['g++', '-std=c++17', '-O3', '-fopenmp', '-fno-fast-math',
                        '-ffp-contract=off', '-Wall', '-Wextra', *flags,
                        HERE/'local-continuous.cpp', '-o', binary], check=True)
        data = tables()
        env = os.environ.copy()
        env.setdefault('OMP_NUM_THREADS', '4')
        subprocess.run([binary, '0'], input=data, check=True, env=env)
        print('Passed small tests', flush=True)
        if args.check:
            return
        seed = SEED.read_bytes()
        assert len(seed) == 4*(WORDS+4*(ROWS-1))
        result = subprocess.check_output([binary, str(ROWS)], input=data+seed, env=env)
    endpoint = confidence([list(map(int, line.split())) for line in result.splitlines()])
    print(f'Statistical lower endpoint {endpoint//UNITS}.{endpoint%UNITS:06d}')
    print('One-sided error at most 1e-12 under uniform independent seed words.')


if __name__ == '__main__':
    main()
