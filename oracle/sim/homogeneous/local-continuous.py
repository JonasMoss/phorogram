# /// script
# requires-python = ">=3.10"
# dependencies = ["python-flint==0.9.0"]
# ///
"""Replay the continuous-cut statistical test in knot-noise.md."""
import argparse
import csv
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


def loss_diagnostics(endpoint):
    """Secondary arithmetic from the rounded loss endpoint. No resampling."""
    # A printed zero may have been clipped, so it cannot be inverted.
    if not endpoint:
        print('No secondary calculation for a zero endpoint.')
        return
    n = 16384
    assert 36*n == JOINT_WORDS and JOINT_ROWS == 10240
    # E min(Z^2,12) >= .9989. Also check the upper Gaussian tail
    # at 7 is smaller than the mass of a single word.
    assert Q('3.465')**2 > 12 and Q('.4')**2*2*Q('3.14') > 1
    assert (1+Q(6, 4096))**4096 > 400
    assert 4*Q('3.465')*Q('.4')/(400*13) < Q('.0011')
    assert Q('.4')/(7*400**4) < Q(1, P)
    # When any Gaussian word is extreme the control keeps its
    # initial value 12. Bound Z^2 on the union in expectation.
    m, q = 12*n, Q(2, P)
    gain = 12*(m*q-m*(m-1)//2*q*q) - m*q*(1+Q(9*51, 14*n))
    assert Q('.9989') + gain > Q('1.0009')
    improved = 3*(Q('1.0009')-Q('.998'))
    assert improved == Q('.0087')
    print('Secondary loss endpoint at the same error:', Q(endpoint, UNITS) + improved)

    # Invert the very same product. Cubing avoids a rounded r_*.
    bias, factor = Q(361, 1200), Q('15.2')
    target = Q('7.974657')
    assert (bias+target/factor)**3 > Q(9, 16)
    c = 96-3*Q('.998') + 144*Q(JOINT_WORDS-1, P)**2
    floor = c + Q(endpoint, UNITS)

    def p_upper(threshold, credit):
        ratio = (c+threshold-credit)/floor
        return min(Q(1), ratio**JOINT_ROWS/ALPHA_DEN)

    def scaled_up(x):
        return -(-x*UNITS//1)

    for credit in (0, improved):
        print('Additional control credit, p bounds in millionths at equal bins and at eight:',
              credit, scaled_up(p_upper(target, credit)), scaled_up(p_upper(8, credit)))
    if endpoint == 7735609:
        assert p_upper(target, 0) < Q('.0347')
        assert p_upper(target, improved) < Q('.01436')
        assert p_upper(8, improved) < Q('.188')
        assert p_upper(Q('7.986963'), improved) < Q(1, 20)
        assert bias+Q('7.986963')/factor > Q('.826291')
        assert bias+(Q(endpoint, UNITS)+improved)/factor > Q('.810327')
        # Verify the conditional sample-size comparisons in the note.
        g_low, g_high = c+Q('8.007811'), c+Q('8.007814')
        assert (g_low/floor)**JOINT_ROWS < ALPHA_DEN
        assert (g_high/(floor+Q(2, UNITS)))**JOINT_ROWS > ALPHA_DEN
        assert (1+Q('27.64')/65536)**65536 > ALPHA_DEN
        for size, u in ((70000, target), (170000, 8)):
            assert size*(1-(c+u-improved)/g_low) > Q('27.64')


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
        if cap == 48:
            loss_endpoint = lower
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
    print('Post-run diagnostics from this loss endpoint:')
    loss_diagnostics(loss_endpoint)


REFINED_ROWS = 14336
REFINED_SEED = HERE / 'local-refined-seed.bin'
CREDITS = HERE / 'local-refined-credits.csv'
COLUMNS = ['completed', 'control_units', 'loss_units'] + [f'count_{8 << i}' for i in range(11)]


def geometric(product, n, units, alpha_den):
    """Floor of the discounted geometric mean, in millionths."""
    numerator = product * UNITS**n
    denominator = alpha_den * units**n
    lo, hi = 0, 145*UNITS
    while hi-lo > 1:
        mid = (lo+hi)//2
        if denominator*mid**n <= numerator:
            lo = mid
        else:
            hi = mid
    assert denominator*lo**n <= numerator < denominator*(lo+1)**n
    return lo


def refined_checks():
    assert not any(P % j == 0 for j in range(2, isqrt(P)+1))
    assert Q('3.465')**2 > 12 and Q('.4')**2*2*Q('3.14') > 1
    assert (1+Q(6, 4096))**4096 > 400
    assert 4*Q('3.465')*Q('.4')/(400*13) < Q('.0011')
    assert (Q(361, 1200)+Q('7.974657')/Q('15.2'))**3 > Q(9, 16)
    for size in [1, 2, 3, 6, 12]:
        assert geometric((100*SCALE)**size, size, SCALE, 10**size) == 10*UNITS


def refined_confidence(rows):
    n = REFINED_ROWS
    assert len(rows) == n
    assert all(len(r) == 14 and -1 <= r[0] <= 11 and
               0 <= r[1] <= 36*SCALE and 0 <= r[2] <= 48*SCALE and
               0 <= r[3] <= 32 and all(a <= b <= 32 for a, b in zip(r[3:], r[4:]))
               and r[-1] == min(32, max(0, r[2]-1)//SCALE)
               and (r[0] >= 0 or r[2] == 0) for r in rows)
    print('Cumulative level totals at 8 through 8192 cells per unit:',
          *(sum(r[j] for r in rows) for j in range(3, 14)))
    print('Rows dropped:', sum(r[0] < 0 for r in rows))
    print('Completed resolutions histogram:',
          *(sum(r[0] == i for r in rows) for i in range(12)))
    print('Sum of 2J + J2 in units of 1/131072:', sum(r[1] for r in rows))
    rounding = sum(min(32*SCALE, r[2])-r[-1]*SCALE for r in rows)
    clipping = sum(max(0, r[2]-32*SCALE) for r in rows)
    assert rounding + clipping == sum(r[2]-r[-1]*SCALE for r in rows)
    print('Credit lost to rounding and the count cap in units of 1/131072:', rounding, clipping)
    eta = Q(JOINT_WORDS-1, P)**2
    for name, cap in [('Count', 32), ('Loss', 48)]:
        raw = [r[-1]*SCALE if cap == 32 else r[2] for r in rows]
        units = 2*SCALE
        product = prod(96*units + 2*x - 3*r[1] for x, r in zip(raw, rows))
        offset = 96 - Q('4.5')*Q('.9989') + (96+cap)*eta
        print(name, 'raw total in units of 1/131072:', sum(raw))
        print(name, 'mean credit:', sum(raw)/(n*SCALE))
        for e in (12, 6):
            disc = geometric(product, n, units, 10**e)
            lower = max(0, disc + (-offset*UNITS // 1))
            print(name, f'endpoint at 1e-{e}: {lower//UNITS}.{lower%UNITS:06d}')
        for target in (Q(8), Q('7.974657')):
            x = (offset+target)*units
            a, b = x.numerator**n, product*x.denominator**n
            e = 0
            while a*10 <= b:
                e += 1
                a *= 10
            print(name, f'p-value upper bound at {float(target)}: 10^(-{e})')
    print('One-sided errors for each endpoint under independent uniform seed words.')


def paired_confidence(saved, replay):
    """Secondary comparison of N(Q23) and N(Q3) on the same paths."""
    n, tests = REFINED_ROWS, 4*32
    assert len(saved) == len(replay) == n
    pairs = []
    for row, (control, upper) in zip(saved, replay):
        assert len(row) == 14 and 0 <= control == row[1] <= 36*SCALE and 0 <= upper <= 32
        assert row[-1] == min(32, max(0, row[2]-1)//SCALE)
        pairs.append((row[-1], upper))

    # Simultaneous one-sided Hoeffding deductions for the three indicators.
    eta = Q(JOINT_WORDS-1, P)**2
    assert (1+Q(33, 4096))**4096 > tests*ALPHA_DEN
    assert Q(1, 64) + Q(8*33, n) + 16*eta < Q('0.0341')
    assert sum(u for _, u in pairs) == 26025
    print('Sum of upper counts for Q3:', sum(u for _, u in pairs))
    checks = {1: (7084, 13755, 13755, 87729, 5641279),
              7: (5774, 6797, 5092, 41340, 2467665),
              8: (5001, 5780, 4121, 35566, 2072255)}
    print('Level, at level, at or above, gain at least level, total from level,'
          ' lower mean from level in millionths:')
    for j in range(1, 33):
        on = sum(c >= j > u for c, u in pairs)
        above = sum(c >= j and c > u for c, u in pairs)
        gain = sum(c-u >= j for c, u in pairs)
        excess = [max(0, c-max(j-1, u)) for c, u in pairs]
        # Reuse the two controls for the number of crossings at or above j.
        units = 2*SCALE
        factors = prod((96+x)*units - 3*r[1] for x, r in zip(excess, saved))
        offset = 96 - Q('4.5')*Q('.9989') + (96+33-j)*eta
        disc = geometric(factors, n, units, tests*ALPHA_DEN)
        lower = max(0, disc + (-offset*UNITS // 1))
        if j in checks:
            assert (on, above, gain, sum(excess), lower) == checks[j]
        print(j, on, above, gain, sum(excess), lower, flush=True)
    print('Subtract 0.0341 from each indicator frequency. Combined one-sided error 1e-12.')
    # Separate descriptive statistic, outside the 128 simultaneous bounds.
    block = sum(u < 3 and c >= 8 for c, u in pairs)
    assert block == 3055
    print('Exploratory count crossing three through eight on the same path:', block)


def compare_charge(rows, saved):
    """Exploratory pair and triple lower bounds on coarse range labels."""
    assert len(rows) == len(saved)
    assert all(len(row) == 7 and row[:2] == old[3:5] and row[2] in (0, 1)
               and 0 <= row[3] <= row[4] <= row[6] <= 32 and row[3] <= row[5] <= row[6]
               and (row[2] or not row[6]) for row, old in zip(rows, saved))
    print('Paths', len(rows), 'unusable', sum(not r[2] for r in rows))
    print('Method, total through 8 and 16 cells per unit, paths reaching levels one and four')
    for name, i in [('original', 0), ('labels', 3), ('labels + charges', 5)]:
        print(name, sum(r[i] for r in rows), sum(r[i+1] for r in rows),
              sum(r[i+1] >= 1 for r in rows), sum(r[i+1] >= 4 for r in rows))
    print('Paths gaining from charges', sum(r[6] > r[4] for r in rows))


def compare_upper(bounds, saved):
    """Bracket the clipped loss and the strict count on each common path."""
    assert len(bounds) == len(saved)
    gaps = []
    for (v, local), row in zip(bounds, saved):
        assert local in (0, 1) and v >= -1 and (not local or v >= 0)
        hi = 48*SCALE if v < 0 else min(48*SCALE, 4*v)
        count = min(32, max(0, hi-1)//SCALE)
        assert 0 <= row[2] <= hi and 0 <= row[-1] <= count
        gaps.append((row[-1], count, count-row[-1], hi-row[2]))
    print('Exploratory brackets on', len(gaps), 'paths, unusable', sum(v < 0 for v, _ in bounds))
    print('Subset, paths, lower and upper count sums, exact counts, widths <= 2,')
    print('total clipped loss width in units of 1/2^17')
    for label, group in [('all', gaps),
                         ('local', [r for r, (_, local) in zip(gaps, bounds) if local]),
                         ('fallback', [r for r, (_, local) in zip(gaps, bounds) if not local])]:
        print(label, len(group), sum(r[0] for r in group), sum(r[1] for r in group),
              sum(r[2] == 0 for r in group), sum(r[2] <= 2 for r in group),
              sum(r[3] for r in group))


def compare_coarse(rows, saved):
    """Descriptive comparison on a common prefix. No new confidence claim."""
    labels = ['original', 'endpoints', 'extrema', '1/64', '1/32', '1/16']
    assert len(rows) == len(saved)
    assert all(len(row) == len(labels) and all(0 <= x <= 32 for x in row) for row in rows)
    assert [row[0] for row in rows] == [row[COLUMNS.index('count_32')] for row in saved]
    print('Paths', len(rows), 'through 32 cells per floor')
    print('Witnesses, count sum, paths reaching level four')
    for name, col in zip(labels, zip(*rows)):
        print(name, sum(col), sum(x >= 4 for x in col))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='small tests and saved arithmetic')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--charge', action='store_true', help='diagnostic pair and triple costs')
    mode.add_argument('--upper', action='store_true', help='diagnostic upper and lower brackets')
    mode.add_argument('--coarse', action='store_true', help='diagnostic using only cell ranges')
    mode.add_argument('--crossings', action='store_true', help='pair saved credits with unit lattices')
    mode.add_argument('--refine', action='store_true', help='fixed test with late cost pruning')
    mode.add_argument('--joint', action='store_true', help='separate two-extrema test')
    args = parser.parse_args()
    if args.crossings or args.coarse or args.upper or args.charge:
        args.refine = True
    if args.refine:
        args.joint = True
    if not __debug__ or sys.byteorder != 'little':
        sys.exit('Enable assertions and use a little-endian host.')
    with TemporaryDirectory() as tmp:
        binary = Path(tmp)/'continuous'
        flags = ['-fsanitize=undefined', '-fno-sanitize-recover=all'] if args.check else []
        if args.charge:
            flags += ['-DCHARGE']
        if args.upper:
            flags += ['-DUPPER']
        if args.coarse:
            flags += ['-DCOARSE']
        if args.crossings:
            flags += ['-DRIGID']
        if args.refine:
            refined_checks()
            flags += ['-DREFINE']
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
        if args.refine:
            seed = REFINED_SEED.read_bytes()
            assert len(seed) == 4*(JOINT_WORDS+4*(REFINED_ROWS-1))
            with CREDITS.open(newline='') as f:
                reader = csv.reader(f)
                assert next(reader) == COLUMNS
                saved = [list(map(int, row)) for row in reader]
            if args.upper or args.charge:
                n = 8 if args.check else 256
                prefix = seed[:4*(JOINT_WORDS+4*(n-1))]
                result = subprocess.check_output([binary, str(n)], input=data+prefix, env=env)
                compare = compare_upper if args.upper else compare_charge
                compare([list(map(int, line.split())) for line in result.splitlines()], saved[:n])
                return
            if args.coarse:
                n = 8 if args.check else 2048
                prefix = seed[:4*(JOINT_WORDS+4*(n-1))]
                result = subprocess.check_output([binary, str(n)], input=data+prefix, env=env)
                compare_coarse([list(map(int, line.split())) for line in result.splitlines()],
                               saved[:n])
                return
            if args.crossings:
                result = subprocess.check_output([binary, str(REFINED_ROWS)], input=data+seed, env=env)
                paired_confidence(saved, [list(map(int, line.split())) for line in result.splitlines()])
                return
            n = 8 if args.check else REFINED_ROWS
            prefix = seed[:4*(JOINT_WORDS+4*(n-1))]
            result = subprocess.check_output([binary, str(n)], input=data+prefix, env=env)
            actual = [list(map(int, line.split())) for line in result.splitlines()]
            if actual != saved[:n] or len(actual) != n:
                raise RuntimeError('Refinement replay differs from the saved credits')
            if args.check:
                print('Recomputed the first eight paths. Using saved credits for the products.')
                refined_confidence(saved)
            else:
                refined_confidence(actual)
            return
        if args.check:
            if args.joint:
                print('Arithmetic only, assuming the published loss endpoint 7.735609:')
                loss_diagnostics(7735609)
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
