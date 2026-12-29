"""Gamma mixture bounds for rigid phases in the continuous radius-six count. See knot-noise.md."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from pathlib import Path
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def determinant(matrix):
    """Fraction-free elimination with row swaps."""
    a = [row[:] for row in matrix]
    n, sign, last = len(a), 1, 1
    for i in range(n-1):
        if not a[i][i]:
            j = next((r for r in range(i+1, n) if a[r][i]), None)
            if j is None:
                return 0
            a[i], a[j] = a[j], a[i]
            sign = -sign
        for l in range(i+1, n):
            for j in range(i+1, n):
                t = a[i][i]*a[l][j]-a[l][i]*a[i][j]
                assert t % last == 0
                a[l][j] = t//last
        last = a[i][i]
    return sign*a[-1][-1]


# q=4/scale, where scale is the variance of the independent Gaussian part.
SCALES = {3: (9, 27, 27), 4: (16, 32, 48, 32)}


def coefficients(n, mask):
    # Time t=0 denotes -2, time 4*n denotes +2. Each unit bin is n steps.
    # Intersect with the loss window [n,3*n] before normalizing.
    times, c, phases = [], [], []
    for phase, q in enumerate(SCALES[n]):
        if not (mask >> phase & 1):
            continue
        for t in range(phase, 3*n+1, n):
            overlap = max(0, min(t+n, 3*n)-max(t, n))
            if overlap:
                assert overlap*q % (n*n) == 0
                times.append(t)
                c.append(overlap*q//(n*n))
                phases.append(phase)
    rows = range(len(times))
    a = [[c[i]*max(0, n-abs(times[i]-times[j])) for j in rows] for i in rows]
    b = [[z-int(i == j) for j, z in enumerate(row)] for i, row in enumerate(a)]
    assert all(determinant([row[:m] for row in b[:m]]) > 0 for m in range(1, len(a)+1))
    p = {}
    for h in product([0, 1], repeat=len(rows)):
        e = tuple(sum(bit for i, bit in zip(rows, h) if phases[i] == j) for j in range(4))
        val = determinant([y if x else z for x, y, z in zip(h, b, a)])
        p[e] = p.get(e, 0)+(-1)**sum(h)*val
    # The ordering must match the rectangular coefficient array in C++.
    degree = [2 if i == 0 else 3 for i in range(n) if mask >> i & 1]
    assert len(times) == sum(degree)
    assert sum(p.values()) == 1 and len(p) == 4**len(degree)*(3 if mask & 1 else 4)//4
    return [p[r] for r in sorted(p)]


def failure(j, n, phase, length):
    # Lower CDFs for shapes m+1 or m+3/2 and argument x/8.
    side = phase > 0
    x = j*SCALES[n][phase]
    scale, power, unit = 10**120, 1 << 44, 10**5
    v = scale-(x*scale+8*power-1)//(8*power)
    while power > 1:
        v = v*v//scale
        power //= 2
    if side:
        v = 2*v*isqrt(scale**2*x*10**6//(8*3141593))//scale
    terms = [v]
    for i in range(1, 401):
        terms.append(terms[-1]*x//(4*(2*i+int(side))))
    tail = 0
    out = []
    for i in range(400, 0, -1):
        tail += terms[i]
        if i <= length:
            out.append(tail*unit//scale)
    assert len(out) == length and all(0 <= u <= unit for u in out)
    return out[::-1]


def data(n, lengths):
    yield str(n)+' '+' '.join(map(str, lengths))
    for j in range(1, 33):
        for i, length in enumerate(lengths):
            yield ' '.join(map(str, failure(j, n, i, length))) if i < n else '0'
    for mask in range(1, 1 << n):
        p = coefficients(n, mask)
        # Round up for even-sized intersections and down for odd ones.
        scale = isqrt(p[0])*10**18
        start = isqrt(scale**2//p[0])
        if mask.bit_count()%2 == 0 and start**2*p[0] < scale**2:
            start += 1
        yield f'{scale//10**16} {start}'
        yield ' '.join(map(str, p))


def mean(tail):
    """Interpolate in x^6 through 32, then use the unshifted lattice."""
    left, integral = 10**9, Q(0)
    for j, right in enumerate(tail):
        # Average position in [j^6,(j+1)^6] as x runs from j to j+1.
        frac = (Q((j+1)**7-j**7, 7)-j**6)/((j+1)**6-j**6)
        integral += left+(right-left)*frac
        left = right
    # Beyond 32 use the last bound up to 48 and the exact exponential
    # integral thereafter. Bound exp(-6) using the binomial theorem.
    remainder = 16*Q(left, 10**9)+8/Q(1+Q(6, 4096))**4096
    return Q(361, 1200)+(integral/10**9+remainder)/Q('15.2')


def report(n, tail):
    assert len(tail) == 32 and all(0 < v < 10**9 for v in tail)
    # Monotonicity also allows using any earlier upper bound.
    upper = [min(tail[:i+1]) for i in range(32)]
    for j, value in enumerate(upper, 1):
        print('Phase count, level and upper bound in billionths:', n, j, value)
    ceilings = [10**6*i+(sum(upper[i:])+999)//1000 for i in (0, 4, 5, 6, 7)]
    print('Upper bounds after 0,4,5,6,7 in millionths:', *ceilings)
    cost = -(-mean(upper)*10**6//1)
    print('Upper mean in millionths:', cost)
    if n == 3:
        assert ceilings == [3868781, 5585621, 6282777, 7041237, 7847616]
    else:
        assert ceilings == [3461727, 5346729, 6081195, 6871727, 7705355]
        assert cost == 575957


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--thirds', action='store_true', help='shorter three-phase calculation')
    n = 3 if parser.parse_args().thirds else 4
    sizes = (96, 192, 192, 1) if n == 3 else (76, 150, 214, 150)
    with TemporaryDirectory() as work:
        exe = Path(work) / 'mixture'
        run(['g++', '-std=c++17', '-O3', '-Wall', '-Wextra', '-Werror',
             Path(__file__).with_suffix('.cpp'), '-o', exe], check=True)
        text = '\n'.join(data(n, sizes))+'\n'
        out = run([exe], input=text, text=True, stdout=PIPE, check=True)
        report(n, list(map(int, out.stdout.split())))
