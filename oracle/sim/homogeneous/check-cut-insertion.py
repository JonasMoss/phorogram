"""Integer upper bound on the cost of forcing the cut at site 64."""
from fractions import Fraction as F
from functools import cache
from math import lcm, isqrt

H = F(19, 160)
if not __debug__:
    raise RuntimeError("Run with assertions enabled")

BETA = F(".95")
C = F("19.6")
DEN = 2*lcm(*range(1, 17))  # multiples for cell and cubic coefficients
S = 10**40


def upper_exp(v):
    # v is an upper bound in units of 1/S.
    t = 1 << 32
    assert v < S*t
    a = -((-S*S*t)//(S*t-v))
    for _ in range(32):
        a = -((-a*a)//S)
    return a


@cache
def edges(start, end):
    """An equally weighted mixture from start to end."""
    s = end-start
    assert 16 <= s <= 47
    gaps = [(s,)] if s < 32 else [(i, s-i) for i in range(16, s-15)]
    a, f = [0]*112, [0]*112
    cost = 0
    assert DEN % (2*len(gaps)) == 0
    weight = DEN//len(gaps)
    for path in gaps:
        j = start
        for q in path:
            assert 16 <= q <= 32
            cost += weight*q**3
            a[j] += weight*q//2
            a[j+q] += weight*q//2
            f[j] += weight*q//2
            f[j+q] -= weight*q//2
            for k in range(1, q):
                f[j+k] += weight*(q-2*k)
            j += q
    return a, f, cost


def paths(cutoff):
    yield [48, 80]
    for x in range(17, 49):
        for i in range(max(x+16, 49), min(x+32, 79)+1):
            for j in [i]+list(range(i+16, 80)):
                for y in range(max(j+16, 80), min(j+32, 111)+1):
                    local = [x, i, y] if i == j else [x, i, j, y]
                    if 32 < x <= cutoff:
                        for z in range(16, x-15):
                            yield [0, z]+local
                    else:
                        yield local


@cache
def forced():
    blocks = [edges(i, i+16) for i in range(0, 64, 16)]
    a, f, c = zip(*blocks)
    return list(map(sum, zip(*a))), list(map(sum, zip(*f))), sum(c)


@cache
def gaussian(beta, precision):
    # First bound pi via Machin's formula.
    def series(x):
        a = sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(48))
        return a, a+x**97/97
    a, b = series(F(1, 5))
    c, d = series(F(1, 239))
    lo, hi = 16*a-4*d, 16*b-4*c
    lam = beta*beta*H**3/(DEN**2*precision)
    d0 = isqrt(int(2*lam*S*S/hi))
    d1 = isqrt(int(2*lam*S*S/lo))+1

    @cache
    def J(p):
        x = lam*p*p
        assert x <= 16
        u, v = sorted((p*d0, p*d1))
        a, b, c, d = S, S, u, v
        l, r = a+c, b+d
        t, s = x.numerator, x.denominator
        for j in range(2, 172):
            a, b, c, d = c, d, a*t//(s*j), -((-b*t)//(s*j))
            l += c
            r += d
        tail = max(abs(a),abs(b))+max(abs(c),abs(d))
        return l-tail, r+tail

    @cache
    def moment(a, f):
        assert f >= 0
        p, q = a+f, a-f
        if p == q:
            x = 1+lam*p*p
            return (x*J(p)[1]).__ceil__()+max(d0*p,d1*p)
        return -((min(q*v for v in J(q))-max(p*v for v in J(p)))//(p-q))
    return moment, lambda a: max(d0*a,d1*a)


def determinant(v):
    # Lower bound for log(1+d) through degree 18.
    d = v-1
    assert 0 <= d <= F(1, 4)
    log = sum((-1)**(j+1)*d**j/j for j in range(1, 19))
    return (3*S*(d-log)/2).__ceil__()


def exact(A, F0, precision, cutoff, beta, cap):
    assert 32 <= cutoff <= 47
    assert len(A) == len(F0) == 112
    assert all(isinstance(v, int) for v in A+F0)
    assert beta > 0
    assert len(precision) == 112
    moments = [gaussian(beta, v)[0] for v in precision]
    first = gaussian(beta, F(1))[1]
    expconst = 2*first(sum(A))-(S*beta*cap).__floor__()
    expconst += sum(map(determinant, precision))
    coeff = S*beta*H**3/(6*DEN)
    total = count = 0
    for path in paths(cutoff):
        x, y = path[0], path[-1]
        a0, f0, c0 = edges(x, 64) if x else forced()
        a1, f1, c1 = edges(64, y)
        a = [-i-j-k for i, j, k in zip(a0, a1, A)]
        f = [-i-j-k for i, j, k in zip(f0, f1, F0)]
        cub = c0+c1
        for i, j in zip(path, path[1:]):
            width = j-i
            assert 16 <= width <= 32
            cub -= DEN*width**3
            w = DEN*width//2
            a[i] += w
            f[i] += w
            a[j] += w
            f[j] -= w
            for l in range(1, width):
                f[i+l] += DEN*(width-2*l)
        val = S
        assert sum(a) == -sum(A)
        for p, q, moment in zip(a, f, moments):
            if p or q:
                z = moment(p, abs(q))
                assert z > 0
                val = -((-val*z)//S)
        m = upper_exp((coeff*cub).__ceil__()+expconst)
        total += -((-m*val)//S)
        count += 1
    assert count == 57090
    print("Exponential sum in millionths at most", -((-total*10**6)//S))
    return total


if __name__ == "__main__":
    # Twice the radial and linear shifts, then the precisions in fiftieths.
    A0 = [
        1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        -14, 1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        -17, 1, 1, 0, 0, -3, -1, -1, 0, 0, 0, 0, 0, -1, -1, -1,
        -20, -2, -1, -1, -1, 0, 2, 2, 2, 2, 1, 1, 0, -1, -1, -2,
        -55, -4, -5, -4, -4, -3, -2, -2, 0, 1, 2, 3, 3, 3, 2, -1,
        -6, -2, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, -1, -1, -2, -8,
        1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    ]
    F0 = [
        1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
        -6, -16, -10, -4, 2, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7,
        -3, -17, -14, -9, 3, 11, 6, 5, 3, 2, 1, 0, -1, -3, -4, -6,
        -22, -28, -21, -17, -15, -8, 1, 7, 13, 18, 22, 26, 30, 34, 37, 40,
        -5, -48, -44, -41, -38, -36, -33, -30, -27, -24, -20, -15, -9, -2, 7, 18,
        24, 18, 15, 14, 14, 13, 13, 13, 13, 13, 12, 12, 12, 11, 9, 0,
        -5, -3, -2, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    ]
    V = [
        50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50,
        53, 55, 55, 54, 53, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50,
        54, 55, 55, 55, 56, 52, 53, 53, 53, 53, 54, 54, 54, 55, 56, 56,
        57, 56, 55, 54, 54, 56, 57, 57, 57, 57, 57, 57, 57, 57, 56, 55,
        57, 57, 58, 58, 58, 59, 59, 59, 59, 58, 58, 58, 57, 57, 58, 57,
        52, 52, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 52,
        51, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50,
    ]
    a, f = ([v*DEN//2 for v in profile] for profile in (A0, F0))
    assert exact(a, f, [F(v, 50) for v in V], 36, BETA, C) < S
    assert F("6.624")+C/79**2 < F("7.6")*F(".872")
