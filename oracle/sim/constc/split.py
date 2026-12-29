"""Interval certificate for brownian-constant.md section 3d. Requires python-flint."""

from functools import lru_cache
from flint import arb, ctx
from bound import CUBIC, NOISE, SAVING, SCALE
from excursion import moment_bounds

ctx.prec = 100
pi, one = arb.pi(), arb(1)
zero = arb(0)
r3 = arb(3).sqrt()
m = 80
half = [arb(j * j) / (2 * m * m) for j in range(m + 1)]
mesh = half + [1 - s for s in reversed(half[:-1])]


class Cell:
    """c + a*r + b*s, where r and s range independently over [-1,1]."""

    __slots__ = ("c", "a", "b")

    def __init__(self, c, a=zero, b=zero):
        self.c, self.a, self.b = c, a, b

    def __add__(x, y):
        if isinstance(y, Cell):
            return Cell(x.c + y.c, x.a + y.a, x.b + y.b)
        return Cell(x.c + y, x.a, x.b)

    __radd__ = __add__

    def __neg__(x):
        return Cell(-x.c, -x.a, -x.b)

    def __sub__(x, y):
        return x + (-y)

    def __rsub__(x, y):
        return -x + y

    def span(x):
        return arb(0, x.a.abs_upper() + x.b.abs_upper())

    def __mul__(x, y):
        # Split the product of the displacements equally between factors.
        if isinstance(y, Cell):
            u = x.c + x.span() / 2
            v = y.c + y.span() / 2
            return Cell(x.c * y.c, u * y.a + v * x.a, u * y.b + v * x.b)
        return Cell(x.c * y, x.a * y, x.b * y)

    __rmul__ = __mul__

    def __truediv__(x, y):
        return Cell(x.c / y, x.a / y, x.b / y)

    def sqrt(x):
        v = x.c.sqrt()
        den = v + (x.c + x.span()).sqrt()
        return Cell(v, x.a / den, x.b / den)

    def inv(x):
        den = -x.c * (x.c + x.span())
        return Cell(1 / x.c, x.a / den, x.b / den)

    def log(x):
        d = x.span().rad()
        a = ((x.c + d) / x.c).log() / d
        b = (x.c / (x.c - d)).log() / d
        f = a.union(b)
        return Cell(x.c.log(), x.a * f, x.b * f)

    def low(x):
        """Lower bound on the cell average."""
        return x.c - (x.a.rad() + x.b.rad()) / 2

    def sd(x):
        """Upper bound on the standard deviation on the cell."""
        a, b = x.a.mid(), x.b.mid()
        return ((a * a + b * b).sqrt() + x.a.rad() + x.b.rad()) / r3


def mesh_weights():
    for a, b in zip(mesh, mesh[1:]):
        yield [
            (
                (b ** (k + 1) - a ** (k + 1)) / (k + 1),
                (b ** (k + 2) - a ** (k + 2)) / (k + 2),
            )
            for k in range(7)
        ]


weights = list(mesh_weights())


@lru_cache(None)
def table(j):
    x = arb(j) / 80

    def mu(s):
        if j:
            var = (x * s).sinh() * (x * (1 - s)).sinh() / (x * (x.sinh()))
        else:
            var = s * (1 - s)
        return (8 * var / pi).sqrt()

    means = [zero] * 7
    for a, b, row in zip(mesh, mesh[1:], weights):
        ma, mb = mu(a), mu(b)
        for k, (w, v) in enumerate(row):
            low = (ma * (b * w - v) + mb * (v - a * w)) / (b - a)
            high = w * mu(v / w)
            means[k] += low.union(high)
    A, B, D, R = moment_bounds(x, mesh, True)
    log_norm = (x / x.sinh()).log() * 3 / 2 if j else zero
    trace = 3 * (x / x.tanh() - 1) / (2 * x * x) if j else one / 2
    return means, A, B, D, R, log_norm, trace, x * x


def shift(t, lo, L):
    """Bound integral of (2s/l) K_y ell on a leg, y=sqrt(2)t."""
    if t**3 > 60:
        return zero
    y = arb(2).sqrt() * t
    d = (y * L).sinh()
    total = zero
    for i in range(64):
        a = L * i / 64
        b = L * (i + 1) / 64
        p = (a * (1 - a)).min(b * (1 - b))
        force = (
            8
            - 48 * p
            - 8 * t * t * p * p
            - 2 * t**3 / 15
            - t**4 * p * (1 + p + 2 * p * p) / 15
        )
        if force < 0:
            continue
        s = (a + b) / 2
        total += force.max(zero) * (s / L - (y * s).sinh() / d)
    return total * L * L / (64 * lo * t * t)


def gain(t, u, p, t0, du, h):
    mean = second = extra = zero
    for l in [u, 1 - u]:
        lo, L = l.c - du, l.c + du
        q = arb(2).sqrt() * t0 * lo
        j = max(0, int(float(q) * 80))
        assert arb(j) / 80 <= q
        ms, _, _, _, R, *_ = table(j)
        M = l * l.sqrt() * ms[0].upper()
        second += l * l * l * R + 2 * M * mean
        mean += M
        extra += shift(t0, lo, L)
    t2 = t * t
    a = p * 8 + t2 * (2 * (1 + p + 2 * p * p) / 15 + extra)
    return [t2 * t * (h**3 - t * second), -2 * t2 * a * mean, -a * a]


def density(t, u, scale):
    """Coefficients of a lower bound for log density, omitting constant."""
    t2 = t * t
    t3 = t2 * t
    inv = (4 + t).inv()
    A = 16 * one / 105 + t2 * 8 / 315 + t3 / 2 * (4 * one / 225 + t * 131 / 51975)
    B = C = J = cross = zero
    for l in [u, 1 - u]:
        j = round(80 * scale * float(l.c))
        ms, aa, bb, dd, _, log_n, trace, x2 = table(j)
        # Moments of s^k on the unit leg under the harmonic tilt
        r = l * l.sqrt()
        m0 = ms[0]
        L = [one, l]
        for k in range(2, 7):
            L.append(L[-1] * l)

        def term(k, c):
            return L[k] * (ms[k].upper() if c > 0 else ms[k].lower()) * c

        H = 4 * (term(2, 1) + term(3, -2) + term(4, 1))
        U = -8 * m0.lower() + 48 * (term(1, 1) + term(2, -1))
        Z = term(1, 1) / 15 + term(4, -1) / 3 + term(5, 2) / 5 + term(6, -2) / 15
        B += r * (U + 2 * t2 * H + t3 * (2 * m0.upper() / 15 + t * Z))
        C += log_n + trace * (x2 / 2 - t2 * L[2])
        J += L[3] * (
            (4 + 2 * t * (1 - l)) * aa
            + (2 * t * l + t2 * l * (1 - l) / 2) * bb
            + t2 * L[2] * dd
        )
        leg = r * (2 + t * l / 2) * m0.upper()
        J += 2 * cross * leg
        cross = leg
    return [C - t3 * inv * J / 2, -B, -A]


def integrate(X, G, left, right):
    """Integrate a polynomial times a Gaussian over the chosen z range."""
    c, b, a = [q.low() for q in X]
    a, b = -a, -b
    assert a > 0
    P = [q.low() for q in G] + [zero, zero]
    # Covariance correction after taking an exponential tangent.
    for i, q in enumerate(X):
        for j, v in enumerate(G):
            P[i + j] -= q.sd() * v.sd()
    if P[0] < 0:
        return zero

    def cost(z):
        return sum(p * z**i for i, p in enumerate(P))

    # Any interval is allowed. Choose by bisection, then integrate exactly.
    if cost(left) < 0:
        return zero
    if cost(right) < 0:
        lo, hi = left, right
        for _ in range(10):
            mid = (lo + hi) / 2
            if cost(mid) > 0:
                lo = mid
            else:
                hi = mid
        right = lo
    r = a.sqrt()
    s = b / (2 * r)
    I = [
        pi.sqrt()
        / (2 * r)
        * (s * s + c).exp()
        * ((r * right + s).erf() - (r * left + s).erf())
    ]
    y = (c - left * (b + a * left)).exp()
    z = (c - right * (b + a * right)).exp()
    for k in range(4):
        I.append((y - z + k * I[k - 1] - b * I[k]) / (2 * a))
        y, z = y * left, z * right
    return sum(p * i for p, i in zip(P, I)).max(zero)


def certify(n, m, h, saving, ceiling, cubic=CUBIC, noise=NOISE):
    dt, du = arb(2) / n, one / (4 * m)
    bounds = [zero, one / 4, one / 2, one, 2 * one, 4 * one]
    total = zero
    # Omit the first strip on each axis. All savings are nonnegative.
    for i in range(1, n):
        t = Cell((2 * i + 1) * dt, dt)
        t0 = t.c - dt
        for j in range(1, m):
            u = Cell((2 * j + 1) * du, zero, du)
            p = u * (1 - u)
            G = gain(t, u, p, t0, du, h)
            log = t + 3 * (p.log() - t.log()) / 2 - (1 + t / 4).log() / 2
            for left, right in zip(bounds, bounds[1:]):
                if sum(x.c * left**k for k, x in enumerate(G)) < 0:
                    break
                z = (left + right) / 2
                v = t.c
                # Any trial frequency gives a valid bound.
                scale = float((v * v * (2 + v * (80 + 9 * v) / 100) + 4 * z * v).sqrt())
                X = density(t, u, scale)
                X[0] += log
                total += integrate(X, G, left, right)
    save = total * 8 * dt * du / (h * pi * (2 * pi).sqrt())
    upper = arb(cubic) * h * h + arb(noise) / h - save
    assert save > arb(saving)
    assert upper < arb(ceiling)
    print(n, m, "h", h, "savings", save.lower(), "upper", upper.upper())
    return saving


def certify_splits(cubic=CUBIC, noise=NOISE):
    certify(192, 96, arb(3)/2, "0.0374928", "0.24879", cubic, noise)
    h = arb(SCALE.numerator)/SCALE.denominator
    return certify(192, 96, h, SAVING, "0.249767", cubic, noise)


if __name__ == "__main__":
    certify_splits()
