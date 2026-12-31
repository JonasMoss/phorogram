"""Integrate endpoint cells in integer score units. See knot-noise.md."""
from decimal import Decimal, Inexact, localcontext
from fractions import Fraction
from math import isqrt
from pathlib import Path
from random import Random
from runpy import run_path
from sys import argv

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

cells = run_path(str(Path(__file__).with_name("check-finite-scores.py")))
H, MASS, UNIT = (cells[key] for key in ("H", "MASS", "UNIT"))
GAPS = range(16, 33)


def masses(cdf):
    assert cdf[-1] == MASS
    return [y-x for x, y in zip([0]+cdf, cdf)]


def convolve(x, y):
    """Coefficients of X^15 Y. Pack nonnegative integers without carries."""
    size = 15*(len(x)-1)+len(y)
    width = 230
    total = sum(x)**15*sum(y)
    assert total < 10**width

    def polynomial(a):
        return Decimal("".join(str(v).zfill(width) for v in reversed(a)))

    with localcontext() as ctx:
        ctx.prec = ctx.Emax = width*size+1
        ctx.traps[Inexact] = True
        s = format(polynomial(x)**15*polynomial(y), "f").zfill(width*size)
    assert len(s) == width*size
    coeffs = [int(s[j:j+width]) for j in range(len(s)-width, -1, -width)]
    assert sum(coeffs) == total
    return coeffs


def distribution(g):
    """Return masses for L at successive multiples of 1/g starting at -90."""
    z, v = map(masses, cells["tables"](g))
    tick = UNIT//g
    x = [0]*(12*g+1)
    y = [0]*(8*g+1)
    mean = 0
    for a, za in enumerate(z):
        x[6*g+a] += za
        x[6*g-a] += za
        dz = a*tick//2
        for b, vb in enumerate(v):
            dv = b*tick//2
            r = 1+isqrt(dz*dz+dv*dv-1) if dz or dv else 0
            weight = za*vb
            mean += 2*r*weight
            for rise in (r-dz, r+dz):
                j, u = divmod(rise, tick)
                assert 0 <= j < 8*g
                y[j] += (tick-u)*weight
                y[j+1] += u*weight
    assert sum(x) == 2*MASS and sum(y) == 2*MASS**2*tick
    assert max(x)*g*5 <= sum(x)*2
    assert sum(i*a for i, a in enumerate(y)) == mean
    p = convolve(x, y)
    assert len(p) == 188*g+1
    assert sum((i-90*g)*a for i, a in enumerate(p)) == mean*sum(x)**15
    return p


class Endpoint:
    """Tail probabilities and first moments with one integer denominator."""
    def __init__(self, grid):
        self.tick = UNIT//grid
        self.left = -90*grid
        p = distribution(grid)
        self.mass = [0]*(len(p)+1)
        self.moment = [0]*(len(p)+1)
        for i in reversed(range(len(p))):
            self.mass[i] = self.mass[i+1]+p[i]
            self.moment[i] = self.moment[i+1]+(self.left+i)*self.tick*p[i]
        self.total = self.mass[0]

    def numerator(self, scores):
        """Integrate max_q(scores[q]+q*UNIT*L) with denominator self.total."""
        # Each pair is a slope and the first table index where it wins.
        hull = []
        for q in GAPS:
            while hull:
                u, start = hull[-1]
                j = -((scores[q]-scores[u])//((q-u)*self.tick))-self.left
                if j > start:
                    break
                hull.pop()
            hull.append((q, j if hull else 0))

        result = 0
        end = len(self.mass)-1
        for q, j in reversed(hull):
            if j < end:
                result += scores[q]*(self.mass[j]-self.mass[end])
                result += q*(self.moment[j]-self.moment[end])
                end = j
        return result

    def mean(self, scores):
        return Fraction(self.numerator(scores), self.total)

    def both(self, scores):
        """The keys are the first and last gaps, in that order."""
        total = 0
        for i in range(len(self.mass)-1):
            w = self.mass[i]-self.mass[i+1]
            if w:
                x = (self.left+i)*self.tick
                row = {q: max(scores[q, r]+x*r for r in GAPS) for q in GAPS}
                total += w*self.numerator(row)
        return Fraction(total, self.total**2)


class Scores:
    """Integer scores for (T Z, T R) pairs, zeroing noise at specified ends."""
    def __init__(self, data, first=True, last=False):
        n = len(data)-1
        self.n = n
        values = [(0, 0) if (first and i < 16) or (last and i > n-16) else pair
                  for i, pair in enumerate(data)]
        self.edges = [{} for _ in values]
        costs = dict(zip(GAPS, cells["cubic_costs"]()))
        for i, (z, r) in enumerate(values):
            assert (z | r) & 1 == 0
            s = m = 0
            for j in range(i+1, min(i+33, n+1)):
                p = j-i
                f, a = values[j]
                if p >= 16:
                    self.edges[i][j] = p*((r+z+a-f)//2+s)-2*m-costs[p]
                s += f
                m += p*f

    def advance(self, i):
        best = {i: 0}
        for j in range(i, self.n+1):
            if j in best:
                for t, x in self.edges[j].items():
                    v = best[j]+x
                    if t not in best or v > best[t]:
                        best[t] = v
        return best

    def strip(self, k, ends):
        """Upper terminal comparison with the first sixteen cells omitted."""
        assert k >= 64 and ends and min(ends) >= k+16
        base = self.advance(k)
        out = {}
        for q in GAPS:
            best = self.advance(q)
            out[q] = self.edges[0][q]+max(best[j]-base[j] for j in ends)
        return out

    def paired(self):
        """Intercepts for an ordinary finite mean, using both omitted ends."""
        assert self.n >= 80
        out = {}
        for q in GAPS:
            best = self.advance(q)
            for r in GAPS:
                j = self.n-r
                out[q, r] = self.edges[0][q]+best[j]+self.edges[j][self.n]
        return out


def check_paths(grid, rng):
    # Restore the original endpoint data and compare with a full recursion.
    tick = UNIT//grid
    for n in (80, 111, 880, 944):
        data = []
        for _ in range(n+1):
            z = rng.randint(-6*grid, 6*grid)*tick
            v = rng.randint(0, 6*grid)*tick
            d = z*z+v*v
            data.append((z, 2*(isqrt((d-1)//4)+1) if d else 0))
        full = Scores(data, first=False)
        raw = full.advance(0)
        x = (data[0][1]+data[0][0])//2+sum(z for z, _ in data[1:16])
        y = (data[n][1]-data[n][0])//2-sum(z for z, _ in data[n-15:n])
        u = -2*sum(i*data[i][0] for i in range(1, 16))
        v = 2*sum(i*data[n-i][0] for i in range(1, 16))
        mat = Scores(data, last=True).paired()
        assert raw[n] == u+v+max(a+q*x+r*y for (q, r), a in mat.items())
        for k in (64, 512):
            if n >= k+16:
                ends = range(max(n-31, k+16), n+1)
                row = Scores(data).strip(k, ends)
                base = full.advance(k)
                assert max(raw[j]-base[j] for j in ends) == u+max(row[q]+q*x for q in GAPS)


def check(grid):
    t = Endpoint(grid)
    assert t.total == (2*MASS)**15*2*MASS**2*t.tick
    rng = Random(7118)
    check_paths(grid, rng)
    rows = [{q: c*q for q in GAPS} for c in (0, UNIT, -UNIT, 128*UNIT, -128*UNIT)]
    rows.extend({q: rng.randrange(-300*UNIT, 300*UNIT) for q in GAPS} for _ in range(5))
    for a in rows:
        direct = sum((w-v)*max(a[q]+q*i*t.tick for q in GAPS)
                     for i, (w, v) in enumerate(zip(t.mass, t.mass[1:]), t.left))
        assert direct == t.numerator(a)
    # A separable array and an arbitrary nonsymmetric one.
    a, b = rows[-2:]
    assert t.both({(q, r): a[q]+b[r] for q in GAPS for r in GAPS}) == t.mean(a)+t.mean(b)
    mat = {(q, r): rng.randrange(-100*UNIT, 100*UNIT) for q in GAPS for r in GAPS}
    assert t.both(mat) == t.both({(q, r): mat[r, q] for q, r in mat})
    print("Endpoint envelopes passed", grid, len(t.mass)-1, t.total.bit_length(), flush=True)


if __name__ == "__main__":
    assert argv[1:] in ([], ["--quick"])
    for grid in ((16,) if argv[1:] else (16, 128, 512)):
        check(grid)
