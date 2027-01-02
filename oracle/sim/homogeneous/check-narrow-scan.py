"""Rational certificate for the narrow-floor scan in homogeneous-gap.md §7."""
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run the certificate with Python assertions enabled.")

base = run_path(str(Path(__file__).with_name("check-bin-response.py")))
down, root, expneg = (base[key] for key in ["down", "root", "expneg"])
pi_lower, pi_upper = Q("3.14159"), Q("3.14160")


def mills(y, depth):
    """Convergent for x times the upper Mills ratio, y = x squared."""
    # For a continued fraction tail i/(x + ...), track the tail divided by x.
    u = 0
    for i in range(depth, 0, -1):
        u = i / (y * (1 + u))
    return 1 / (1 + u)


@lru_cache(None)
def single(z):
    return down(root(2/(pi_upper*z))*expneg(z/2, False)*mills(z, 5))


@lru_cache(None)
def pair(z, r):
    # Twice the joint positive-quadrant bound with signed correlation r.
    a = z/(1+r)
    return base["up"]((1+r)**2*expneg(a, True)*mills(2*a, 6)*mills(a*(1-r), 6)
                      / (pi_lower*z*root(1-r*r)))


def scan(k, b, m):
    n = b-k+1
    # n-j pairs at separation j. Group all disjoint pairs.
    assert b >= 2*k
    pairs = [(Q(k-j,k), n-j) for j in range(1, k)] + [(Q(0), (n-k)*(n-k+1)//2)]
    assert sum(num for _, num in pairs) == n*(n-1)//2
    ans = prob = Q(0)
    for i in range(48*16, 0, -1):
        z = Q(i, 16)
        joint = sum(num*(pair(z, r)+pair(z, -r)) for r, num in pairs)
        prob = max(prob, n*single(z) - joint)
        assert prob <= 1
        ans += (1-expneg(m*prob, True))/16
    return ans


# Top price, floor, scan length and block size in cells, block count,
# window length, upper stretch and upper score at the top price.
tests = [
    ("2.6", ".039", 3, 6, 18, "1.5", "1.245", ".943"),
    ("2.75", ".036", 3, 6, 21, "1.6", "1.253", ".884"),
    ("3", ".031", 4, 8, 25, "1.65", "1.265", ".788"),
    ("3.5", ".024", 4, 8, 34, "1.7", "1.288", ".600"),
    ("4", ".018", 4, 12, 31, "1.75", "1.308", ".418"),
    ("4.5", ".0139", 4, 12, 42, "1.8", "1.327", ".241"),
    ("5", ".0105", 4, 16, 43, "1.85", "1.344", ".069"),
    ("6", ".0061", 5, 20, 83, "2.05", None, None),
    ("7", ".0035", 5, 30, 100, "2.15", None, None),
    ("8", ".00209", 6, 48, 130, "2.2", None, None),
    ("8.35", ".00174", 6, 48, 167, "2.35", None, None),
]
for price, floor, k, b, m, width, stretch, cap in tests:
    d, p = Q(width), Q(price)
    assert Q(floor) <= d*k/(b*(m+1))
    # exp(-q) <= 1/m gives q >= log m.
    q = next(Q(i, 100) for i in range(1, 601) if m*expneg(Q(i, 100), True) <= 1)
    gap = (1-(2*q+2)/(m-1))*(1-Q(4,m+2))
    assert gap > 0
    h = scan(k, b, m)

    def score(lam):
        return (h+gap-2*lam)/d-d*d/8

    if stretch is not None:
        u, alpha = Q(stretch), Q(cap)
        assert u >= 1 and (Q(".83")+Q("1.329")*u-alpha)**3 < Q(9,16)*(2-2/u**3)*p**2
        assert score(0) > Q("2.159")
    else:
        assert p >= 5 and 2/d > Q(".352")
        assert score(5) > Q("2.159")-5*Q(".352")
        alpha = Q("1.824")-p*Q(".352")
    assert score(p) > alpha
    print("Scan: price, floor, squared increment and gap noise in millionths",
          price, floor, h*10**6//1, gap*10**6//1)
