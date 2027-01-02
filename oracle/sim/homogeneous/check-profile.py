"""Primal and dual bounds for the relaxed LP in fractional-gap.md.

The LP is a relaxation of an upper certificate. Its lower bound limits
the certificate, with no assertion about the sign of the risk gap.
"""
from collections import defaultdict
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run the certificate with Python assertions enabled.")


def atan(inv, n):
    return sum(Q((-1)**j, (2*j+1)*inv**(2*j+1)) for j in range(n))


# Machin's identity, consecutive alternating sums.
pi_lo = 16*atan(5, 12) - 4*atan(239, 5)
pi_hi = 16*atan(5, 13) - 4*atan(239, 4)
delta = Q("1.9")
t = Q("2.618969262897")
mu = Q(".282094791773")
eps = Q(1, 10**12)
assert t*t < delta**3 < (t+eps)**2
assert 4*pi_hi*mu**2 < 1 < 4*pi_lo*(mu+eps)**2
assert Q("1.329")**2 < Q(".965")**2*delta

# Uniform barrier for all profile banks including barycentric coupling.
for H, J, m, target in [(8, 1, 14, "1.48"), (64, 3, 105, "1.30")]:
    length = Q(m, H)
    # Collect the two terms proportional to 1/sqrt(2*pi*H).
    factor = 4 + Q(4*m, 3)*(Q((m-1)**2, J*m*m) - Q(J, m*m))
    assert factor > 0 and 1 <= length <= 4
    assert factor**2 > 2*pi_hi*H*(Q(target)+(t+eps)*length**2/6)**2
    print("Phase bound at h=1/%d with J=%d exceeds %s" % (H, J, target))

# Vertices are (label, edge length in cells, phase). Phase zero records
# the previous length. Each mark (scenario, m, r, n) describes an arc.
# Scenario 4*k+b gives the terminal profile k and angular bin b.
def arcs():
    for s in range(8):
        k, b = divmod(s, 4)
        w = Q(2*b-3, 2)  # E[Z | b]/mu
        for m in range(8, 33):
            for r in range(m):
                for n in ([m] if r else range(8, 33)):
                    i = (b//2, m, r)
                    j = (k, n, (r+1) % n)
                    z = Q(n-2*r-1, 8)
                    d = Q(m+n, 8) if not r else 0
                    a = z*w + d*(1-w/2)
                    c = Q(n**3, 6*8**3) if not r else 0
                    base = a*mu - c*t
                    lo = base + (min(a, 0)-c)*eps
                    hi = base + max(a, 0)*eps
                    yield (s, m, r, n), (i, j, lo, hi)


graph = dict(arcs())
assert len(graph) == 8800
# Dual circulation in units of 1/128. Each tuple gives the old length,
# phase, new length and weight. Unlisted arcs have weight zero.
dual = [
    [(11,8,11,8), (11,9,11,8)],
    [(8,5,8,5), (8,6,8,5), (11,6,11,1), (11,7,11,5)],
    [(8,4,8,5), (11,5,11,4), (11,6,11,4), (11,7,11,3)],
    [(8,1,8,2), (8,2,8,3), (11,2,11,3), (11,3,11,5), (11,4,11,3)],
    [(8,7,8,5), (11,6,11,3), (11,10,11,8)],
    [(8,2,8,2), (8,3,8,3), (11,3,11,3), (11,4,11,5), (11,5,11,3)],
    [(11,0,8,5), (8,3,8,2), (8,0,11,5), (11,0,11,3), (11,5,11,1)],
    [(8,1,8,3), (11,1,11,8), (11,2,11,5)],
]
balance = defaultdict(int)
lower = Q(0)
assert len(dual) == 8
for s, row in enumerate(dual):
    assert sum(w for *_, w in row) == 16
    for m, r, n, w in row:
        assert w > 0
        i, j, lo, _ = graph[s,m,r,n]
        balance[i] += w
        balance[j] -= w
        lower += w*lo/16  # divide by 128 and by h=1/8
assert not any(balance.values())

# Primal scenario charges. Supply potentials by the longest path in the
# graph with these charges subtracted. Check every inequality explicitly.
charges = [Q(v+5, 10**10) for v in
           (3283106214, 1437860408, 1018638988, 1018638988,
            1151844849, 799226359, 732623429, 2495715877)]
upper = sum(charges)
net = [(i, j, hi-charges[s]) for (s, *_), (i, j, _, hi) in graph.items()]
a = {i: Q(0) for i, _, _ in net}
assert len(a) == 1000
for _ in range(len(a)):
    changed = False
    for i, j, value in net:
        candidate = value + a[j]
        if candidate > a[i]:
            a[i] = candidate
            changed = True
    if not changed:
        break
assert all(a[i] >= value + a[j] for i, j, value in net)
assert Q("1.19376550") < lower <= upper < Q("1.19376552")
print("Relaxed two-profile LP lies in (1.19376550, 1.19376552)")

# Two arbitrary labels. For x in standard units, integrate the Taylor
# lower polynomial against y^power on [0,x], or just evaluate it.
def gaussian(x, power=None):
    term = Q(1)
    total = Q(0)
    for j in range(40):
        total += term if power is None else term*x**(1+power)/(2*j+1+power)
        term *= -x*x/(2*(j+1))
    return total


c = Q(".3989422804")
assert 2*pi_hi*c**2 < 1
chi = [0, 153818, 184519, 202691, 215445, 225191, 233034, 239571]
normal = [[], [], [0], [43073], [67449, 0], [84163, 25335],
          [96743, 43073, 0], [106758, 56595, 18002]]
assert len(chi) == len(normal) == 8
for n, point in enumerate(chi, 1):
    x = Q(point, 10**5)
    assert 2*c*gaussian(x, 2) >= 1-Q(1, n)
    e = mu*(x*x+2)*gaussian(x)
    gain = n*e
    if n > 1:
        gain += Q(n, 24)*(2*mu-e)*(n-1-Q(1, n-1))
    k = 8-n
    assert len(normal[k]) == k//2
    for i, quantile in enumerate(normal[k], 1):
        z = Q(quantile, 10**5)
        assert c*gaussian(z, 0) >= Q(1, 2)-Q(i, k)
        gain += Q(k, 8)*mu*gaussian(z)*(1 if 2*i == k else 2)
    assert gain - (t+eps)/6 > Q(".9654")
print("All two-profile certificates at h=1/8 exceed 0.9654")

# Several labels. In standard units the radial quantiles are shared
# across meshes, so check each one once.
def radius(n):
    if n == 1:
        return Q(0)
    lo, hi = 0, 400000
    while hi-lo > 1:
        mid = (lo+hi)//2
        if 2*c*gaussian(Q(mid, 100000), 2) >= 1-Q(1, n):
            hi = mid
        else:
            lo = mid
    x = Q(hi, 100000)
    assert 2*c*gaussian(x, 2) >= 1-Q(1, n)
    return x


quantiles = [radius(n) for n in range(1, 82)]
for H, J, m, target in [(16, 2, 20, "1.18"), (32, 3, 39, "1.01"), (64, 4, 81, ".99")]:
    assert 1 <= Q(m,H) <= 4 and m <= len(quantiles)
    for n, x in enumerate(quantiles[:m], 1):
        # Total expected reward in units of sqrt(2*h/pi) before bias.
        e = (x*x+2)*gaussian(x)
        f = n*e
        if n > 1:
            f += Q(n, 3*m)*(2-e)*(n-1-Q(1, n-1))
        f += Q(2, 3*m)*(Q((m-n)**2, J-1)-(J-1))
        assert f > 0
        assert 2*f*f > pi_hi*H*(Q(target)+(t+eps)*Q(m,H)**2/6)**2
    print("All %d-profile certificates at h=1/%d and K=4 exceed %s" % (J, H, target))
