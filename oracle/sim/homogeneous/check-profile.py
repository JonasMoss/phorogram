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
