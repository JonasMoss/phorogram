"""Numerical checks for oracle/notes/halving-rate.md.

Run python check.py (numpy and scipy, about a minute). One node of the dyadic tree
has loss f Z^2 if it is cut and f u if not, u = f'^2 h^3 / (16 f), h its scaled length.
"""
import itertools
import numpy as np
from scipy.optimize import brentq

LOG8 = np.log(8)
z = np.linspace(0, 14, 4001)
wz = np.exp(-z * z / 2)
wz[0] /= 2
wz /= wz.sum()
Y = z * z


def window(t):
    """Values of u where the choice at a node is not settled in advance."""
    return np.log1p(2 * t) / (2 * t), (-np.log1p(-2 * t) / (2 * t) if t < 0.5 else np.inf)


def node(u, t):
    """Best trade-off at multiplier t: loss, information (f = 1)."""
    lo, hi = window(t)
    if u <= lo:
        return u, 0.0
    if u >= hi:
        return 1.0, 0.0
    a = -t * (Y - u)
    m = np.maximum(a, 0)
    e, e0 = np.exp(a - m), np.exp(-m)

    def den(y):
        return np.exp(-np.logaddexp(0, y)) * e0 + np.exp(-np.logaddexp(0, -y)) * e

    def slope(y):
        return (wz * (e - e0) / den(y)).sum()

    if slope(40) > 0:  # cut with probability above 1 - exp(-40)
        return 1.0, 0.0
    if slope(-40) < 0:
        return u, 0.0
    y = brentq(slope, -40, 40, xtol=1e-13)
    d = den(y)
    p = np.exp(-np.logaddexp(0, -y)) * e / d
    r = np.exp(-np.logaddexp(0, y)) * e0 / d
    kl = p * (a - m) - r * m - np.log(d)
    return (wz * (p * Y + r * u)).sum(), (wz * kl).sum()


def averaged(t, n=120):
    """Gain over the blind choice and rate, f = |f'| = 1, averaged over log n."""
    lo, hi = window(t)
    a, b = np.log(lo), np.log(min(hi, 60))
    gain = rate = 0.0
    for l, r in ((a, 0.0), (0.0, b)):
        s, ws = np.polynomial.legendre.leggauss(n)
        for x, w in zip((l + r) / 2 + (r - l) / 2 * s, ws * (r - l) / 2):
            u = np.exp(x)
            h = (16 * u) ** (1 / 3)
            d, i = node(u, t)
            gain += w * (min(1, u) - d) / h / LOG8
            rate += w * i / h / LOG8
    return gain, rate


def blind_average():
    s = np.linspace(0, 1, 4001)[:-1]
    w = np.array([2.0 ** (s + k) for k in range(-3, 6)])
    return (w * w / 12 + 1 / w).min(0).mean()


def trees(depth):
    """All trees as tuples of cut nodes, nodes numbered 1, 2-3, 4-7, ..."""
    def rec(v, d):
        if d == 0:
            return [()]
        return [()] + [(v,) + a + b for a, b in
                       itertools.product(rec(2 * v, d - 1), rec(2 * v + 1, d - 1))]
    return rec(1, depth)


def blahut(u, t, iters=3000):
    """min over laws q on the five trees of depth <= 2 of -log E sum q exp(-t loss) / t,
    children with parameter u, root with 8u. No independence between nodes is assumed."""
    x, w = np.polynomial.hermite_e.hermegauss(40)
    w = w / w.sum()
    A = np.array(np.meshgrid(x, x, x, indexing="ij")).reshape(3, -1) ** 2
    W = np.einsum("i,j,k->ijk", w, w, w).ravel()
    U = [8 * u, u, u]
    E = np.array([np.exp(-t * sum(A[i] if i + 1 in T else 0 * A[i] + U[i] for i in range(3)))
                  for T in trees(2)])
    q = np.ones(len(E)) / len(E)
    for _ in range(iters):
        q = q * (E @ (W / (q @ E)))
    return -(W * np.log(q @ E)).sum() / t


def product(u, t):
    v = 0.0
    for uu, k in ((8 * u, 1), (u, 2)):
        d, i = node(uu, t)
        v += k * (d + i / t)
    return v


def linear(phase, t):
    """f = 1/2 + x, nodes of scaled length 2^(phase + k): gain and rate."""
    gain = rate = 0.0
    s, ws = np.polynomial.legendre.leggauss(40)
    F = np.linspace(0.5, 1.5, 2001)
    for k in range(-3, 6):
        h = 2.0 ** (phase + k)
        U = h**3 / (16 * F)
        on = [f for f, u in zip(F, U) if window(t * f)[0] < u < window(t * f)[1]]
        if not on:
            continue
        g = lambda f, j: h**3 / (16 * f) - window(t * f)[j]
        a, b = max(0.5, on[0] - 5e-4), min(1.5, on[-1] + 5e-4)
        if g(a, 1) > 0 > g(on[0], 1):
            a = brentq(g, a, on[0], args=(1,))
        if g(b, 0) < 0 < g(on[-1], 0):
            b = brentq(g, on[-1], b, args=(0,))
        cuts = [a] + [c for c in [h**3 / 16] if a < c < b] + [b]
        for l, r in zip(cuts, cuts[1:]):
            for f, w in zip((l + r) / 2 + (r - l) / 2 * s, ws * (r - l) / 2):
                u = h**3 / (16 * f)
                d, i = node(u, t * f)
                gain += w * f * (min(1, u) - d) / h
                rate += w * i / h
    return gain, rate


def linear_blind(phase):
    f = np.linspace(0.5, 1.5, 2001)
    f = (f[1:] + f[:-1]) / 2
    h = 2.0 ** (phase + np.arange(-3, 6))[:, None]
    return (h * h / 12 + f / h).min(0).mean()


def pruned(paths=6000, phases=8, seed=1):
    """Risk of the tree oracle in the model, and an upper bound on its rate:
    each decision coded with the frequency at its level, given that it is reached."""
    rng = np.random.default_rng(seed)
    risk, rate = [], []
    for j in range(phases):
        h0, L = 2.0 ** (4 + (j + 0.5) / phases), 9
        G, cut = np.zeros((paths, 2**L)), []
        for l in range(L - 1, -1, -1):
            h = h0 / 2**l
            G = h**3 / 16 - rng.standard_normal((paths, 2**l)) ** 2 + G[:, ::2] + G[:, 1::2]
            cut.append(G > 0)
            G = np.maximum(G, 0)
        risk.append((h0**3 / 12 + 1 - G.mean()) / h0)
        reached, r = np.ones((paths, 1), bool), 0.0
        for c in cut[::-1]:
            p = c[reached].mean() if reached.any() else 0.0
            if 0 < p < 1:
                r += reached.sum(1).mean() * -(p * np.log(p) + (1 - p) * np.log1p(-p))
            reached = np.repeat(reached & c, 2, axis=1)
        rate.append(r / h0)
    return np.mean(risk), np.mean(rate)


if __name__ == "__main__":
    D0 = blind_average()
    C = 3 * 2 ** (-2 / 3) * (1 / (18 * np.log(2) * 16 ** (1 / 3))) ** (1 / 3)
    print(f"1. Phase average, f=|f'|=1. Blind risk {D0:.4f}, constant {C:.4f}")
    print("  theta      rate      gain  gain/(C r^(2/3))   risk")
    for t in (0.01, 0.03, 0.1, 0.2, 0.3, 0.4, 0.49, 0.7, 1, 2, 5, 20, 100, 1000):
        g, r = averaged(t)
        print(f"{t:7} {r:9.3g} {g:9.3g} {g / C / r ** (2 / 3):10.4f}      {D0 - g:.4f}"
              + ("" if t < 0.498 else "   lower bound for trees"))
    print(f"  limit of the last column: {D0 * (wz * z ** (4 / 3)).sum():.4f}")
    print("2. Blahut-Arimoto over the five trees of depth 2, minus the product formula")
    for t, u in ((0.1, 1.0), (0.3, 0.9), (0.3, 1.2), (0.45, 1.0), (0.45, 1.5), (2, 0.6)):
        print(f"  theta {t} u {u}: {blahut(u, t):.6f} {blahut(u, t) - product(u, t):.1e}")
    print("3. f = 1/2 + x")
    ph = np.linspace(0, 1, 401)
    b = np.array([linear_blind(p) for p in ph])
    worst = ph[b.argmax()]
    print(f"  blind risk {b.min():.4f} to {b.max():.4f}, largest at phase {worst:.3f},"
          f" ties for phases 0 to {np.log2(24) / 3:.3f} mod 1")
    for p in (worst, 0.25, 0.8):
        h = 2.0 ** (p + 1)
        f = h**3 / 16
        tie = f <= 1.5
        c = 3 * 2 ** (-2 / 3) * (f**4 / (6 * h)) ** (1 / 3)
        for t in (0.02, 0.05, 0.1, 0.2, 0.3):
            g, r = linear(p, t)
            s = "no gain" if r == 0 else (f"r {r:.3g} gain {g:.3g} " +
                (f"ratio to C r^(2/3) {g / c / r ** (2 / 3):.4f}" if tie else f"gain/r {g / r:.3f}"))
            print(f"  phase {p:.3f} theta {t}: {s}")
    print("4. The pruned halving oracle: risk, upper bound on its rate")
    print("  %.4f  %.3f" % pruned())
    t = brentq(lambda t: D0 - averaged(t, 60)[0] - 0.7217, 5, 100, xtol=1e-3)
    print(f"  the lower bound curve is at 0.7217 for rate {averaged(t)[1]:.3f}")
