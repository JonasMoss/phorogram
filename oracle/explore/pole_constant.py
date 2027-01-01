"""The limits kappa(b) of (mean least loss) / M_n at a pole x^-b, 1/4 < b < 1/2.

M_n is the integral of min(f^2, n^(-2/3) (f|f'|)^(2/3)). In the limit the counts are a Poisson
process with intensity g(y) = (1-b) |y|^-b, and the loss is the integral of (H-g)^2. Three places:
  end  the pole is at an end of [0,1], so the process lives on (0,inf);
  one  the pole is inside, and on its other side f is of smaller order: g = 0 for y < 0;
  two  the pole is inside, and f is alike on both sides.
"After": edges at both sides of each point and at MID places between points, in a window that holds
N points per side, plus C times the integral of (g|g'|)^(2/3) outside. This is printed for two N.
"Before": the best fixed edges on a fine mesh, with 0.8255 outside.
"""
import numpy as np
from multiprocessing import Pool
C, C0, MID = 0.220, 0.75 ** (2 / 3), 3

def tail(b, T):
    return (b * (1 - b) ** 2) ** (2 / 3) * T ** (-(4 * b - 1) / 3) * 3 / (4 * b - 1)

def M(b):
    y = (b / (1 - b)) ** (1 / (1 - b))          # g^2 = |g'| here
    return (1 - b) ** 2 * y ** (1 - 2 * b) / (1 - 2 * b) + tail(b, y)

def square(b, T):
    return (1 - b) ** 2 * T ** (1 - 2 * b) / (1 - 2 * b)

def path(pos, cost, one):
    """Least cost of a partition. With one, a first bin that reaches far to the left costs 0."""
    D = np.zeros(len(pos))
    for j in range(1, len(pos)):
        w = pos[j] - pos[:j]
        ok = w > 0
        D[j] = np.min(D[:j][ok] + cost(ok, j, w[ok])) if ok.any() else np.inf
        if one:
            D[j] = min(D[j], 0)
    return D[-1]

def mass(b, pos):
    return np.sign(pos) * np.abs(pos) ** (1 - b)

def after(a):
    b, N, seed, place = a
    rng = np.random.default_rng(seed)
    T = N ** (1 / (1 - b))
    sides = 2 if place == "two" else 1
    u = np.sort(rng.random(rng.poisson(sides * N)) * sides - (sides - 1))
    x = np.sign(u) * np.abs(u) ** (1 / (1 - b)) * T
    n, lo = len(x), -T if sides == 2 else 0.
    between = [u[:-1] + (u[1:] - u[:-1]) * k / (MID + 1) for k in range(1, MID + 1)]
    between = [np.sign(v) * np.abs(v) ** (1 / (1 - b)) * T for v in between]
    pos = np.concatenate([[lo], x, x, *between, [T]])
    cnt = np.concatenate([[0], np.arange(n), np.arange(1, n + 1), *[np.arange(1, n)] * MID, [n]])
    o = np.lexsort((cnt, pos)); pos, cnt = pos[o], cnt[o]
    F = mass(b, pos)
    def cost(ok, j, w):
        k = cnt[j] - cnt[:j][ok]
        return (k * k - 2 * k * (F[j] - F[:j][ok])) / w
    return (path(pos, cost, place == "one") / sides + square(b, T) + C * tail(b, T)) / M(b)

def before(b, place, N=300, mesh=2000):
    T = N ** (1 / (1 - b))
    pos = np.concatenate([[0.], np.geomspace(1e-4, T, mesh)])
    if place == "two":
        pos = np.concatenate([-pos[:0:-1], pos])
    F = mass(b, pos)
    def cost(ok, j, w):
        m = F[j] - F[:j][ok]
        return (m - m * m) / w
    sides = 2 if place == "two" else 1
    return (path(pos, cost, place == "one") / sides + square(b, T) + C0 * tail(b, T)) / M(b)

if __name__ == "__main__":
    with Pool(3) as p:
        for place in ("end", "one", "two"):
            for b in (0.3, 0.35, 0.4, 0.45, 0.48):
                v = [np.array(p.map(after, [(b, N, 10 ** 6 * N + s, place) for s in range(r)]))
                     for N, r in ((100, 1500), (400, 300))]
                print(place, b, *("%.3f (%.3f)" % (x.mean(), x.std() / len(x) ** .5) for x in v),
                      "sd %.2f" % v[0].std(), "before %.3f" % before(b, place), flush=True)
