"""The limit kappa(b) of (mean least loss) / M_n at a pole x^-b, 1/4 < b < 1/2.

M_n is the integral of min(f^2, n^(-2/3) (f|f'|)^(2/3)). In the limit the counts are a Poisson
process with intensity g(y) = (1-b) y^-b on (0,inf), and the loss is the integral of (H-g)^2.
"After": edges at both sides of each point and between points, on (0,T), plus C times the
integral of (g|g'|)^(2/3) beyond T. "Before": the best fixed edges on a fine mesh, with 0.8255.
"""
import numpy as np
from multiprocessing import Pool
C, C0 = 0.220, 0.75 ** (2 / 3)

def tail(b, T):
    return (b * (1 - b) ** 2) ** (2 / 3) * T ** (-(4 * b - 1) / 3) * 3 / (4 * b - 1)

def M(b):
    y = (b / (1 - b)) ** (1 / (1 - b))          # g^2 = |g'| here
    return (1 - b) ** 2 * y ** (1 - 2 * b) / (1 - 2 * b) + tail(b, y)

def path(pos, cost, G2):
    D = np.zeros(len(pos))
    for j in range(1, len(pos)):
        w = pos[j] - pos[:j]
        ok = w > 0
        D[j] = np.min(D[:j][ok] + cost(ok, j, w[ok])) if ok.any() else np.inf
    return D[-1] + G2

def after(a):
    b, N, seed = a
    rng = np.random.default_rng(seed)
    T = N ** (1 / (1 - b))
    x = np.sort(rng.random(rng.poisson(N))) ** (1 / (1 - b)) * T
    n = len(x)
    pos = np.concatenate([[0.], x, x, np.sqrt(x[1:] * x[:-1]), [T]])
    cnt = np.concatenate([[0], np.arange(n), np.arange(1, n + 1), np.arange(1, n), [n]])
    o = np.lexsort((cnt, pos)); pos, cnt = pos[o], cnt[o]
    F = pos ** (1 - b)
    def cost(ok, j, w):
        h = (cnt[j] - cnt[:j][ok]) / w
        return h * h * w - 2 * h * (F[j] - F[:j][ok])
    return path(pos, cost, (1 - b) ** 2 * T ** (1 - 2 * b) / (1 - 2 * b)) + C * tail(b, T)

def before(b, N=300, mesh=2500):
    T = N ** (1 / (1 - b))
    pos = np.concatenate([[0.], np.geomspace(1e-4, T, mesh)])
    F = pos ** (1 - b)
    def cost(ok, j, w):
        m = F[j] - F[:j][ok]
        return (m - m * m) / w
    return path(pos, cost, (1 - b) ** 2 * T ** (1 - 2 * b) / (1 - 2 * b)) + C0 * tail(b, T)

if __name__ == "__main__":
    with Pool(3) as p:
        for b in (0.3, 0.35, 0.4, 0.45, 0.48, 0.495):
            v = [np.array(p.map(after, [(b, N, 100 * N + s) for s in range(r)])) / M(b) for N, r in ((60, 600), (400, 60))]
            print(b, *("%.3f (%.3f)" % (x.mean(), x.std() / len(x) ** .5) for x in v),
                  "sd %.2f" % v[0].std(), "before %.3f" % (before(b) / M(b)), flush=True)
