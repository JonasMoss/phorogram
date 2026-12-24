"""Numerical checks for oracle/notes/small-rate.md in the model f = |f'| = 1.

Run python check.py (numpy only, under a minute). The model constants are
t0 = 6^(1/3), K = 3/(2 t0), and the claimed limit of gain/sqrt(rate) is
sqrt(4/(3 t0)) = 0.8566.
"""
import numpy as np

t0 = 6 ** (1 / 3)
K = 3 / (2 * t0)
LIMIT = np.sqrt(4 / (3 * t0))


def tilt(B, theta, p=8, paths=20000, seed=1):
    """Upper bound: phases j/p of a grid of width t0 on a block of B bins,
    chosen with weights exp(-theta * loss). Returns, per length, the rate, the
    gain over a uniformly drawn phase, and the mean extra cost of the end bins."""
    rng = np.random.default_rng(seed)
    h, gain, rate, done = t0 / p, [], [], 0
    while done < paths:
        R = max(1, min(paths - done, 4_000_000 // (B * p)))
        W = np.zeros((R, B * p + 1))
        W[:, 1:] = np.cumsum(rng.standard_normal((R, B * p)) * np.sqrt(h), 1)
        loss = np.empty((R, p))
        for j in range(p):
            k = np.unique(np.r_[0, np.arange(j, B * p + 1, p), B * p])
            s = np.diff(k) * h
            loss[:, j] = (s**3).sum() / 12 + (np.diff(W[:, k], axis=1) ** 2 / s).sum(1)
        a = -theta * (loss - loss.min(1, keepdims=True))
        q = np.exp(a)
        q /= q.sum(1, keepdims=True)
        gain.append(((1 / p - q) * loss).sum(1) / (B * t0))
        rate.append((q * np.log(np.maximum(q * p, 1e-300))).sum(1) / (B * t0))
        done += R
    g, r = np.concatenate(gain), np.concatenate(rate)
    d = np.arange(1, p) / p
    edge = (1 - t0**3 / 12 * (1 - d**3 - (1 - d) ** 3)).sum() / p / (B * t0)
    return r.mean(), g.mean(), g.std() / np.sqrt(len(g)), edge


def price(s, theta, blocks, per=12):
    """Lower bound: -(1/theta) log E exp(-theta(loss - g)) + E g per length, for
    a regular partition of width s, by a determinant on a mesh of t0/per."""
    m = int(blocks * per)
    h = t0 / per
    Q = np.zeros((m, m))
    w = int(round(s / h))
    for i in range(0, m, w):
        e = min(i + w, m)
        Q[i:e, i:e] = 1 / (e - i)
    A = np.array([np.r_[np.zeros(x), np.ones(per), np.zeros(m - per - x)]
                  for x in range(m - per + 1)])
    G = A.T @ A / per**2
    L = m * h
    logdet = np.linalg.slogdet(np.eye(m) + 2 * theta * (Q - G))[1]
    return (w * h) ** 2 / 12 + (logdet / (2 * theta) + np.trace(G)) / L


if __name__ == "__main__":
    p = 8
    print(f"K={K:.5f}  claimed limit gain/sqrt(rate)={LIMIT:.4f}, "
          f"with {p} phases {LIMIT*np.sqrt(1-1/p**2):.4f}")
    print("upper bound (tilted phases)")
    for B, th in ((64, .05), (256, .025), (1024, .0125), (4096, .005)):
        r, g, se, edge = tilt(B, th, p, paths=20000 if B < 1000 else 6000)
        q = np.sqrt(r)
        print(f"  B={B:5d} theta={th:.4f} rate={r:.3e} ratio before end bins="
              f"{g/q:.4f} (mcse {se/q:.4f}) net ratio={(g-edge)/q:.4f}")
    print(f"lower bound: (K - price)/theta at the worst width, limit {1/(3*t0):.4f}")
    for blocks in (40, 80, 160):
        for th in (.05, .01):
            v = {w: price(w * t0 / 12, th, blocks) for w in range(9, 17)}
            w = min(v, key=v.get)
            print(f"  length={blocks} t0 theta={th:.3f} worst width/t0={w/12:.3f} "
                  f"ratio={(K-v[w])/th:.4f}")
