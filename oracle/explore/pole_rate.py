"""Least loss of a histogram chosen after the data, for f = (1-b) x^-b on (0,1].

Prints the mean loss times the predicted rate: n^((1-2b)/(1-b)) for 1/4 < b < 1/2,
n^(2/3)/log n for b = 1/4, n^(2/3) below. Edges: both sides of each observation, and
points between them, so this is an upper bound that should be close. Dynamic program, O(n^2).
"""
import numpy as np
rng = np.random.default_rng(1)

def best(n, b):
    x = np.sort(rng.random(n)) ** (1 / (1 - b))
    mid = np.sqrt(x[1:] * x[:-1])
    pos = np.concatenate([[0.0], x, x, mid, [1.0]])
    cnt = np.concatenate([[0], np.arange(n), np.arange(1, n + 1), np.arange(1, n), [n]])
    o = np.lexsort((cnt, pos)); pos, cnt = pos[o], cnt[o]
    F = pos ** (1 - b)
    D = np.zeros(len(pos))
    for j in range(1, len(pos)):
        w = pos[j] - pos[:j]; ok = w > 0
        h = (cnt[j] - cnt[:j])[ok] / (n * w[ok])
        D[j] = np.min(D[:j][ok] + h * h * w[ok] - 2 * h * (F[j] - F[:j][ok])) if ok.any() else np.inf
    return D[-1] + (1 - b) ** 2 / (1 - 2 * b)

if __name__ == "__main__":
    for b in (0.1, 0.25, 0.35, 0.42):
        row = []
        for n, r in ((100, 200), (400, 100), (1600, 40), (6400, 10)):
            L = np.array([best(n, b) for _ in range(r)])
            s = n ** ((1 - 2 * b) / (1 - b)) if b > .25 else n ** (2 / 3) / (np.log(n) if b == .25 else 1)
            row.append("n=%d: %.3f (se %.3f, rel. sd %.2f; n^(2/3)L=%.2f)" % (n, s * L.mean(), s * L.std() / r ** .5, L.std() / L.mean(), n ** (2 / 3) * L.mean()))
        print(b, *row, sep="\n   ", flush=True)
