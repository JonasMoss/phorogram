"""First estimate of section 4 of square.md, for poles f = c |x - x0|^(-beta) on [0,1].

Prints n^(2/3) times the squared error of the thresholded lines q_K for several K,
and of the one chosen by the second half of the sample. (The clipping at m^(1/3)
is left out.)
With the argument "ideal" it prints, without random numbers, the error of the rule that
knows which steps of f pass the threshold: noise of the steps kept plus bias of the others.
Coefficients: two halves of an interval, two orthonormal line functions on each.
"""
import sys

import numpy as np

GX, GW = np.polynomial.legendre.leggauss(16)


class Pole:
    def __init__(self, beta, x0):
        self.b, self.x0 = beta, x0
        self.a = 1 - beta
        self.c = self.a / (x0**self.a + (1 - x0)**self.a)
        q = 1 - 2 * beta
        self.sq = self.c**2 * (x0**q + (1 - x0)**q) / q      # integral of f^2

    def sample(self, n, rng):
        left = rng.random(n) < self.c * self.x0**self.a / self.a
        r = rng.random(n)**(1 / self.a)
        return np.where(left, self.x0 * (1 - r), self.x0 + (1 - self.x0) * r)

    def coef(self, lo, w):
        """<f, e0>, <f, e1> for the orthonormal lines on [lo, lo+w]."""
        mid = lo + w / 2 - self.x0
        far = np.abs(mid) > 1.5 * w
        t = mid[:, None] + w / 2 * GX
        f = self.c * np.abs(np.where(far[:, None], t, 1.0))**-self.b
        m0 = w / 2 * (f @ GW)
        m1 = w / 2 * (f @ (GW * GX)) * w / 2
        A, B = mid - w / 2, mid + w / 2
        F0 = lambda t: np.sign(t) * np.abs(t)**self.a / self.a
        F1 = lambda t: np.abs(t)**(self.a + 1) / (self.a + 1)
        c0 = self.c * (F0(B) - F0(A))
        c1 = self.c * (F1(B) - F1(A)) - mid * c0
        m0, m1 = np.where(far, m0, c0), np.where(far, m1, c1)
        return np.stack([m0 / w**.5, 12**.5 * m1 / w**1.5])


def emp(x, j, cells):
    """Empirical coefficients of the sorted sample x on the given cells of level j."""
    w = 2.0**-j
    k = np.minimum((x / w).astype(np.int64), 2**j - 1)
    pos = np.minimum(np.searchsorted(cells, k), len(cells) - 1)
    ok = cells[pos] == k
    pos, d = pos[ok], x[ok] - (k[ok] + .5) * w
    n0 = np.bincount(pos, minlength=len(cells)).astype(float)
    n1 = np.bincount(pos, d, minlength=len(cells))
    return n0, np.stack([n0 / w**.5, 12**.5 * n1 / w**1.5]) / len(x)


def detail(par, left, right):
    """Squared norms and inner products use: lines on the halves minus line on the whole."""
    # parent line expressed on the halves
    s = 2**-.5
    pl = np.stack([s * par[0] - s * 3**.5 / 2 * par[1], s * par[1] / 2])
    pr = np.stack([s * par[0] + s * 3**.5 / 2 * par[1], s * par[1] / 2])
    return np.concatenate([left - pl, right - pr])


def run(f, n, Ks, rng, depth=38):
    m = n // 2
    A, B = np.sort(f.sample(m, rng)), np.sort(f.sample(m, rng))
    err, crit = [], []
    for K in Ks:
        j = max(0, int(np.floor(np.log2(m**(1 / 3) / K))))
        cells = np.arange(2**j)
        cf = f.coef(cells * 2.0**-j, 2.0**-j)
        ca, cb = emp(A, j, cells)[1], emp(B, j, cells)[1]
        e = ((ca - cf)**2).sum() + f.sq - (cf**2).sum()
        q = (ca**2).sum() - 2 * (ca * cb).sum()
        while j < depth:
            w = 2.0**-j
            k = np.minimum((A / w).astype(np.int64), 2**j - 1)
            cells, cnt = np.unique(k, return_counts=True)
            cells, cnt = cells[cnt > 1], cnt[cnt > 1]
            if len(cells) == 0:
                break
            g = []
            ch = np.stack([2 * cells, 2 * cells + 1]).T.ravel()
            for src in (A, B, None):
                if src is None:
                    p, h = f.coef(cells * w, w), f.coef(ch * w / 2, w / 2)
                else:
                    p, h = emp(src, j, cells)[1], emp(src, j + 1, ch)[1]
                g.append(detail(p, h[:, ::2], h[:, 1::2]))
            a, b, t = g
            u = cnt / (m**(4 / 3) * w * w)
            keep = (a**2).sum(0) >= K * (1 + np.log1p(u)) * cnt / (m * m * w)
            e += (((a - t)**2).sum(0) - (t**2).sum(0))[keep].sum()
            q += ((a**2).sum(0) - 2 * (a * b).sum(0))[keep].sum()
            j += 1
        err.append(e)
        crit.append(q)
    return np.array(err + [err[int(np.argmin(crit))]]) * n**(2 / 3)


def ideal(beta, n, K):
    """Mean error of the rule with the true steps in the test, pole at 1/3.

    Cells are numbered from the cell of the pole, so that deep levels stay exact:
    the pole is at 1/3 (even level) or 2/3 (odd level) of its cell.
    """
    f = Pole(beta, 1 / 3)
    f.x0 = 0.0                                  # positions are relative to the pole
    m, q = n / 2, 1 - 2 * beta
    F = lambda t: np.sign(t) * np.abs(t)**q / q
    j = max(0, int(np.floor(np.log2(m**(1 / 3) / K))))
    s = np.arange(2**j) - 2**j // 3
    noise, bias = 2 * 2**j / m, 0.0             # mean of the two squared lines is about 2
    while len(s):
        w, a = 2.0**-j, (1 if j % 2 == 0 else 2)
        lo = (s - a / 3) * w
        ch = np.stack([2 * s, 2 * s + 1]).T.ravel() - (a == 2)
        p = f.coef(lo, w)
        h = f.coef((ch - (3 - a) / 3) * w / 2, w / 2)
        d = (detail(p, h[:, ::2], h[:, 1::2])**2).sum(0)
        cnt = m * p[0] * w**.5
        keep = d >= K * (1 + np.log1p(cnt / (m**(4 / 3) * w * w))) * cnt / (m * m * w)
        mid = lo + w / 2
        far = np.abs(mid) > 1.5 * w
        v = f.c * np.abs(np.where(far[:, None], mid[:, None] + w / 2 * GX, 1.0))**-beta
        line = p[0][:, None] / w**.5 + 12**.5 * p[1][:, None] / w**.5 * GX / 2
        e = np.where(far, w / 2 * ((v - line)**2 @ GW),
                     f.c**2 * (F(mid + w / 2) - F(mid - w / 2)) - (p**2).sum(0))
        bias += e[~keep].sum()
        noise += 2 * cnt[keep].sum() / (m * m * w)
        s = ch.reshape(-1, 2)[keep].ravel()
        j += 1
    return (noise + bias) * n**(2 / 3)


if __name__ == "__main__" and "ideal" in sys.argv:
    Ks = [2, 4, 8, 16, 32]
    for beta in (.1, .2):
        for e in (3, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20):
            r = [ideal(beta, 10.0**e, K) for K in Ks]
            print(beta, f"1e{e}", " ".join(f"{v:7.2f}" for v in r), f"  best {min(r):.2f}")
elif __name__ == "__main__":
    Ks = [2, 4, 8, 16, 32]
    rng = np.random.default_rng(1)
    print("beta  x0     n       " + "".join(f"K={K:<6d}" for K in Ks) + "chosen")
    for beta, x0 in [(0., 1 / 3), (.1, 1 / 3), (.2, 1 / 3)]:
        f = Pole(beta, x0)
        for n, reps in [(10**3, 200), (10**4, 100), (10**5, 30), (10**6, 8)]:
            r = np.mean([run(f, n, Ks, rng) for _ in range(reps)], 0)
            print(f"{beta:<5} {x0:<6.3f} 1e{round(np.log10(n))}   " + "".join(f"{v:<8.2f}" for v in r), flush=True)
