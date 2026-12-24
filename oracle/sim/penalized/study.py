"""Paired loss check. Benchmark knows f and can omit mandatory cuts."""
import numpy as np
from rank_one import design, solve


def oracle(count, B, mass, norm2):
    G = len(count)
    i, j = np.ogrid[:G+1, :G+1]
    p = np.r_[0, np.cumsum(count)]/sum(count)
    delta = p[j]-p[i]
    cost = np.where(j > i, G*delta*(delta-2*(mass[j]-mass[i]))/np.maximum(j-i, 1), np.inf)
    dp = cost[0]
    best = dp[-1]
    for _ in range(1, B):
        dp = np.min(dp[:, None]+cost, axis=0)
        best = min(dp[-1], best)
    return best+norm2


def experiment(rng, n, wave):
    if wave:
        x = rng.random(n)
        reject = rng.random(n)*1.8 > 1+.8*np.cos(4*np.pi*x)
        while reject.any():
            x[reject] = rng.random(sum(reject))
            reject[reject] = rng.random(sum(reject))*1.8 > 1+.8*np.cos(4*np.pi*x[reject])
        norm2 = 1.32
    else:
        x = np.sqrt(rng.random(n))
        norm2 = 4/3
    count, k, d, B, K = design(x, 1)
    G = len(count)
    t = np.arange(G+1)/G
    mass = t+.8*np.sin(4*np.pi*t)/(4*np.pi) if wave else t*t
    p = np.r_[0, np.cumsum(count)]/n
    row = [oracle(count, B, mass, norm2)]
    for c in (0, .1, 1):
        if d > B:
            b = 2**(min(B, K).bit_length()-1)
            idx = list(range(0, G+1, G//b))
        else:
            idx = list(solve(count, k, d, B, c*n**(-.75)).cuts)
        h = np.diff(p[idx])/np.diff(t[idx])
        loss = norm2 + h @ np.diff(p[idx]-2*mass[idx])
        assert row[0] <= loss+1e-12
        row.append(loss)
    return np.array(row)*n**(2/3), int(d > B), int(d == B)


if __name__ == '__main__':
    rng = np.random.default_rng(8123)
    print("density,n,oracle,residual,tv01,tv1,se_diff01,se_diff1,fallbacks,pins_equal_cap")
    for wave in (False, True):
        for n in (125, 1000, 4096, 32768):
            rows, fallback, saturated = zip(*(experiment(rng, n, wave) for _ in range(100)))
            data = np.array(rows)
            se = (data[:, 2:]-data[:, 1:2]).std(axis=0, ddof=1)/np.sqrt(len(data))
            print("wave" if wave else "rising", n,
                  *(f"{v:.5f}" for v in [*data.mean(axis=0), *se]), sum(fallback), sum(saturated), sep=",", flush=True)
