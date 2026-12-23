"""Independent slow checks. Run python3 oracle/sim/linear_time/check.py."""
import numpy as np
from fit import _scatter, fit


def check_boundaries():
    for k in range(1, 13):
        m = 2**k
        g = m * (k+1)
        edges = np.arange(g+1) / g
        a = edges[1:-1]
        for x in [a, np.nextafter(a, 0.), np.nextafter(a, 1.)]:
            _, counts = _scatter(x, m, g)
            np.testing.assert_array_equal(counts, np.histogram(x, edges)[0])


def hats(j, x):
    return np.maximum(1 - np.abs(j*x[:, None] - np.arange(j+1)), 0.)


def direct_cv(x, j):
    # Dense solve and direct ordered pairs with the diagonal removed.
    diag = np.full(j+1, 4.)
    diag[[0, -1]] = 2.
    off = np.diag(np.ones(j), 1)
    gram = (np.diag(diag) + off + off.T) / (6*j)
    h = hats(j, x)
    coef = np.linalg.solve(gram, h.mean(axis=0))
    score = coef @ gram @ coef
    if len(x) > 1:
        pair = h @ np.linalg.solve(gram, h.T)
        np.fill_diagonal(pair, 0.)
        score -= 2 * pair.sum() / (len(x) * (len(x) - 1))
    return score, coef


def check(x):
    result = fit(x)
    scores, coefs = [], []
    j = 1
    while j**3 <= len(x):
        s, c = direct_cv(x, j)
        scores.append(s)
        coefs.append(c)
        j *= 2
    np.testing.assert_allclose(result.scores, scores, atol=2e-10, rtol=1e-11)
    assert scores[result.level] <= min(scores) + 2e-10
    j = 2**result.level
    coef = coefs[result.level]
    nodes = hats(j, np.linspace(0., 1., len(result.pilot_nodes))) @ coef
    np.testing.assert_allclose(result.pilot_nodes, nodes, atol=2e-11)
    mass = np.histogram(x, bins=result.edges)[0] / len(x)
    np.testing.assert_allclose(result.heights * np.diff(result.edges), mass, atol=2e-12)

    # Independent two-point Gaussian quadrature is exact for squared affines.
    g = result.grid_cells
    offsets = (1 + np.array([-1., 1.])/np.sqrt(3)) / 2
    t = ((np.arange(g)[:, None] + offsets) / g).ravel()
    q = (hats(j, t) @ coef).reshape(g, 2)
    edge = np.zeros((g+1, g+1))
    for a in range(g):
        for b in range(a+1, g+1):
            height = np.mean((a/g <= x) & (x < b/g)) * g / (b-a)
            edge[a, b] = np.sum((q[a:b]-height)**2) / (2*g)
    idx = np.rint(result.edges*g).astype(int)
    loss = edge[idx[:-1], idx[1:]].sum()
    np.testing.assert_allclose(result.loss, loss, atol=2e-11)
    if g > 12:
        return 0
    best = float("inf")
    for mask in range(1 << (g-1)):
        knots = [0] + [i for i in range(1, g) if mask & (1 << (i-1))] + [g]
        best = min(best, sum(edge[a, b] for a, b in zip(knots, knots[1:])))
    np.testing.assert_allclose(loss, best, atol=2e-11)
    return 1 << (g-1)


if __name__ == "__main__":
    check_boundaries()
    rng = np.random.default_rng(9247)
    samples = partitions = 0
    for n in [1, 2, 7, 8, 9, 31, 63, 64, 65, 125, 511, 512, 513, 1024]:
        for sample in [
            rng.uniform(size=n), rng.beta(2, 5, size=n),
            rng.choice([0., .125, .25, .5, .75, .875], size=n),
            np.full(n, .5), np.arange(n) / n,
        ]:
            partitions += check(sample)
            samples += 1
    print(f"{samples} samples passed, {partitions} partitions checked exhaustively.")
