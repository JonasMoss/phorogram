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
            # Independent exact floor of g*x for binary64 inputs.
            ix = [a*g//b for a,b in (t.as_integer_ratio() for t in x)]
            np.testing.assert_array_equal(counts, np.bincount(ix,minlength=g))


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


def check(x, multiplier=1):
    result = fit(x,multiplier=multiplier)
    scores, coefs = [], []
    j = 1
    while j**3 <= len(x)*multiplier**3:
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
    exact = np.array([a*g//b for a,b in (t.as_integer_ratio() for t in x)])
    for a in range(g):
        for b in range(a+1, g+1):
            height = np.mean((a <= exact) & (exact < b)) * g / (b-a)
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


def check_rmg_cic():
    """Compare with direct quadrature and left assignment at each cut."""
    from math import comb
    from fit import rmg_cic_scores

    nodes, weights = np.polynomial.legendre.leggauss(48)
    for first, last in [(.25, .99), (.25, .51), (.5, .7500001), (.5, .75), (.5, .91), (.5, .99)]:
        x = np.array([.25, first, .50, last])
        n = len(x)
        # Every observation exactly on a cut belongs on its left.
        partitions = [[0, 1], [0, .5, 1], [0, .25, .5, 1]]
        penalties, scores = rmg_cic_scores(x[::-1], partitions)
        slope = np.clip(12 * (x.mean() - .5), -1.5, 1.5)

        def q(t):
            return 1 + slope * (t - .5)

        for i, edges in enumerate(partitions):
            k = len(edges) - 1
            price = np.log(comb(n-1, k-1)) + k-1 + np.log(k)**2.5
            gap = ll = 0.
            for a, b in zip(edges, edges[1:]):
                obs = x[(a < x) & (x <= b)]
                height = len(obs) / (n * (b-a))
                ll += len(obs) * np.log(height)
                y = q(a + (nodes+1)*(b-a)/2)
                gap += np.log(height / q(obs)).sum()
                gap -= n * (b-a)/2 * (weights @ (y * np.log(height/y)))
            actual = penalties[i], scores[i]
            target = gap + price / np.log(n)
            np.testing.assert_allclose(actual, [target, target-ll], atol=1e-11, rtol=0)
    for bad in [[0, .45, 1], [0, .25, .5, .51, 1]]:
        with np.testing.assert_raises(ValueError):
            rmg_cic_scores([.25, .5, .51, .9], [bad])


if __name__ == "__main__":
    check_rmg_cic()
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
    print(f"{samples} original fits passed, {partitions} partitions checked exhaustively.")
    extra = 0
    for n in [1, 3, 7, 8, 63, 64, 100, 500, 512]:
        extra += check(rng.beta(2, 3, size=n),multiplier=4)
    print(f"9 enlarged fits passed, {extra} partitions checked exhaustively.")
