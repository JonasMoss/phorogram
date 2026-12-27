"""Reproduce the finite-forest check in notes/forests.md with Python 3 and NumPy.

fit(sample) uses coordinated shifts and fit_poisson(sample, seed) uses random cuts.
Both return the edges and heights of the averaged density.
Running the file integrates the risk without drawing samples or gridding x.
"""
from math import ceil, pi

import numpy as np


def bins(m, trees, mapped=True):
    """All trees' bins as pairs of indices in the ordered union of their edges."""
    # Cut k of tree j has index 1 + k*trees + j. Successive cuts of
    # that tree are trees indices apart, except where clipped at 0 and 1.
    count = m * trees
    t = (np.arange(count) + 0.5) / count
    edges = np.r_[0.0, np.sin(pi * t / 2)**2 if mapped else t, 1.0]
    i = np.arange(count + trees)
    return edges, np.maximum(i + 1 - trees, 0), np.minimum(i + 1, count + 1)


def average(values, trees):
    """Interval i of the union is covered by bins i through i+trees-1."""
    return np.convolve(values, np.ones(trees), mode="valid") / trees


def prepare(sample):
    """Sort the data and find the least m with m**5 >= n."""
    x = np.asarray(sample, dtype=float)
    if x.ndim != 1 or not len(x) or not np.all((0 <= x) & (x <= 1)):
        raise ValueError("expected a nonempty sample in [0, 1]")
    m = ceil(len(x)**0.2)
    if (m - 1)**5 >= len(x):  # avoid rounding up an exact fifth power
        m -= 1
    return np.sort(x), m


def fit(sample):
    """Equally spaced shifts with narrower end bins, including observations at 1."""
    x, m = prepare(sample)
    edges, left, right = bins(m, m)
    rank = np.searchsorted(x, edges)
    rank[-1] = len(x)
    heights = (rank[right] - rank[left]) / (len(x) * (edges[right] - edges[left]))
    return edges, average(heights, m)


def fit_poisson(sample, seed=None):
    """Independent Poisson partitions matching the leading local second moment of fit."""
    x, m = prepare(sample)
    rng = np.random.default_rng(seed)
    partitions = []
    for _ in range(m**2):
        t = rng.random(rng.poisson(np.sqrt(6)*m))
        edges = np.unique(np.r_[0.0, np.sin(pi*t/2)**2, 1.0])
        rank = np.searchsorted(x, edges)
        rank[-1] = len(x)
        partitions.append((edges, np.diff(rank) / (len(x) * np.diff(edges))))

    union = np.unique(np.concatenate([edges for edges, _ in partitions]))
    forest = np.zeros(len(union) - 1)
    for edges, height in partitions:
        # The left endpoint of each small interval determines its containing bin.
        forest += height[np.searchsorted(edges[1:], union[:-1], side="right")]
    return union, forest / len(partitions)


def risk(m, trees, density, mapped=True):
    """Return squared bias, integrated variance and average one-tree MISE for n=m^5."""
    n = m**5
    c0, c1, c2 = density  # f(x) = c0 + c1*x + c2*x^2
    edges, left, right = bins(m, trees, mapped)
    lo, hi = edges[left], edges[right]
    width = hi - lo

    def mean(a, b):
        return c0 + c1*(a+b)/2 + c2*(a*a + a*b + b*b)/3

    def projection_loss(a, b):
        return (c1 + c2*(a+b))**2 * (b-a)**3/12 + c2**2 * (b-a)**5/180

    # On each small interval split the loss at its exact population mean.
    pop = mean(lo, hi)
    forest = average(pop, trees)
    a, b = edges[:-1], edges[1:]
    bias = np.sum(projection_loss(a, b) + (b-a)*(forest - mean(a, b))**2)
    np.testing.assert_allclose(np.sum((b-a)*forest), 1, atol=1e-12, rtol=0)

    # For each ordered pair of bins the integral of the kernel product
    # against f(y) is |intersection| * mass(intersection) / (width1 * width2).
    # Both ends are ordered. Only bins fewer than 'trees' indices apart overlap.
    moment = pop.sum()
    for offset in range(1, trees):
        a, b = lo[offset:], hi[:-offset]
        moment += 2*np.sum((b-a)**2 * mean(a, b) / (width[offset:] * width[:-offset]))
    var = (moment/trees**2 - np.sum(np.diff(edges)*forest**2)) / n
    one = (projection_loss(lo, hi).sum() + (pop - width*pop**2).sum()/n) / trees
    return bias, var, one


def check():
    # Tied data at one end must give exactly zero away from that end.
    for endpoint in (0, 1):
        edges, height = fit(np.full(1000, endpoint))
        assert np.all(height >= 0) and np.any(height == 0)
        np.testing.assert_allclose(np.diff(edges) @ height, 1)

    # Cross-check the average, including edge ties, against explicit count histograms.
    edges, _, _ = bins(4, 4)
    x = np.resize(edges, 4**5)
    union, height = fit(x)
    np.testing.assert_array_equal(union, edges)
    mid = (union[:-1] + union[1:])/2
    direct = np.zeros_like(mid)
    for j in range(4):
        cuts = np.r_[0, union[1+j:-1:4], 1]
        h = np.histogram(x, bins=cuts, density=True)[0]
        direct += h[np.searchsorted(cuts, mid)-1] / 4
    np.testing.assert_allclose(height, direct, atol=1e-12)

    # The same observations, now with fresh Poisson cuts in each tree.
    edges_p, height_p = fit_poisson(x, seed=438)
    assert np.all(height_p >= 0) and np.all(np.diff(edges_p) > 0)
    np.testing.assert_allclose(np.diff(edges_p) @ height_p, 1)

    ramp, beta = (0, 2, 0), (0, 6, -6)
    # Cross-check all pair overlaps on a small grid by integrating over each
    # possible observation interval in the union. The ramp mass is b² - a².
    prob = np.diff(edges**2)
    kernel = np.zeros((len(mid), len(mid)))
    for j in range(4):
        cuts = np.r_[0, union[1+j:-1:4], 1]
        i = np.searchsorted(cuts, mid) - 1
        kernel += (i[:, None] == i[None, :]) / (4 * np.diff(cuts)[i])
    np.testing.assert_allclose(kernel @ np.diff(edges), 1)
    expected_var = np.diff(edges) @ (kernel**2 @ prob - (kernel @ prob)**2) / 4**5
    np.testing.assert_allclose(risk(4, 4, ramp)[1], expected_var)

    # For B=1 the pair formula must agree with the ordinary multinomial risk.
    for density in (ramp, beta):
        bias, var, one = risk(7, 1, density)
        np.testing.assert_allclose(bias + var, one, atol=1e-14, rtol=0)

    print("m     ramp bias²  variance    total   resampled phases   unmapped   beta total")
    for m in (8, 16, 32, 64, 128):
        bias, var, one = np.array(risk(m, m, ramp)) * m**4
        total = bias + var
        # The discrete phase law here is uniform on the same m phases.
        iid = total + (one - total)/m
        plain = sum(risk(m, m, ramp, mapped=False)[:2]) * m**4
        curved = sum(risk(m, m, beta)[:2]) * m**4
        print(f"{m:3}   {bias:10.6f} {var:9.6f} {total:9.6f} {iid:14.6f} "
              f"{plain:13.6f} {curved:12.6f}")

    # Check the leading terms at the largest size, allowing for the finite-m terms.
    scaled = [bias, var, iid/m, plain/m, curved]
    limits = [pi**4/108 + pi**2/18, 2/3, pi**2/18, 1/10, pi**4/20 + pi**2/10 + 1/2]
    for value, limit, tol in zip(scaled, limits, [0.005, 0.02, 0.04, 0.1, 0.01]):
        np.testing.assert_allclose(value, limit, rtol=tol)


if __name__ == "__main__":
    check()
