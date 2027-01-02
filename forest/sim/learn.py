"""Data-driven shifted histograms. All selectors use the sample only."""
from functools import lru_cache

import numpy as np
from numpy.polynomial.legendre import legvander

from widths import sine_map, solve, window

CELLS = 512
SHIFTS = 128
X = np.linspace(0, 1, CELLS+1)


def identity(t):
    return t


def edges(mapping, cuts):
    return np.r_[0., mapping((np.arange(cuts)+0.5)/cuts), 1.]


def estimate(x, rank, trees=SHIFTS):
    """Forest heights and leave-one-out least-squares score for a fixed design."""
    n = rank[-1]
    i = np.arange(len(x)-2+trees)
    left = np.maximum(i+1-trees, 0)
    right = np.minimum(i+1, len(x)-1)
    count = rank[right] - rank[left]
    h = count/(n*(x[right]-x[left]))
    height = window(h, trees)[trees-1:]/trees
    norm = np.sum(height**2 * np.diff(x))
    score = norm - 2*np.sum((count-1)*h)/((n-1)*trees)
    return height, score


@lru_cache(None)
def basis(kind):
    # Empirical moments from grouped observations, evaluated at cell midpoints.
    def matrix(x):
        if kind == "cos":
            return np.sqrt(2)*np.cos(np.outer(x, np.arange(1, 49)*np.pi))
        j = np.arange(1, 25)
        return legvander(2*x-1, len(j))[:, 1:]*np.sqrt(2*j+1)
    return matrix((X[:-1]+X[1:])/2), matrix(X)


def project(counts, kind, simple=False):
    """Select a polynomial degree or threshold individual cosine coefficients."""
    n = counts.sum()
    design, values = basis(kind)
    coef = (counts @ design)/n
    if kind == 'leg':
        score = np.r_[0., np.cumsum(coef**2 - (3.5 if simple else np.log(n))/n)]
        degree = score.argmax()
        coef[degree:] = 0
        gain = score[degree]
    else:
        penalty = (2*np.log(len(coef))+np.log(n)/2)/n
        coef[coef**2 <= penalty] = 0
        gain = np.maximum(0, coef**2-penalty).sum()
    return gain, Pilot(1 + values @ coef, kind)


class Pilot:
    def __init__(self, f, kind):
        d = np.gradient(f, 1/CELLS, edge_order=2)
        if kind == 'cos':
            d[[0, -1]] = 0
        f = np.maximum(f, 0.001)
        mass = np.trapezoid(f, X)
        self.f, self.d = f/mass, d/mass
        self.cumulative = np.r_[0., np.cumsum((self.f[1:]+self.f[:-1])/(2*CELLS))]
        self.cumulative[-1] = 1.

    def cdf(self, x):
        return np.interp(x, X, self.cumulative)

    def model(self, x):
        return np.interp(x, X, self.f), np.interp(x, X, self.d), None

    def mapping(self):
        """Solve the width equation on intervals between estimated slope reversals."""
        d = self.d
        if abs(d).max() < 1e-8:
            return identity
        flips = np.flatnonzero(d[1:]*d[:-1] < 0)
        turns = X[flips] + d[flips]/(d[flips]-d[flips+1])/CELLS
        # A symmetric sample can put a turning point exactly on a node.
        zero = np.flatnonzero((d[1:-1] == 0) & (d[:-2]*d[2:] < 0))+1
        knots = np.r_[0., np.sort(np.r_[turns, X[zero]]), 1.]
        pieces = []
        for a, b in zip(knots, knots[1:]):
            if b-a < 1e-7:
                continue
            x, p = solve(self.model, a, b, size=max(32, round(256*(b-a))))
            # Evaluate 1/v at interval midpoints, including near singular endpoints.
            mid = (x[1:]+x[:-1])/2
            density = np.sqrt(abs(np.interp(mid, X, d))/(6*(p[1:]+p[:-1])))
            pieces.append((x[1:], np.diff(x)*density))
        x, mass = np.concatenate(pieces, axis=1)
        t = np.r_[0., np.cumsum(mass)]
        t /= t[-1]
        y = np.r_[0., x]
        y[-1] = 1
        return lambda u: np.interp(u, t, y)


def weighted(counts, guide):
    """Use inverse-variance weights and select terms by forward weighted regression."""
    n = counts.sum()
    w = 1/np.maximum(.1, (guide.f[1:]+guide.f[:-1])/2)
    y = counts*CELLS/n - 1
    best = None
    for kind in ('leg', 'cos'):
        design, values = basis(kind)
        gram = design.T @ (design * w[:, None]) / CELLS
        rhs = design.T @ (w*y) / CELLS
        active = []
        if kind == 'leg':
            # Prefix fits by triangular whitening.
            z = np.linalg.solve(np.linalg.cholesky(gram), rhs)
            scores = np.r_[0., np.cumsum(n*z*z - np.log(n))]
            active = list(range(scores.argmax()))
            gain = scores.max()
        else:
            # Forward selection by reduction in squared loss after refitting.
            G, r, gain = gram.copy(), rhs.copy(), 0.
            penalty = 2*np.log(len(r)) + np.log(n)/2
            for _ in range(len(r)):
                change = n*r**2/np.maximum(np.diag(G), 1e-10)
                change[active] = -1
                j = np.argmax(change)
                if change[j] <= penalty:
                    break
                gain += change[j]-penalty
                active.append(j)
                col = G[:, j].copy()
                r -= col*(r[j]/col[j])
                G -= np.outer(col, col)/col[j]
        if best is None or gain > best[0]:
            coef = np.linalg.solve(gram[np.ix_(active, active)], rhs[active])
            best = gain, kind, 1 + values[:, active] @ coef, active
    _, kind, f, active = best
    return Pilot(f, kind), kind, active


class Menu:
    """Evaluate all bandwidths together using a single array of bin edges."""
    def __init__(self, n, trees=SHIFTS):
        self.n, self.trees = n, trees
        self.cuts = np.rint(n**0.2 * trees * 2**(np.arange(-6, 17)/6)).astype(int)
        self.t = np.concatenate([edges(identity, k) for k in self.cuts])
        self.start = np.r_[0, np.cumsum(self.cuts[:-1]+2)]
        base = np.repeat(self.start, self.cuts+trees)
        j = np.arange(len(base)) - np.repeat(np.r_[0, np.cumsum(self.cuts[:-1]+trees)],
                                           self.cuts+trees)
        self.left = base + np.maximum(j+1-trees, 0)
        self.right = base + np.minimum(j+1, np.repeat(self.cuts+1, self.cuts+trees))
        self.begin = np.r_[0, np.cumsum(self.cuts[:-1]+trees)]
        self.i = np.arange(len(self.t)-1)
        self.i = self.i[np.diff(self.t) > 0]
        self.index = np.repeat(self.begin-self.start, self.cuts+1)+self.i
        self.offset = np.r_[0, np.cumsum(self.cuts[:-1]+1)]

    def choose(self, pilot, mapping):
        """Plug-in integrated squared bias plus leading integrated variance."""
        x = mapping(self.t)
        F = pilot.cdf(x)
        mean = (F[self.right]-F[self.left])/(x[self.right]-x[self.left])
        prefix = np.r_[0., np.cumsum(mean)]
        h = (prefix[self.index+self.trees]-prefix[self.index])/self.trees
        loss = h*(h*np.diff(x)[self.i] - 2*np.diff(F)[self.i])
        bias = np.add.reduceat(loss, self.offset)  # omit the common pilot norm
        scale = self.cuts/self.trees
        avg = np.interp(mapping((np.arange(256)+0.5)/256), X, pilot.f).mean()
        costs = bias + 2*avg*scale/(3*self.n)
        best = costs.argmin()
        return costs[best], edges(mapping, self.cuts[best])


def select(counts, menu):
    """All pilot-based selectors. Return the sorted union of cuts for each."""
    _, poly = project(counts, 'leg', simple=True)
    smooth = menu.choose(poly, poly.mapping())
    lval, leg = project(counts, 'leg')
    cval, cos = project(counts, 'cos')
    pilot = cos if cval > lval else leg
    raw = menu.choose(pilot, pilot.mapping())
    pilot, kind, active = weighted(counts, pilot)
    ode = menu.choose(pilot, pilot.mapping())
    plain = menu.choose(pilot, identity)
    sine = menu.choose(pilot, sine_map)
    candidates = {'ash': plain, 'sine': sine, 'ode': ode}
    choice = min(candidates, key=lambda key: candidates[key][0])
    plans = {key: val[1] for key, val in candidates.items()}
    plans.update(poly=smooth[1], raw=raw[1], guard=plans[choice])
    return plans, dict(cosine=kind == 'cos', first_only=kind == 'cos' and active == [0],
                       pick_ode=choice == 'ode', pick_sine=choice == 'sine')


def fit(sample, method='guard'):
    """Return union edges and heights using all observations for the final counts.

    Methods: guard, ode, raw, poly, ash, sine, cv (ASH) or cv_both (ASH and sine).
    """
    x = np.asarray(sample, float)
    if x.ndim != 1 or len(x) < 2 or not np.all((0 <= x) & (x <= 1)):
        raise ValueError("expected at least two observations in [0, 1]")
    x = np.sort(x)
    menu = Menu(len(x))

    def evaluate(union):
        rank = np.searchsorted(x, union)
        rank[-1] = len(x)
        h, score = estimate(union, rank)
        return union, h, score

    if method in ('cv', 'cv_both'):
        maps = [identity] if method == 'cv' else [identity, sine_map]
        fits = (evaluate(edges(phi, k)) for phi in maps for k in menu.cuts)
        return min(fits, key=lambda fit: fit[2])[:2]
    plans, _ = select(np.histogram(x, bins=X)[0], menu)
    if method not in plans:
        raise ValueError(f"unknown method {method!r}")
    return evaluate(plans[method])[:2]
