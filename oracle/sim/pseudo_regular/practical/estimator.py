"""Pseudo-regular count histograms on a known bounded interval."""
import ctypes
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path

import numpy as np
from scipy.fft import dct, idct


@dataclass(frozen=True)
class Histogram:
    edges: np.ndarray
    counts: np.ndarray
    heights: np.ndarray
    indices: np.ndarray  # partition edges in grid cells

    @property
    def run_starts(self):
        """Zero-based bin indices where a new width begins."""
        return np.r_[0, 1 + np.flatnonzero(np.diff(self.indices, 2))]

    @property
    def runs(self):
        return len(self.run_starts)

    def density(self, points):
        """Evaluate with numpy.histogram conventions, zero outside support."""
        x = np.asarray(points, dtype=float)
        k = np.searchsorted(self.edges[1:-1], x, side='right')
        y = np.where((x >= self.edges[0]) & (x <= self.edges[-1]), self.heights[k], 0.)
        return np.where(np.isnan(x), np.nan, y)


def _numpy_path(m, q, price, minimum):
    g = len(m)-1
    state = np.full((g+1, g+1), np.inf)
    best = np.full(g+1, np.inf)
    best[0] = -price
    parent = np.zeros(g+1, dtype=int)
    scale = g/np.arange(1, g+1)
    for j in range(minimum, g+1):
        # Candidate last edge i in [0, j-minimum]. Continue the same
        # width j-i or start a run at i using the best prefix there.
        end = j-minimum+1
        p = m[j]-m[:end]
        v = np.minimum(best[:end]+price, state[j, :end])
        v += p*(p-2*(q[j]-q[:end]))*scale[:j][::-1][:end]
        # Write this cost to the entry for the next continuation.
        start = max(0, 2*j-g)
        state[j+minimum:2*j+1, j] = v[start:][::-1]
        i = np.argmax(v <= v.min()+1e-14)
        best[j], parent[j] = v[i], i
    path = [g]
    j = g
    while j:
        width = j-parent[j]
        while True:
            i = j-width
            path.append(i)
            more = price > 0 and state[j, i] <= best[i]+price
            j = i
            if not more:
                break
    return np.array(path[::-1])


@lru_cache(maxsize=1)
def _native():
    file = Path(__file__).with_name('_runs.so')
    if not file.is_file():
        return None
    fn = ctypes.CDLL(str(file)).run_path
    vec = np.ctypeslib.ndpointer(dtype=np.float64, ndim=1, flags='C_CONTIGUOUS')
    out = np.ctypeslib.ndpointer(dtype=np.int32, ndim=1, flags='C_CONTIGUOUS')
    fn.argtypes = [ctypes.c_int, vec, vec, ctypes.c_double, ctypes.c_int, out]
    fn.restype = ctypes.c_int
    return fn


def _path(m, q, price, minimum=1):
    fn = _native()
    if fn is None:
        return _numpy_path(m, q, price, minimum)
    out = np.empty(len(m), dtype=np.int32)
    k = fn(len(m)-1, m, q, price, minimum, out)
    if not k:
        raise MemoryError("run search")
    return out[:k][::-1].copy()


# Least squares linear splines, on the menu used in splines/sim/methods.R.
_KNOTS = (*range(1, 13), 14, 16, 18, 20, 24, 28, 32, 40, 48, 56, 64, 80, 96, 128)


@lru_cache(maxsize=len(_KNOTS))
def _gram(k):
    a = np.diag(np.r_[2, np.full(k-1, 4), 2])
    b = np.diag(np.ones(k), 1)
    inv = 6*k*np.linalg.inv(a+b+b.T)
    return inv, inv.diagonal(), inv.diagonal(1), np.arange(k+1)/k


def _splines(x, grid, limit):
    """Exact LOO scores relative to the constant, and integrated fits."""
    n = x.size
    z = np.sort(x)
    s1 = np.r_[0., z.cumsum()]
    s2 = np.r_[0., (z*z).cumsum()]
    for k in _KNOTS:
        if k > limit:
            break
        inv, diag, off, t = _gram(k)
        ix = np.searchsorted(z, t, side='right')
        ix[0] = 0
        # Sums of 1, u, u^2 on each span, where u = k*x-j.
        count = np.diff(ix)
        j = np.arange(k)
        u = k*np.diff(s1[ix])-j*count
        u2 = k*k*np.diff(s2[ix])-j*(2*u+j*count)
        v = np.zeros(k+1)
        v[1:] = u
        v[:-1] += count-u
        y = np.einsum('ij,j->i', inv, v/n)
        trace = diag[:-1]@(count-2*u+u2)+2*off@(u-u2)+diag[1:]@u2
        score = (2*trace/n-(n+1)*(y@v/n))/(n-1)+1
        # Integrate each linear piece, including partial spans.
        j = np.minimum((grid*k).astype(int), k-1)
        w = grid-t[j]
        prim = np.zeros(k+1)
        prim[1:] = np.cumsum(y[:-1]+y[1:])/(2*k)
        yield score, prim[j]+w*(y[j]+(.5*k)*w*np.diff(y)[j])


def _gaussians(x, g, limit):
    """Smoothed cosine series on midpoint-binned data, plus the constant."""
    n = x.size
    order = 4*limit
    m = max(4096, 4*g, 2*order+1)
    count = np.bincount(np.minimum((x*m).astype(int), m-1), minlength=m)
    a = dct(count.astype(float), norm='ortho')*np.sqrt(m)/n
    b = a[1:order+1]
    # phi_j^2 = 1 + phi_{2j}/sqrt(2). For coefficient multiplier h,
    # integral of square minus twice LOO cross term, omitting the constant.
    var = (1+a[2:2*order+1:2]/np.sqrt(2)-b*b)/(n-1)
    scale = 2**np.arange(-1., np.log2(limit)+1e-12, .25)
    j = np.arange(1, order+1)
    h = np.vstack([np.zeros(order), np.exp(-.5*(j/scale[:, None])**2)])
    score = (h*(2*var+(h-2)*b*b)).sum(axis=1)
    # Integrate over a whole number of subcells per grid cell via DCT-III.
    size = (1+order//g)*g
    coef = np.column_stack([np.ones(len(h)), h*b*np.sinc(j/(2*size))])
    mass = idct(coef, n=size, norm='ortho')/np.sqrt(size)
    return score, mass.reshape(len(h), g, -1).sum(axis=2)


def _legendre(x, grid, limit):
    """Dyadic-degree projections. Accumulate the moments in bounded space."""
    from numpy.polynomial.legendre import legvander
    n = len(x)
    orders = 2**np.arange(int(np.log2(min(64, limit)))+1)
    j = np.arange(1, orders[-1]+1)
    norm = np.sqrt(2*j+1)
    first = np.zeros(len(j))
    second = np.zeros(len(j))
    for start in range(0, n, 8192):
        p = legvander(2*x[start:start+8192]-1, len(j))[:, 1:]
        first += p.sum(axis=0)
        second += (p*p).sum(axis=0)
    a = (first/n)*norm
    var = ((second/n)*norm**2-a*a)/(n-1)
    scores = (2*var-a*a).cumsum()[orders-1]
    p = legvander(2*grid-1, len(j)+1)
    prim = ((p[:, 2:]-p[:, :-2])*(a/(2*norm))).cumsum(axis=1)
    return scores, grid+prim[:, orders-1].T


def _pilot(x, g, legendre=False):
    n = x.size
    limit = min(512, int(np.ceil(6*np.cbrt(n))))
    scores, masses = _gaussians(x, g, limit)
    grid = np.arange(g+1)/g
    s, q = zip(*_splines(x, grid, limit))
    scores = np.r_[scores, s]
    if legendre:
        extra, primitives = _legendre(x, grid, limit)
        scores = np.r_[scores, extra]
        q = np.vstack([q, primitives])
    weights = np.exp(-(scores-scores.min())*n/4)
    mass = np.einsum('i,ij->j', weights, np.vstack([masses, np.diff(q)]))
    mass = np.maximum(0., mass)
    return np.r_[0., mass.cumsum()/mass.sum()]


def _cells(n):
    return 120*min(16, int(np.ceil(np.cbrt(n)/2)))


def _empirical(x, grid):
    # Use the *physical* edges for both the optimization and the output.
    # E.g., (x-a)/(b-a) need not reproduce a grid point exactly.
    index = np.searchsorted(grid[1:-1], x, side='right')
    return np.r_[0, np.bincount(index, minlength=len(grid)-1).cumsum()]


def fit(x, *, support=(0., 1.), penalty=.1, cells=None, min_cells=1, legendre=False):
    """Fit an empirical pseudo-regular histogram on known bounded support.

    x is a finite 1-D sample of at least two observations. Each change in
    grid width costs penalty / len(x) in squared L2 distance on [0, 1].
    penalty=0 allows fully irregular bins. Set cells (1..4096) to override
    the grid size, min_cells to impose a minimum width in grid units.
    legendre=True adds dyadic polynomial projections to the pilot.
    Output edges and densities are in the original units.
    """
    x = np.asarray(x, dtype=float)
    a, b = map(float, support)
    if not np.isfinite(b-a) or b <= a:
        raise ValueError('support must have finite positive length')
    if x.ndim != 1 or x.size < 2 or not np.all((x >= a) & (x <= b)):
        raise ValueError('need at least two finite observations in the support')
    if cells is None:
        cells = _cells(x.size)
    if (not all(isinstance(i, (int, np.integer)) for i in (cells, min_cells))
            or not 1 <= min_cells <= cells <= 4096):
        raise ValueError('require integer 1 <= min_cells <= cells <= 4096')
    penalty = float(penalty)
    if not np.isfinite(penalty) or penalty < 0:
        raise ValueError('penalty must be finite and nonnegative')
    grid = a+(b-a)*(np.arange(cells+1)/cells)
    grid[-1] = b
    if np.any(np.diff(grid) <= 0):
        raise ValueError('support is too narrow for distinct floating-point edges')
    count = _empirical(x, grid)
    q = _pilot((x-a)/(b-a), cells, legendre)
    ix = _path(count/x.size, q, penalty/x.size, min_cells)
    edges = grid[ix]
    counts = np.diff(count[ix])
    heights = (counts/x.size)/np.diff(edges)
    if not np.all(np.isfinite(heights)):
        raise ValueError('density outside floating-point range')
    return Histogram(edges, counts, heights, ix)
