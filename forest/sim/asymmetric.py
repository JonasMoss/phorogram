"""Compare a rebinned histogram forest with Chen's beta rows. See forest/notes/forests.md."""
import argparse
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.special import betaln, betainc, xlog1py, xlogy

from irregular import prepare


def beta(m, x, y):
    """Chen's kernel with smoothing parameter b = 1/m, evaluated at y."""
    u, v = m*x, m*(1-x)
    return np.exp(xlogy(u, y) + xlog1py(v, -y) - betaln(1+u, 1+v))


def endpoint_grid(m, rng):
    """One ordinary sine grid with exact beta endpoint rows after averaging."""
    if not np.isfinite(m) or m <= 2:
        raise ValueError("m must be greater than 2")
    left, _, last = rng.dirichlet([2., m-2, 2.])
    right = 1-last
    t = (np.arange(int(np.ceil(np.sqrt(m))))+rng.random())/np.sqrt(m)
    cuts = np.sin((np.pi/2)*t[t < 1])**2
    return np.unique(np.r_[0., left, cuts[(left < cuts) & (cuts < right)], right, 1.])


class Rebin:
    """m middle counts, J fractional shifts and m*J equal output cells."""
    def __init__(self, m, J):
        if not all(isinstance(k, (int, np.integer)) and k >= 1 for k in (m, J)):
            raise ValueError("m and J must be positive integers")
        self.m, self.J = m, J
        self.q = m*J
        self.edges = np.linspace(0., 1., self.q+1)
        self.u = (np.arange(self.q)+.5)/J
        self.logcoef = -betaln(1+self.u, 1+m-self.u) - np.log(m+1)

    def probabilities(self, y):
        """p_m(u,y) for all fractional ranks u and one or more observations y."""
        y = np.asarray(y)[..., None]
        return np.exp(self.logcoef + xlogy(self.u, y) + xlog1py(self.m-self.u, -y))

    def row(self, x, y):
        """A row of the infinite forest. The last bin includes 1."""
        if not 0 <= x <= 1:
            raise ValueError("the query must lie in [0,1]")
        i = min(int(self.q*x), self.q-1)
        p = self.probabilities(y)
        return self.m*p[..., i] + np.maximum(0., 1-p.sum(axis=-1)/self.J)

    def mean(self, sample):
        """Exact mean over all trees, computed in batches."""
        data, _ = prepare(sample)
        total = np.zeros(self.q)
        batch = max(1, 500_000//self.q)
        for i in range(0, len(data), batch):
            total += self.probabilities(data[i:i+batch]).sum(axis=0)
        height = total * (self.m / len(data))
        return height + max(0., 1-height.mean())

    def tree(self, sample, rng):
        """One random tree. Spread the two outer counts uniformly."""
        data, _ = prepare(sample)
        j = rng.integers(self.J)
        shift = (j+.5)/self.J
        gaps = rng.dirichlet(np.r_[shift, np.ones(self.m), 1-shift])
        # The outer gaps can round to zero. Keep 0 and 1 in the outer cells.
        cuts = np.clip(np.cumsum(gaps[:-1]), np.nextafter(0., 1.), 1.)
        ranks = np.searchsorted(data, cuts)
        height = np.full(self.q, (ranks[0]+len(data)-ranks[-1])/len(data))
        height[j::self.J] += self.q*np.diff(ranks)/len(data)
        return height


def fit(sample, m, J):
    """Return the output edges and heights of the analytically averaged estimator."""
    design = Rebin(m, J)
    return design.edges, design.mean(sample)


def check():
    close = np.testing.assert_allclose
    rng = np.random.default_rng(5136)
    for m in (3, 23, 64):
        edges = endpoint_grid(m, rng)
        assert edges[0] == 0 and edges[-1] == 1 and np.all(np.diff(edges) > 0)
        for y in [0., .015, .1, .6]:
            # Integrate 1/W against the density of the first width W above y.
            val = quad(lambda w: m*(m+1)*(1-w)**(m-1), y, 1)[0]
            close(val, beta(m, 0., y), atol=1e-13)
    for m, J in [(1, 1), (6, 3), (16, 8)]:
        design = Rebin(m, J)
        y = np.r_[0., 1e-8, .12, .8, .999, 1.]
        u = design.u
        # Probability between successive Dirichlet cuts by their marginal CDFs.
        mass = (betainc(u, m+1-u, y[:, None])-betainc(u+1, m-u, y[:, None]))
        close(mass, design.probabilities(y), atol=2e-14)
        assert np.max(mass.sum(axis=1)/J) <= 1+1e-13
        for height in [design.mean(y), design.tree(y, rng)]:
            assert np.all(height >= 0)
            close(np.diff(design.edges) @ height, 1.)
        kernels = np.array([design.row(t, y) for t in design.u/m])
        close(kernels.mean(axis=1), design.mean(y))
        close(kernels.mean(axis=0), 1.)
        # Integrate a kernel row over y, including the recycled mass.
        for x in [0., .37, 1.]:
            close(quad(lambda z: design.row(x, z), 0, 1, limit=300)[0], 1., atol=1e-8)
    # Check the individual-tree mechanism against its analytic average.
    sample = rng.beta(2, 5, 128)
    design = Rebin(5, 3)
    trees = np.array([design.tree(sample, rng) for _ in range(8192)])
    assert np.all(abs(trees.mean(axis=0)-design.mean(sample))
                  < 5*trees.std(axis=0)/np.sqrt(len(trees)))
    extreme = Rebin(12, 256)
    for _ in range(50):
        close(extreme.tree([0., 1.], rng), 1.)
    print("Checks passed.")


def ramp(design):
    """Scaled integrated squared bias and bounds for n times variance on f(y)=2y."""
    m, q, u = design.m, design.q, design.u
    shrink = m**2/((m+1)*(m+2))
    bias = ((1-shrink)**2*(1-q**-2)+q**-2)/3
    mean_square = 1 + shrink**2*(1-q**-2)/3
    pp = np.exp(2*design.logcoef + betaln(2*u+1, 2*(m-u)+1))
    # Reflection reduces the kernel square to uniform weighting. The unknown
    # integral of the squared outer probability lies in [0, 1/(m+1)].
    upper = m*m*pp.mean()+2/(m+1)-mean_square
    return m*m*bias, (upper-1/(m+1))/np.sqrt(m), upper/np.sqrt(m)


def comparison():
    """L1 row errors at x = 1/(2m), comparing integer and fractional ranks."""
    print("    m    J    integer    fractional   bound")
    rows = []
    for J in [2, 4, 8, 16, 32]:
        m = J**2
        x = .5/m
        design = Rebin(m, J)

        def error(kernel):
            # Both rows have mass one. Integrate twice the positive part of
            # their difference in z=m*y. Split near zero to resolve the peak.
            def loss(z):
                return 2*max(0., beta(m, x, z/m)-kernel(z/m))/m
            points = [v for v in [.01, .1, .5, 1, 2, 4, 8, 16, 32] if v < m]
            return quad(loss, 0, m, points=points, epsabs=2e-9, limit=300)[0]

        integer = error(lambda y: beta(m, 0, y))
        fractional = error(lambda y: design.row(x, y))
        bound = 2/(m+1)+np.pi/(2*np.sqrt(3)*J)
        assert 0 < fractional < bound
        rows.append((m, integer, fractional, bound))
        print(f"{m:5d} {J:4d}    {integer:.6f}   {fractional:.6f}    {bound:.6f}")
    print("    m    m² bias²     n variance / √m")
    for m in [64, 1024, 16384]:
        b, lo, hi = ramp(Rebin(m, int(np.sqrt(m))))
        print(f"{m:5d}    {b:.6f}     [{lo:.7f}, {hi:.7f}]")
    assert abs(b-3) < .002 and abs(hi-np.sqrt(np.pi)/2) < .03
    return np.array(rows)


def figure(rows):
    """Compare the boundary shapes and the row errors on the full interval."""
    import matplotlib.pyplot as plt

    plt.rcParams.update({'svg.fonttype': 'none', 'svg.hashsalt': 'fractional',
                         'font.family': 'DejaVu Sans', 'font.size': 11,
                         'text.color': '#192f47', 'xtick.color': '#415970',
                         'ytick.color': '#192f47', 'axes.labelcolor': '#192f47'})
    fig, (left, right) = plt.subplots(1, 2, figsize=(10.6, 3.75), layout='constrained')
    m, J = 64, 8
    design = Rebin(m, J)
    z = np.linspace(0, np.sqrt(6), 600)**2
    x, y = .5/m, z/m
    first, second = '#b64b13', '#00736e'
    left.set_title('Inside the boundary layer   ·   m = 64', loc='left', weight='bold', pad=10)
    left.plot(z, beta(m, 0., y)/m, '--', color=first, lw=2, label='Integer rank')
    left.plot(z, beta(m, x, y)/m, color='#233450', lw=2.5, label='Target beta')
    left.plot(z, design.row(x, y)/m, color=second, marker='o', ms=4, mfc='white',
              markevery=20, lw=1.4, label='Fractional rank')
    left.set(xlim=(0, 6), ylim=(0, 1.05), xlabel='Rescaled observation   m y',
             ylabel='Rescaled kernel height')
    m, integer, fractional, _ = rows.T
    right.set_title('Distance from the target beta row', loc='left', weight='bold', pad=10)
    right.set_xscale('log', base=4)
    right.set_yscale('log')
    right.plot(m, integer, '--s', ms=5, color=first, lw=2, label='Integer rank')
    right.plot(m, fractional, '-o', ms=6, color=second, lw=2, label='Fractional rank')
    right.set(ylim=(.009, .62), xlabel='Inverse smoothing parameter   m', ylabel='L¹ error')
    right.set_xticks(m, [str(int(i)) for i in m])
    right.set_yticks([.01, .02, .05, .1, .2, .5], ['0.01', '0.02', '0.05', '0.1', '0.2', '0.5'])
    for ax in [left, right]:
        ax.spines[:].set_visible(False)
        ax.tick_params(which='both', length=0, pad=6)
        ax.grid(axis='y', color='#d7dfe9', lw=.75)
    left.legend(frameon=False, handlelength=2.7, loc='upper right')
    path = Path(__file__).resolve().parents[1] / 'notes' / 'asymmetric.svg'
    fig.savefig(path, metadata={'Date': None})
    plt.close(fig)
    path.write_text('\n'.join(line.rstrip() for line in path.read_text().splitlines())+'\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--figure', action='store_true', help='regenerate the figure with Matplotlib')
    args = parser.parse_args()
    check()
    rows = comparison()
    if args.figure:
        figure(rows)
