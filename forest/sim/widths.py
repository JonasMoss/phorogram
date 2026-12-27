"""Optimal local widths for shifted histograms. Run from forest with Python 3, NumPy and SciPy."""
from math import pi, sqrt

import numpy as np
from scipy.integrate import quad
from scipy.interpolate import PchipInterpolator
from scipy.linalg import solve_banded
from scipy.optimize import minimize_scalar


def ramp(x):
    return 2*x, 2 + 0*x, 0*x


def line(x):
    return 0.5+x, 1 + 0*x, 0*x


def beta(x):
    return 6*x*(1-x), 6-12*x, -12 + 0*x


def wave(x, k=0):
    """Monotone with flat ends. A ripple in the slope when k > 0."""
    u = pi*x
    f = 1 - 0.9*np.cos(u)
    rho = 0.8 if k else 0
    if k:
        a, b = 2*k-1, 2*k+1
        f += 0.45*rho*(np.cos(a*u)/a - np.cos(b*u)/b)
    factor = 1 + rho*np.cos(2*k*u)
    d = 0.9*pi*np.sin(u)*factor
    dd = 0.9*pi**2*(np.cos(u)*factor - 2*k*rho*np.sin(u)*np.sin(2*k*u))
    return f, d, dd


def weight(model, x):
    f, d, _ = model(x)
    return f * np.sqrt(abs(d)) / (3*sqrt(3))


def solve(model, left=0, right=1, size=4096):
    """Discrete minimizer on one monotone interval. Interior mass-lumped quadrature."""
    u = np.linspace(0, 1, size+1)
    t = u**3 / (u**3 + (1-u)**3)
    x = left + (right-left)*t
    dx = np.diff(x)
    a = weight(model, x[1:-1]) * (dx[:-1]+dx[1:])/2
    p = (t*(1-t))**0.8
    p *= (np.sum(a/np.sqrt(p[1:-1])) / (4*np.sum(np.diff(p)**2/dx)))**0.4
    off = -1/dx[1:-1]
    for _ in range(60):
        y = p[1:-1]
        source = a/(4*y**1.5)
        diag = 1/dx[:-1] + 1/dx[1:] + 1.5*source/y
        jac = np.array([np.r_[0, off], diag, np.r_[off, 0]])
        step = solve_banded((1, 1), jac, source + np.diff(np.diff(p)/dx))
        y += min(1, 0.8/max(0.1, np.max(-step/y))) * step
        if np.max(abs(step/y)) < 5e-12:
            break
    else:
        raise ArithmeticError("Newton iteration did not converge")
    return x, p


def quadrature(order=12):
    z, w = np.polynomial.legendre.leggauss(order)
    # Use a sine change on each interval, including the singular end cells.
    theta = (z+1)*pi/2
    r = np.sin(theta/2)**2
    return r, w*np.sin(theta)*pi/4


def blend(y, r):
    return y[:-1, None] + np.diff(y)[:, None]*r


def check_cost(model, x, p):
    """Continuous primal and dual functionals, both evaluated numerically."""
    r, w = quadrature()

    dx = np.diff(x)
    slope = np.diff(p)/dx
    bias = np.sum(dx*slope**2)
    var = np.sum(dx * ((weight(model, blend(x, r))/np.sqrt(blend(p, r))) @ w))
    # Dual field interpolates successive primal slopes at the cell midpoints.
    mid = (x[1:]+x[:-1])/2
    delta = np.diff(mid)
    q = -np.diff(slope)/delta
    if np.any(q < 0):
        raise ArithmeticError("Dual field must be decreasing")
    integral = (dx[0]*slope[0]**2 + dx[-1]*slope[-1]**2)/2
    integral += np.sum(delta*(slope[:-1]**2 + slope[:-1]*slope[1:] + slope[1:]**2))/3
    lower = np.sum(6*delta*q**(1/3) * (((weight(model, blend(mid, r))/4)**(2/3)) @ w)) - integral
    return lower, bias+var, var/(4*bias)


def tuned(A, D, power):
    """Best amplitude, leading constant for A*c**power + D/c."""
    c = (D/(power*A))**(1/(power+1))
    return c, A*c**power + D/c


def baselines(model):
    """Sine and ordinary ASH with their own optimal global scales."""
    def g(x):
        _, d, dd = model(x)
        return (pi**2*((1-2*x)*d + x*(1-x)*dd)/12)**2

    A = quad(g, 0, 1, epsabs=1e-12)[0]
    D = 2/3 * quad(lambda t: model(np.sin(t*pi/2)**2)[0], 0, 1)[0]
    boundary = (model(0)[1]**2 + model(1)[1]**2)/80
    if boundary > 1e-24:
        plain = tuned(boundary, 2/3, 3)
    else:
        plain = tuned(quad(lambda x: (model(x)[2]/12)**2, 0, 1)[0], 2/3, 4)
    return tuned(A, D, 4), plain


examples = [('line', line, None), ('ramp', ramp, None), ('beta', beta, None),
            ('cos', wave, 0), ('k=3', lambda x: wave(x, 3), 3),
            ('k=10', lambda x: wave(x, 10), 10)]


def compare(size):
    print(f"\n{size} intervals per piece. ASH power is the exponent of 1/n.")
    print("target   dual       primal     V/(4A)   sine     ASH     power   vs sine  vs ASH")
    for name, model, k in examples:
        pieces = 2 if model is beta else 1
        x, p = solve(model, 0, 1/pieces, size)
        lo, hi, ratio = check_cost(model, x, p)
        lo *= pieces
        hi *= pieces
        assert -1e-10 < hi-lo < 5e-6 and abs(ratio-1) < 3e-6
        (_, sine), (_, ash) = baselines(model)
        power = '3/4' if k is None else '4/5'
        gain = '   —   ' if k is None else f'{1-hi/ash:7.3%}'
        print(f'{name:6} {lo:.8f} {hi:.8f} {ratio:.6f} {sine:.6f} {ash:.6f}  '
              f'{power}  {1-hi/sine:7.3%}   {gain}')


def coordinate(model, size, turns=()):
    """Invert the cumulative edge density 1/v by monotone interpolation."""
    r, w = quadrature()
    knots = [0, *turns, 1]
    cells, mass = [], []
    for a, b in zip(knots, knots[1:]):
        x, p = solve(model, a, b, size=size)
        density = np.sqrt(abs(model(blend(x, r))[1]) / (12*blend(p, r)))
        cells.append(x[1:])
        mass.append(np.diff(x) * (density @ w))
    t = np.r_[0., np.cumsum(np.concatenate(mass))]
    return t[-1], PchipInterpolator(t/t[-1], np.r_[0., np.concatenate(cells)])


def distribution(model, k):
    """Exact CDF for the finite experiments. k = 0 for the cosine."""
    if model is ramp:
        return lambda x: x*x

    def cdf(x):
        y = x - 0.9*np.sin(pi*x)/pi
        if k:
            a, b = 2*k-1, 2*k+1
            y += 0.36/pi*(np.sin(a*pi*x)/a**2 - np.sin(b*pi*x)/b**2)
        return y
    return cdf


def window(values, count):
    """Sum the last count entries at each index. Avoid subtracting large prefixes."""
    n = len(values)
    a = np.pad(values, (0, -n % count)).reshape(-1, count)
    total = a.cumsum(axis=1)
    total[1:, :-1] += a[:-1, :0:-1].cumsum(axis=1)[:, ::-1]
    return total.ravel()[:n]


def components(mapping, cdf, norm, trees, cuts):
    """Bias² and n times variance, integrated exactly for the finite collection."""
    # For spacing trees/cuts, the B shifted grids together have 'cuts' interior edges.
    x = np.r_[0., mapping((np.arange(cuts)+0.5)/cuts), 1.]
    F = cdf(x)
    idx = np.arange(cuts+trees)
    left = np.maximum(idx+1-trees, 0)
    right = np.minimum(idx+1, cuts+1)
    a, b = x[left], x[right]
    Fa, Fb = F[left], F[right]
    inv = 1/(b-a)
    mean = (Fb-Fa)*inv
    height = window(mean, trees)[trees-1:]/trees
    square = np.sum(np.diff(x)*height**2)
    bias = norm + square - 2*np.sum(np.diff(F)*height)
    # Earlier bins i overlapping bin j have indices j-B+1,...,j.
    # Expand (b_i-a_j)*(F(b_i)-F(a_j)) and sum in four sliding windows.
    # Center at the closer endpoint to avoid cancellation in short boundary bins.
    total = np.zeros_like(a)
    for origin in (0, 1):
        scale = inv * ((b > .5) == origin)
        r, s = b-origin, Fb-origin
        l, t = a-origin, Fa-origin
        total += (window(r*s*scale, trees) - l*window(s*scale, trees)
                  - t*window(r*scale, trees) + l*t*window(scale, trees))
    moment = (2*np.sum(inv*total) - mean.sum()) / trees**2
    return bias, moment-square


def best_scale(mapping, cdf, norm, n, trees, guess):
    """Search numbers of cuts, refining local minima of a logarithmic grid."""
    def loss(m):
        cuts = max(1, round(m*trees))
        b, v = components(mapping, cdf, norm, trees, cuts)
        return b+v/n

    grid = np.geomspace(guess/6, guess*3, 41)
    risks = np.array([loss(m) for m in grid])
    best = (risks.min(), grid[risks.argmin()])
    for i in range(1, len(grid)-1):
        if risks[i] <= min(risks[i-1], risks[i+1]):
            result = minimize_scalar(loss, bounds=(grid[i-1], grid[i+1]), method="bounded",
                                     options={"xatol": 0.2/trees})
            best = min(best, (result.fun, result.x))
    assert grid[0] < best[1] < grid[-1]
    count = round(best[1]*trees)
    return min((loss(j/trees), j/trees) for j in range(max(count-2, 1), count+3))


def check():
    from irregular import risk

    # Compare the sliding-window calculation with direct pair summation.
    for m, trees in [(7, 1), (12, 48)]:
        b, v, _ = risk(m, trees, (0, 2, 0))
        fast = components(sine_map, lambda x: x*x, 4/3, trees, m*trees)
        np.testing.assert_allclose(fast, [b, v*m**5], rtol=0, atol=1e-11)

    # For the continuous ASH ramp formula, test at two arbitrary widths.
    for m in (3, 8):
        b, v = components(lambda t: t, lambda x: x*x, 4/3, 1024, 1024*m)
        s = 1/m
        np.testing.assert_allclose(b, s**3/10, rtol=4e-5)
        np.testing.assert_allclose(v, 2/(3*s)-13/18+2*s*s/3-13*s**3/30, rtol=4e-5)


def sine_map(t):
    return np.sin(pi*t/2)**2


def finite(trees, size):
    print(f"\n{trees} phases, {size} intervals. Risks scaled by n^(4/5).")
    print("target     n        ASH      sine      ODE     vs ASH    vs sine     mean cuts")
    for name, model, k in examples:
        if model is not ramp and k is None:
            continue
        cdf = distribution(model, k)
        norm = quad(lambda x: model(x)[0]**2, 0, 1, epsabs=1e-12)[0]
        Z, phi = coordinate(model, size)
        (sine, _), (plain, _) = baselines(model)
        for n in (10**4, 10**6, 10**8):
            designs = [(lambda t: t, n**(0.25 if model is ramp else 0.2)/plain),
                       (sine_map, n**0.2/sine), (phi, n**0.2*Z)]
            results = [best_scale(mapping, cdf, norm, n, trees, guess)
                       for mapping, guess in designs]
            risk, cuts = np.array(results).T
            ash, fixed, opt = risk*n**0.8
            print(f'{name:6} {n:9}  {ash:.6f} {fixed:.6f} {opt:.6f}  '
                  f'{1-opt/ash:7.3%}   {1-opt/fixed:7.3%}   {cuts.round(3)}', flush=True)


def figure():
    """Optional regeneration of the width figure. The ticks show one half-shift."""
    from pathlib import Path
    import matplotlib.pyplot as plt

    plt.rcParams.update({"svg.fonttype": "none", "svg.hashsalt": "ASH",
                         "font.family": "DejaVu Sans", "font.size": 11,
                         "text.color": "#22334a", "axes.labelcolor": "#22334a",
                         "xtick.color": "#465870", "ytick.color": "#465870"})
    fig, panels = plt.subplots(1, 2, figsize=(10, 3.7), layout="constrained")
    for i, ax in enumerate(panels):
        model = ramp if i == 0 else lambda x: wave(x, 3)
        x, p = solve(model)
        (sine, _), (plain, _) = baselines(model)
        Z, phi = coordinate(model, 4096)
        t = (np.arange(500)+0.5)/500
        y = np.sin(t*pi/2)**2 if i == 0 else t
        width = np.sqrt(12*np.interp(y, x, p)/model(y)[1])
        if i == 0:
            reference = pi*sine*np.sqrt(y*(1-y))
            label, title = "Tuned sine map", "Ramp   f(x) = 2x"
        else:
            reference = plain*np.ones_like(y)
            label, title = "Tuned ordinary ASH", "Uneven slope   f₃"
        ax.plot(y, width, color="#006f76", lw=2.5, label="Optimal profile")
        ax.plot(y, reference, color="#b44c16", ls="--", lw=2.1, label=label)
        cuts = phi(np.arange(0.5, 16*Z)/(16*Z))
        ax.vlines(cuts, 0, 0.05, transform=ax.get_xaxis_transform(), color="#006f76")
        ax.set(xlim=(0, 1), ylim=(0, [1.62, 3.1][i]), xlabel="Location",
               xticks=[0, .25, .5, .75, 1], xticklabels=["0", "0.25", "0.5", "0.75", "1"])
        ax.set_title(title, loc="left", weight="bold", pad=9)
        ax.legend(loc="upper left", frameon=False, handlelength=2.6)
        ax.grid(axis="y", color="#dde4ec", lw=.8)
        ax.spines[:].set_visible(False)
        ax.tick_params(length=0, pad=6)
    panels[0].set_ylabel("Local width × n¹⁄⁵")
    path = Path(__file__).resolve().parents[1] / "notes" / "widths.svg"
    fig.savefig(path, metadata={"Date": None})
    plt.close(fig)
    path.write_text("\n".join(line.rstrip() for line in path.read_text().splitlines()) + "\n")


if __name__ == '__main__':
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--figure", action="store_true", help="regenerate the figure with Matplotlib")
    parser.add_argument("--refine", action="store_true", help="double the shifts and mesh resolution")
    args = parser.parse_args()
    if args.figure:
        figure()
    check()
    for grid_size in (4096, 8192):
        compare(grid_size)
    if args.refine:
        finite(1024, 8192)
    else:
        finite(512, 4096)
