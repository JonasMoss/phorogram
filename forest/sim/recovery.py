"""Paired MISE experiment for estimated widths. See forest/notes/forests.md."""
import argparse
import csv
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from time import perf_counter

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import ndtr

import widths
from learn import SHIFTS, X, Menu, edges, estimate, identity, select, sine_map


NAMES = ['ramp', 'cos', 'f3', 'f10', 'beta', 'sigmoid', 'offgrid', 'mixture']


def sigmoid():
    # A monotone transition outside both pilot bases.
    loc, k, amp = 0.43, 10., 0.65

    def primitive(x):
        return (np.log(np.cosh(k*(x-loc)))-np.log(np.cosh(k*loc)))/k

    slope = 1 - amp*primitive(1)

    def model(x):
        t = np.tanh(k*(x-loc))
        d = amp*k*(1-t*t)
        return slope+amp*t, d, -2*k*t*d

    return model, lambda x: slope*x + amp*primitive(x)


def mixture():
    """A pair of truncated normals with different heights and widths."""
    parts = [(.4, .28, .065), (.6, .71, .12)]
    pieces = [(w/(ndtr((1-m)/s)-ndtr(-m/s)), m, s) for w, m, s in parts]

    def model(x):
        f = d = dd = 0.
        for w, m, s in pieces:
            t = (x-m)/s
            g = w*np.exp(-t*t/2)/(s*np.sqrt(2*np.pi))
            f = f+g
            d = d-t*g/s
            dd = dd+(t*t-1)*g/s**2
        return f, d, dd

    def cdf(x):
        return sum(w*(ndtr((x-m)/s)-ndtr(-m/s)) for w, m, s in pieces)
    return model, cdf


def target(name):
    if name == 'mixture':
        return mixture()
    if name == 'ramp':
        return widths.ramp, lambda x: x*x
    if name == 'beta':
        return widths.beta, lambda x: x*x*(3-2*x)
    if name == 'sigmoid':
        return sigmoid()
    if name == 'offgrid':
        # Noninteger ripple frequency, recentered to integrate to one.
        freq = 4.7
        primitive = widths.distribution(None, freq)
        offset = 1-primitive(1.)
        def smooth(x):
            f, d, dd = widths.wave(x, freq)
            return f+offset, d, dd
        return smooth, lambda x: primitive(x) + offset*x
    k = {'cos': 0, 'f3': 3, 'f10': 10}[name]
    model = lambda x: widths.wave(x, k)
    return model, widths.distribution(model, k)


def known_profile(model):
    # Locate the isolated turning points of the simulation targets.
    grid = np.linspace(0, 1, 1025)
    d = model(grid)[1]
    idx = np.flatnonzero(d[:-1]*d[1:] < 0)
    turns = [brentq(lambda x: model(x)[1], grid[i], grid[i+1]) for i in idx]
    turns.extend(grid[1:-1][d[1:-1] == 0])
    return widths.coordinate(model, 4096, sorted(turns))


def references(model, cdf, norm, n):
    """Optimize expected loss once, before drawing any observations."""
    _, phi = known_profile(model)
    refs = {}
    for name, mapping, guess in [('A', identity, 2*n**.2), ('O', phi, 2*n**.2)]:
        risk, scale = widths.best_scale(mapping, cdf, norm, n, SHIFTS, guess)
        refs[name] = (risk*n**.8, edges(mapping, round(scale*SHIFTS)))
    return refs


def experiment(job):
    name, n, reps, seed = job
    start = perf_counter()
    model, cdf = target(name)
    norm = quad(lambda x: model(x)[0]**2, 0, 1)[0]
    menu = Menu(n)
    refs = references(model, cdf, norm, n)
    A, O = refs['A'][0], refs['O'][0]
    pilot_probs = cdf(X)
    fixed = {k: (x, cdf(x)) for k, (_, x) in refs.items()}
    library = []
    for mapping in [identity, sine_map]:
        for cuts in menu.cuts:
            x = edges(mapping, cuts)
            library.append((x, cdf(x)))

    rng = np.random.default_rng(seed)
    rows = []
    for _ in range(reps):
        # Normalized exponential spacings give the sorted uniforms. Searching
        # for F(x) gives precisely the rank of x for the same sample in every fit.
        u = rng.standard_exponential(n+1)
        np.cumsum(u, out=u)
        u /= u[-1]
        u = u[:-1]
        counts = np.diff(np.searchsorted(u, pilot_probs))
        designs, diagnostics = select(counts, menu)
        risk = {}
        for key, (x, F) in fixed.items():
            h, _ = estimate(x, np.searchsorted(u, F))
            risk[key] = norm + np.sum(h*(h*np.diff(x)-2*np.diff(F)))
        for key, x in designs.items():
            F = cdf(x)
            h, _ = estimate(x, np.searchsorted(u, F))
            risk[key] = norm + np.sum(h*(h*np.diff(x)-2*np.diff(F)))
        scores = []
        losses = []
        for x, F in library:
            h, cv = estimate(x, np.searchsorted(u, F))
            scores.append(cv)
            losses.append(norm + np.sum(h*(h*np.diff(x)-2*np.diff(F))))
        risk['cv'] = losses[np.argmin(scores[:len(menu.cuts)])]
        risk['cv_both'] = losses[np.argmin(scores)]
        loss = {key: val*n**.8 for key, val in risk.items()}
        loss.update(diagnostics)
        for key in ('ash', 'ode'):
            cuts = len(designs[key])-2
            loss['end_'+key] = cuts in (menu.cuts[0], menu.cuts[-1])
            loss['m_'+key] = cuts/SHIFTS
        rows.append(loss)
    values = {k: np.array([row[k] for row in rows]) for k in rows[0]}
    def se(x):
        return x.std(ddof=1)/np.sqrt(reps)
    diag = {key: val.mean() for key, val in values.items() if key not in risk}
    for key, (_, x) in refs.items():
        diag['m_'+key] = (len(x)-2)/SHIFTS
    summary = []
    for method in risk:
        x = values[method]
        excess = x-values['O']
        paired = values['ash']-x
        gain = paired.mean()/values['ash'].mean()
        summary.append(dict(target=name, n=n, reps=reps, seed=seed, method=method,
                            mean=x.mean(), se=se(x), A=A, O=O,
                            excess=excess.mean(), se_excess=se(excess),
                            recovery=1-excess.mean()/(A-O), se_recovery=se(excess)/(A-O),
                            gain=gain, se_gain=se(paired-gain*values['ash'])/values['ash'].mean(),
                            **{k: v if method == 'guard' else '' for k, v in diag.items()}))
    guard = next(s for s in summary if s['method'] == 'guard')
    print(f'{name:7} {n:7d} {perf_counter()-start:5.1f}s  A={A:.3f} O={O:.3f}  '+
          ' '.join(f"{s['method']}={s['mean']:.3f}" for s in summary)+
          f"  recovered={guard['recovery']:.1%}", flush=True)
    return summary


def check():
    """Compare the fast paths with direct fits, including ties and partial bins."""
    from learn import fit, Pilot
    close = np.testing.assert_allclose
    for trees, cuts in [(5, 17), (5, 3), (1, 4)]:
        x = edges(sine_map, cuts)
        data = np.array([0., .11, .35, x[2], x[2], .95, 1.])
        rank = np.r_[np.searchsorted(np.sort(data), x[:-1]), len(data)]
        height, score = estimate(x, rank, trees)

        def direct(sample, points):
            total = 0.
            for j in range(trees):
                knots = np.r_[0., x[1+j:-1:trees], 1.]
                h = np.histogram(sample, knots, density=True)[0]
                total = total + h[np.searchsorted(knots[1:-1], points, side='right')]
            return total/trees

        truth = direct(data, (x[1:]+x[:-1])/2)
        held = [direct(np.delete(data, i), point) for i, point in enumerate(data)]
        close(height, truth)
        close(score, truth**2 @ np.diff(x) - 2*np.mean(held))

    # Independent, one-scale-at-a-time check of the vectorized plug-in score.
    n = 2000
    menu = Menu(n)
    pilot = Pilot(widths.beta(X)[0], 'leg')
    for phi in (identity, sine_map, pilot.mapping()):
        cost, selected = menu.choose(pilot, phi)
        avg = np.interp(phi((np.arange(256)+.5)/256), X, pilot.f).mean()
        costs = []
        for k in menu.cuts:
            x = edges(phi, k)
            F = pilot.cdf(x)
            h, _ = estimate(x, n*F)
            bias = np.sum(h*(h*np.diff(x)-2*np.diff(F)))
            costs.append(bias + 2*avg*k/(3*n*SHIFTS))
        close(cost, min(costs), atol=1e-10, rtol=0)
        close(selected, edges(phi, menu.cuts[np.argmin(costs)]))

    # Inverse sampling and the rank shortcut must give identical fits.
    rng = np.random.default_rng(126)
    u = np.sort(rng.uniform(size=n))
    plans, _ = select(np.diff(np.searchsorted(u, X**2)), menu)
    for method, x in plans.items():
        union, h = fit(np.sqrt(u), method)
        close(x, union)
        close(h, estimate(x, np.searchsorted(u, x*x))[0])
    for method in [*plans, 'cv', 'cv_both']:
        for sample in (np.full(250, .5), [0., 1.], np.linspace(0, 1, 513)):
            union, h = fit(sample, method)
            assert np.all(h >= 0) and np.all(np.diff(union) > 0)
            close(h @ np.diff(union), 1.)

    for name in NAMES:
        model, cdf = target(name)
        close(cdf(np.array([0., 1.])), [0., 1.], atol=1e-13)
        assert np.all(model(X)[0] >= 0)
        for a, b in zip(X[::64], X[64::64]):
            close(quad(lambda x: model(x)[0], a, b)[0], cdf(b)-cdf(a), atol=1e-12)
    print('Checks passed.')


def figure():
    """Redraw the comparison from the paired summaries, without rerunning fits."""
    import matplotlib.pyplot as plt
    from matplotlib.ticker import PercentFormatter

    home = Path(__file__).resolve().parent
    with (home / 'recovery.csv').open() as f:
        rows = {(r['target'], int(r['n'])): r for r in csv.DictReader(f) if r['method'] == 'guard'}
    labels = {'ramp': 'Ramp', 'beta': 'Beta(2, 2)', 'cos': 'Cosine', 'f3': 'Ripple 3',
              'f10': 'Ripple 10', 'offgrid': 'Ripple 4.7', 'sigmoid': 'Sigmoid',
              'mixture': 'Two peaks'}
    plt.rcParams.update({'svg.fonttype': 'none', 'svg.hashsalt': 'recovery',
                         'font.family': 'DejaVu Sans', 'font.size': 11,
                         'text.color': '#192f47', 'xtick.color': '#415970',
                         'ytick.color': '#192f47'})
    fig, axes = plt.subplots(1, 2, figsize=(11, 5.65), sharey=True)
    fig.subplots_adjust(top=.83, bottom=.09, left=.145, right=.98, wspace=.14)
    y = np.arange(len(labels))
    for ax, key, title, ticks, limits in [
            (axes[0], 'recovery', 'Share of the oracle gain recovered',
             [-75, -50, -25, 0, 25, 50, 75, 100], (-90, 107)),
            (axes[1], 'gain', 'Risk saved vs data-tuned ASH',
             [0, 10, 20, 30, 40, 50, 60], (-5, 61))]:
        ax.set_title(title, loc='left', weight='bold', fontsize=13, pad=10)
        ax.set(xlim=limits, xticks=ticks, ylim=(len(y)-.5, -.5), yticks=y,
               yticklabels=list(labels.values()))
        ax.xaxis.set_major_formatter(PercentFormatter(100, decimals=0))
        ax.tick_params(length=0, pad=7)
        ax.spines[:].set_visible(False)
        for j in y[::2]:
            ax.axhspan(j-.5, j+.5, color='#f1f5f9', zorder=0)
        ax.grid(axis='x', color='#d7dfe9', lw=.75)
        ax.axvline(0, color='#718396', lw=1.1)
        for n, offset, color, marker in [(10_000, -.23, '#b54914', 'o'),
                                         (100_000, 0, '#5063aa', 's'),
                                         (1_000_000, .23, '#00766d', 'D')]:
            v = [100*float(rows[k, n][key]) for k in labels]
            e = [196*float(rows[k, n]['se_'+key]) for k in labels]
            if any(a-b < limits[0] or a+b > limits[1] for a, b in zip(v, e)):
                raise ValueError('Widen plot limits for this run')
            ax.errorbar(v, y+offset, xerr=e, fmt=marker, color=color, ms=5,
                        capsize=2.1, lw=1.2, label=f'n = {n:,}')
    fig.legend(*axes[0].get_legend_handles_labels(), loc='upper left', ncol=3,
               frameon=False, bbox_to_anchor=(.12, 1), handletextpad=.1, columnspacing=1.2)
    fig.text(.975, .952, 'Bars show ±1.96 Monte Carlo SE', ha='right', color='#415970')
    path = home.parent / 'notes' / 'recovery.svg'
    fig.savefig(path, metadata={'Date': None})
    plt.close(fig)
    path.write_text('\n'.join(line.rstrip() for line in path.read_text().splitlines())+'\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--reps', type=int, default=768)
    parser.add_argument('--seed', type=int, default=470211)
    parser.add_argument('--jobs', type=int, default=4)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--check', action='store_true', help='test the calculations and exit')
    parser.add_argument('--figure', action='store_true', help='redraw from recovery.csv and exit')
    args = parser.parse_args()
    if args.figure:
        figure()
        raise SystemExit
    if args.check:
        check()
        raise SystemExit
    if args.reps < 2:
        parser.error('at least two repetitions are needed to estimate uncertainty')
    jobs = [(name, n, args.reps, args.seed+10*i+j)
            for j, n in enumerate([1_000_000, 100_000, 10_000])
            for i, name in enumerate(NAMES)]
    with ProcessPoolExecutor(args.jobs) as pool:
        results = list(pool.map(experiment, jobs))
    if args.output:
        with args.output.open('w', newline='') as f:
            writer = csv.DictWriter(f, fieldnames=results[0][0].keys(), lineterminator='\n')
            writer.writeheader()
            for rows in results:
                writer.writerows(rows)
