"""Summarize fixed-catalogue paired Monte Carlo errors and complexity."""
import numpy as np
import pandas as pd

METHODS = ['runs', 'free', 'compact', 'matched', 'spline', 'spline_runs',
           'pool', 'budget', 'cv_linear', 'sliding', 'quarter', 'regular']


def summarize(data, names, reps):
    assert set(data.method) == set(METHODS)
    assert set(data.n) == {100, 500, 2000}
    assert set(data.draw) == set(range(1, reps+1))
    assert set(data.law) == set(range(1, 21)) and len(names) == 20
    assert len(data) == 20*3*reps*len(METHODS)
    hist = data[~data.method.isin(['sliding', 'cv_linear'])]
    assert (hist.bins >= hist.runs).all() and (hist.runs >= 1).all()
    assert (data.ise >= 0).all()
    keys = ['n', 'law', 'draw']
    y = data.pivot(index=keys, columns='method', values='ise')[METHODS]
    assert np.isfinite(y).all().all()
    b = hist.pivot(index=keys, columns='method', values='bins')
    r = hist.pivot(index=keys, columns='method', values='runs')
    assert (b.matched <= r.runs).all() and (r.compact <= r.runs).all()
    assert (r.regular == 1).all()
    assert (b.budget <= np.cbrt(b.index.get_level_values('n'))).all()
    # Influence on log(mean ISE of runs / mean ISE of comparator).
    # Differences before variances preserve pairing within a draw.
    group = ['n', 'law']
    mean = y.groupby(group).mean()
    z = y/y.groupby(group).transform('mean')
    paired = z.rsub(z.runs, axis=0)
    variance = paired.groupby(group).var()/reps
    ratios = mean.rdiv(mean.runs, axis=0)
    per = pd.concat([a.stack(future_stack=True).rename(k) for k, a in
                     [('mise', mean), ('mcse', y.groupby(group).sem()),
                      ('bins', b.groupby(group).mean()), ('runs', r.groupby(group).mean()),
                      ('ratio', ratios), ('log_ratio_se', np.sqrt(variance))]], axis=1)
    per = per.reset_index()
    per['name'] = per.law.map(dict(enumerate(names, 1)))
    lines = []
    for n in (100, 500, 2000):
        for method in METHODS:
            a = per[(per.n == n) & (per.law <= 16) & (per.method == method)]
            assert len(a) == 16 and np.isfinite(a.ratio).all()
            geo = np.exp(np.log(a.ratio).mean())
            err = 1.96*np.linalg.norm(a.log_ratio_se)/16
            lines.append(dict(n=n, method=method, mean_mise=a.mise.mean(),
                              bins=a.bins.mean(), runs=a.runs.mean(), ratio=geo,
                              lower=geo*np.exp(-err), upper=geo*np.exp(err),
                              wins=(a.ratio < 1).sum(), worst=a.ratio.max(),
                              worst_law=a.loc[a.ratio.idxmax(), 'name']))
    return per, pd.DataFrame(lines)


if __name__ == '__main__':
    from pathlib import Path
    per, overall = summarize(pd.read_csv('draws.csv.gz'),
                             Path('laws.txt').read_text().splitlines(), 500)
    per.to_csv('by_law.csv', index=False, float_format='%.8g')
    overall.to_csv('overall.csv', index=False, float_format='%.8g')
    print(overall.round(4).to_string(index=False))
