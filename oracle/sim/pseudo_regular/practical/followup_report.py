"""Summaries with paired delta-method intervals for the new samples."""
import numpy as np
import pandas as pd


def analyze(data):
    assert len(data) == 20*3*200
    assert data.groupby(['n', 'law']).draw.nunique().eq(200).all()
    assert (data.bins >= data.runs).all()
    means = data.groupby(['n', 'law']).mean().drop(columns='draw')
    print('Mean ISE and complexity for each target')
    print(means.round(5).to_string())
    lines = []
    for n, part in data[data.law <= 16].groupby('n'):
        y = part.set_index(['law', 'draw']).loc[:, 'extended':]
        m = y.groupby('law').mean()
        assert len(m) == 16 and (m > 0).all().all()
        z = y/y.groupby('law').transform('mean')
        for method in m:
            ratios = m.extended/m[method]
            v = (z.extended-z[method]).groupby('law').var().sum()
            delta = 1.96*np.sqrt(v/200)/16
            geo = np.exp(np.log(ratios).mean())
            lines.append(dict(n=n, method=method, mean_mise=m[method].mean(),
                              ratio=geo, lower=geo*np.exp(-delta), upper=geo*np.exp(delta),
                              wins=(ratios < 1).sum(), worst=ratios.max(),
                              worst_law=ratios.idxmax()))
    return pd.DataFrame(lines)


if __name__ == '__main__':
    data = pd.read_csv('followup.csv.gz')
    summary = analyze(data)
    print(data[data.law <= 16].groupby('n')[['bins', 'runs']].mean())
    print(summary.round(5).to_string(index=False))
    summary.to_csv('followup_summary.csv', index=False, float_format='%.8g')
