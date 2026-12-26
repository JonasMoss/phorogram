"""The first draw of the spike-on-a-hill example. Pass run.sh's temporary directory."""
import sys
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np
from scipy.stats import norm

from benchmark import evaluate, loss

root = Path(sys.argv[1])
n, g = 500, 480
row = np.fromfile(root/'samples7_500', count=2+n+g+138)[2:]
x, s, small, r = np.split(row, [n, n+g+1, n+g+130])
paths, _ = evaluate(x, g, s, small, r, True)
law = np.fromfile(root/'law7')
truth = np.interp(np.arange(g+1)/g, *np.split(law[1:], 2))
u = np.linspace(0, 1, 1601)
density = (.85*norm.pdf(u, .6, .2)+.15*norm.pdf(u, .2, .015))
density /= (.85*(norm.cdf(1, .6, .2)-norm.cdf(0, .6, .2))
            + .15*(norm.cdf(1, .2, .015)-norm.cdf(0, .2, .015)))

ink = '#162a41'
fig, axes = plt.subplots(2, 1, figsize=(10, 6.5), sharex=True, sharey=True)
fig.subplots_adjust(left=.07, bottom=.11, right=.968, top=.81, hspace=.38)
fig.text(.07, .93, 'What can you do with 22 runs?', color=ink, fontsize=21, weight='bold')
fig.text(.07, .88, 'Same 500 observations and same pilot  ·  Spike on a hill, first draw',
         color='#4b6277', fontsize=12)
for ax, name in zip(axes, ['runs', 'matched']):
    m, ix = paths[name]
    h = np.diff(m[ix])*g/np.diff(ix)
    widths = np.diff(ix)/g
    edges = ix/g
    starts = np.r_[True, np.diff(np.diff(ix)) != 0]
    if name == 'runs':
        colors = np.where(starts.cumsum() % 2, '#147e82', '#73c6bb')
        title = f'{starts.sum()} runs  ·  {len(h)} empirical bins'
    else:
        colors = '#9aacbf'
        title = f'{len(h)} individual bins'
    ax.bar(edges[:-1], h, width=widths, align='edge', color=colors,
           edgecolor='white', linewidth=.6, zorder=2)
    ax.plot(u, density, color='#bb4324', lw=2.1, zorder=3)
    ax.set_title(title, fontsize=13, weight='bold', loc='left', color=ink, pad=8)
    ax.set_title(f'ISE  {law[0]+loss(ix, m, truth):.4f}', loc='right', color=ink, pad=8)
    ax.spines[:].set_visible(False)
    ax.grid(axis='y', color='#e5e9ec', zorder=0)
    ax.tick_params(length=0, colors='#50637b', pad=5)
    ax.set(xlim=(0, 1), ylim=(0, 4.9), yticks=[0, 1, 2, 3, 4])
    ax.set_ylabel('Density', color=ink)
fig.text(.07, .018, 'Teal shades alternate at width changes.', color='#147e82', fontsize=11)
fig.text(.968, .018, 'Red curve shows the true density.', color='#bb4324', ha='right', fontsize=11)
fig.savefig('example.png', dpi=165)
