"""Per-law ratios for the primary comparisons, plus equal-law geometric means."""
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap
import numpy as np
import pandas as pd

detail = pd.read_csv('by_law.csv')
overall = pd.read_csv('overall.csv')
names = detail[detail.law <= 16].sort_values('law').name.unique()
labels = ['CV spline\nhistogram', 'Four-pilot\nhistogram', 'CV linear\nspline',
          'Sliding linear\nspline', 'Matched\nbin cap', 'Same pilot\nfree edges']
methods = ['spline', 'pool', 'cv_linear', 'sliding', 'matched', 'free']
ink = '#142e46'
colors = LinearSegmentedColormap.from_list(
    'ratio', ['#08716d', '#a9dcd4', '#f6f8f6', '#f5c0a7', '#aa4123'])
fig, panels = plt.subplots(1, 3, figsize=(16.6, 9.4))
fig.subplots_adjust(left=.134, right=.982, top=.767, bottom=.097, wspace=.065)
fig.text(.018, .946, 'Where does charging for width changes work?',
         color=ink, weight='bold', fontsize=21)
fig.text(.018, .898, 'Each entry divides the pseudo-regular histogram’s mean squared error '
         'integrated over [0, 1] by the column method’s error.   500 samples per cell.',
         fontsize=12, color='#4b6277')
for col, (ax, n) in enumerate(zip(panels, (100, 500, 2000))):
    tab = detail[(detail.law <= 16) & (detail.n == n)]
    values = tab.pivot(index='law', columns='method', values='ratio')[methods].to_numpy()
    means = overall[overall.n == n].set_index('method').loc[methods, 'ratio'].to_numpy()
    values = np.vstack((values, means))
    shades = np.clip(np.log2(values), -1, 1)
    ax.imshow(shades, vmin=-1, vmax=1, cmap=colors, aspect='auto')
    for (i, j), v in np.ndenumerate(values):
        ax.text(j, i, f'{v:.2f}', color='white' if abs(shades[i,j]) > .78 else ink,
                ha='center', va='center', weight='bold' if i == 16 else 'normal',
                fontsize=10 if i < 16 else 11)
    ax.set_xticks(range(6), labels, fontsize=9, color=ink)
    ax.xaxis.tick_top()
    if col == 0:
        ax.set_yticks(range(17), [*names, 'Geometric mean'], fontsize=10, color=ink)
        ax.get_yticklabels()[-1].set_weight('bold')
    else:
        ax.set_yticks([])
    ax.tick_params(length=0, pad=6)
    ax.set_xticks(np.arange(.5, 6), minor=True)
    ax.set_yticks(np.arange(.5, 17), minor=True)
    ax.tick_params(which='minor', length=0)
    ax.grid(which='minor', color='white', linewidth=1.4)
    ax.set_xlim(-.5, 5.5)
    ax.set_ylim(16.5, -.5)
    ax.axhline(15.5, color=ink, linewidth=1.5)
    ax.spines[:].set_visible(False)
    ax.set_title(f'n = {n:,}', color=ink, weight='bold', pad=11, fontsize=15)
fig.text(.134, .04, 'Below 1 favors pseudo-regular', color='#08716d', fontsize=12, weight='bold')
fig.text(.982, .04, 'Above 1 favors the column method', color='#aa4123',
         fontsize=12, weight='bold', ha='right')
fig.savefig('comparison.png', dpi=135)
