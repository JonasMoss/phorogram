"""The two figures of README.md, from results/. By an AI agent.    python3 figure.py      writes table.svg (problems by rules) and factors.svg (one series of each problem)"""
import csv, re
import matplotlib; matplotlib.use('svg')
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.colors import LinearSegmentedColormap
import advice, bench
from lib import HERE, NAMES
plt.rcParams.update({'svg.hashsalt': '1', 'svg.fonttype': 'none', 'font.family': ['Helvetica', 'Arial', 'DejaVu Sans', 'sans-serif'], 'font.size': 9, 'text.color': '#191919', 'axes.edgecolor': '#cccccc', 'xtick.color': '#666666', 'ytick.color': '#666666', 'axes.labelcolor': '#666666'})
ORDER = [18, 17, 13, 12, 16, 7, 6, 9, 8, 14, 15, 2, 3, 4, 1, 5, 11, 10, 19, 20, 101, 102]; GAPS = (18, 20)          # averages and references apart
SHORT = {1: 'Freedman, Diaconis', 2: 'cross-validation', 3: 'AIC', 4: 'Birgé, Rozenholc', 5: 'spline picks number', 6: 'RMG, free', 7: 'RMG, equal or free', 8: 'Bayesian blocks', 9: 'random irregular', 10: 'least width, AIC', 11: 'least width, spline',
         12: 'taut string, fixed', 13: 'taut string, pmden', 14: 'CART, pruned', 15: 'CART, stopped', 16: 'dyadic tree', 17: 'smooth pilot', 18: 'average of trees', 19: 'shifted histogram', 20: 'learned forest', 101: 'best partition', 102: 'best equal bins'}
CMAP = LinearSegmentedColormap.from_list('q', ['#184f95', '#6ea8ea', '#efefef', '#ee8a8a', '#a32223'])
num = lambda q: f'{q:.2f}' if q < 9.95 else f'{q:.0f}' if q < 999.5 else f'{q / 1000:.0f}k' if q > 9999 else f'{q / 1000:.1f}k'


def table(T):
    P = sorted({p for p, _ in T}, key=lambda p: T[p, 10**5][0][18]); xs = [i + .5 * sum(i >= g for g in GAPS) for i in range(len(ORDER))]
    fig, axes = plt.subplots(3, 1, figsize=(13, 17.5), gridspec_kw=dict(hspace=.06)); lim = np.log(16)
    for ax, n in zip(axes, advice.NS):
        for i, p in enumerate(P):
            for x, r in zip(xs, ORDER):
                q = T[p, n][0][r]; c = CMAP((np.clip(np.log(q), -lim, lim) + lim) / (2 * lim)); ax.add_patch(plt.Rectangle((x + .02, i + .03), .96, .94, color=c, lw=0))
                ax.text(x + .5, i + .5, num(q), ha='center', va='center', fontsize=7.5, color='#ffffff' if abs(np.log(q)) > 2.1 or np.log(q) < -1.5 else '#191919')
        ax.set(xlim=(0, xs[-1] + 1), ylim=(len(P), 0), yticks=np.arange(len(P)) + .5, yticklabels=P, xticks=[]); ax.tick_params(length=0); [s.set_visible(False) for s in ax.spines.values()]
        ax.text(-.155, .5, f'$n=10^{{{len(str(n)) - 1}}}$', transform=ax.transAxes, rotation=90, va='center', fontsize=12)
    axes[0].xaxis.tick_top(); axes[0].set_xticks([x + .5 for x in xs], [SHORT[r] for r in ORDER], rotation=45, ha='left'); axes[0].tick_params(length=0)
    for a, b, s in ((0, 18, 'rules that give one histogram'), (18, 20, 'averages'), (20, 22, 'know $f$')): axes[2].text((xs[a] + xs[b - 1] + 1) / 2, len(P) + .6, s, ha='center', color='#666666')
    fig.savefig(HERE + '/table.svg', bbox_inches='tight', metadata={'Date': None}); plt.close(fig)


PICK = [('onset', 'ramp', 'natural lengths, $s_n$ at $n=10^3$'), ('equal-choice', 'u, round peak', 'evenness $u$'), ('equal-vs-free', 'bump', 'price of equal widths, $F$'), ('few-cuts', 'bumps', 'gap between the two best minima, $z$'), ('first-cut', 'bump', 'gain of the first cut, $r$'), ('flat', 'rise', 'flat mass, $q$'),
        ('hidden', 'pair', 'width of the ripple, $w$'), ('jumps', 'on a line', 'number of jumps'), ('modes', 'equal', 'number of modes'), ('poles', 'end', r'order of the pole, $\beta$'), ('roughness', 'cusp', 'regularity, $p^*$'), ('stationary', 'peak', 'order of the peak, $m$'),
        ('turns', 'wave', 'turns'), ('waves', 'in step', 'waves'), ('domain', 'wave, known', r'height at the ends, $f/\int f^2$'), ('tails', 'half-line', 'tail, from light to heavy')]


def factors(Q, n=10**5):
    show = {18: ('#257de0', '-', 'o'), 17: ('#f47230', '--', 's'), 2: ('#00b894', ':', '^')}; fig, axes = plt.subplots(4, 4, figsize=(13, 11.5), gridspec_kw=dict(hspace=.5, wspace=.22))
    for ax, (p, s, label) in zip(axes.flat, PICK):
        rows = [r for r in bench.select(p, role='series', series=s) if (r['id'], n) in Q]; x = np.arange(len(rows)); assert rows, (p, s)
        for k in range(1, 19): ax.plot(x, [Q[r['id'], n][k] for r in rows], color='#d5d5d5', lw=.8, zorder=1)
        for k, (c, l, m) in show.items(): ax.plot(x, [Q[r['id'], n][k] for r in rows], l, color=c, lw=2, marker=m, ms=5, zorder=3, label=SHORT[k])
        ax.plot(x, [Q[r['id'], n][101] for r in rows], color='#191919', lw=1, zorder=2, label='best partition, knows $f$'); ax.axhline(1, color='#666666', lw=.7, zorder=0)
        ax.set_yscale('log'); ax.set_ylim(.2, 3000 if p == 'tails' else 100); ax.set_xticks(x, [r['value'] for r in rows], fontsize=7.5); ax.set_title(f'{p}: {s}', fontsize=9.5, loc='left'); ax.set_xlabel(label, fontsize=8.5); ax.grid(axis='y', color='#eeeeee', lw=.6); [ax.spines[a].set_visible(False) for a in ('top', 'right')]
    for ax in axes[:, 0]: ax.set_ylabel('$Q$')
    h, l = axes[0, 0].get_legend_handles_labels(); h.append(plt.Line2D([], [], color='#d5d5d5', lw=.8)); l.append('the other rules 1 to 16'); fig.legend(h, l, loc='upper center', ncol=5, frameon=False, bbox_to_anchor=(.5, .94)); fig.savefig(HERE + '/factors.svg', bbox_inches='tight', metadata={'Date': None}); plt.close(fig)


if __name__ == '__main__': Q = advice.load(['1a', '1b', '1c', '2a', '2b', '2c']); table(advice.problems(Q)); factors(Q)
