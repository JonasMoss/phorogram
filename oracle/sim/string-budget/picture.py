"""Picture of bins per natural length, for f(x) = 2x. Needs local.txt and sample.txt.
Run: python3 picture.py > /dev/null   (writes ../../notes/bins-per-length.png)"""
import contextlib, io
import numpy as np
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.interpolate import PchipInterpolator
with contextlib.redirect_stdout(io.StringIO()):
    from share import dens, R, E, G
C = .2199                                    # notes/constant-c.md
BLUE, ORANGE, AQUA, INK, GREY, LINE = "#257de0", "#f47230", "#00b894", "#191919", "#666666", "#dddddd"
plt.rcParams.update({"font.size": 12, "text.color": INK, "axes.labelcolor": GREY, "xtick.color": GREY, "ytick.color": GREY,
                     "axes.edgecolor": LINE, "mathtext.fontset": "cm", "font.family": "DejaVu Sans"})
N = 20                                       # natural lengths. For f = 2x the first k of them end at (k/N)^(3/2)
x = (np.arange(200000)+.5)/200000; th = x**(-1/3)
def edges(density, m):                       # m bins with this density, at the quantiles
    c = np.r_[0, np.cumsum(density)]; return np.interp(np.arange(m+1)/m, c/c[-1], np.linspace(0, 1, len(c)))
lo, hi = 1e-4, 10.
for _ in range(60):
    t = (lo*hi)**.5
    if (th*dens(t/(2*x))).mean() > 1.3*th.mean(): lo = t
    else: hi = t
best = edges(th*dens(t/(2*x)), 26); same = edges(th, 26); nat = edges(th, N)
fig = plt.figure(figsize=(9, 13.2), facecolor="white")
L, W = .10, .62
def title(y, a, b): fig.text(.04, y, a, fontsize=15, weight="bold"); fig.text(.04, y-.018, b, fontsize=11.5, color=GREY)
def ruler(ax, y, e, colors, label):
    for k in range(len(e)-1):
        ax.add_patch(plt.Rectangle((e[k]+.0013, y), max(e[k+1]-e[k]-.0026, .0006), .62, color=colors[k], lw=0))
    ax.text(1.025, y+.31, label, va="center", fontsize=11.5)
def strip(rect, n):
    ax = fig.add_axes(rect); ax.set(xlim=(0, 1), ylim=(0, n)); ax.set_yticks([]); ax.set_xticks([])
    for s in ax.spines.values(): s.set_visible(False)
    return ax
# 1
title(.972, "1. Cut the line into natural lengths", "Every band is one, light or dark: the width where bias and noise balance. Here there are 20.")
ax = fig.add_axes([L, .775, W, .155])
for k in range(N): ax.axvspan(nat[k], nat[k+1], color="#e9e9e9" if k % 2 == 0 else "#bdbdbd", lw=0)
ax.plot([0, 1], [0, 2], color=INK, lw=2); ax.set(xlim=(0, 1), ylim=(0, 2.1), xticks=[0, .5, 1], yticks=[0, 1, 2])
ax.text(1.025, 1.95, "density f(x) = 2x", va="center", fontsize=11.5)
for s in ("top", "right"): ax.spines[s].set_visible(False)
# 2
title(.725, "2. r says how many bins you use per natural length", "Bins drawn evenly for clarity. Real best bins are uneven.")
ax = strip([L, .575, W, .11], 4)
ruler(ax, 3.2, nat, ["#e9e9e9" if k % 2 == 0 else "#bdbdbd" for k in range(N)], "20 natural lengths")
for i, r in enumerate((.5, 1, 2)):
    m = int(N*r); ruler(ax, 2.2-i, edges(th, m), [BLUE]*m, f"r = {r:g}:  {m} bins")
# 3
title(.525, "3. Same number of bins, shared in two ways", "Both rows have 26 bins, so r = 1.3 on average. Colour: left half and right half.")
ax = strip([L, .412, W, .08], 2)
cols = lambda e: [BLUE if (a+b)/2 < .5 else ORANGE for a, b in zip(e, e[1:])]
half = lambda e: sum(c == BLUE for c in cols(e)); left = N*(th[x < .5].sum()/th.sum())
for y, e, s in ((1.2, same, "same r everywhere"), (.2, best, "best sharing")):
    k = half(e); ruler(ax, y, e, cols(e), f"{s}:\n{k} left + {26-k} right")
print("bins left", half(same), half(best), "r left, right: best", (half(best)/left).round(2), ((26-half(best))/(N-left)).round(2))
# 4
title(.375, "4. What r buys you", "Loss, in units that make all densities look alike. Lower is better. Curve: simulated values, joined smoothly.")
ax = fig.add_axes([L, .05, .85, .285])
o = np.argsort(R); r, c = np.array(R)[o], C+np.array(E)[o]
z = np.linspace(r[0], 2.2, 400); smooth = lambda z: C+np.exp(PchipInterpolator(np.log(r), np.log(c-C))(np.log(np.minimum(z, r[-1]))))
ax.plot(z, smooth(z), color=BLUE, lw=2); ax.axhline(C, color=GREY, lw=1.5, dashes=(6, 4))
ax.text(2.2, C-.012, "0.22, the floor with unlimited bins", ha="right", va="top", fontsize=11.5, color=GREY)
ax.set(xlim=(0.3, 2.2), ylim=(.1, .92), xlabel="r = bins per natural length", yticks=[.2, .4, .6, .8], xticks=[.5, 1, 1.5, 2])
ax.grid(axis="y", color="#eeeeee", lw=1); ax.set_axisbelow(True)
for s in ("top", "right", "left"): ax.spines[s].set_visible(False)
b = float(smooth(2*G))
ax.annotate("", (2*G, b+.03), (2*G, G-.03), arrowprops=dict(arrowstyle="->", color=GREY, lw=1.5))
ax.text(2*G+.03, .45, "same number of bins,\nbetter places", fontsize=11.5, color=GREY, va="center")
for X, Y, col, s, dx in ((6**(-1/3), (3/4)**(2/3), AQUA, "best bins fixed in advance: 0.83", .04), (2*G, G, ORANGE, "taut string: 0.66", .04),
                         (2*G, b, BLUE, "best bins for the sample: 0.23", .0)):
    ax.plot(X, Y, "o", ms=10, color=col, mec="white", mew=2, zorder=5)
    ax.text(X+dx, Y+(0 if dx else .045), s, va="center", ha="left", fontsize=12) if dx else ax.text(X+.03, Y+.04, s, va="center", fontsize=12)
fig.savefig("../../notes/bins-per-length.png", dpi=170)
