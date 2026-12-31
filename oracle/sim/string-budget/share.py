"""Last table of section 6 of ../../notes/string-budget.md: bins shared among regions as by the string, or in the best way.
Needs local.txt and sample.txt. Run: python3 share.py > share.txt"""
import contextlib, io
import numpy as np
with contextlib.redirect_stdout(io.StringIO()):
    from report import G, R, E, prices
s, r = np.array(prices), R
def dens(t):                      # P'(t), the bins per unit at the price t. Outside the table: the powers -1/6 and -1/3
    t = np.asarray(t, float)
    return np.where(t < s[0], r[0] * (t / s[0]) ** (-1 / 6), np.where(t > s[-1], r[-1] * (t / s[-1]) ** (-1 / 3),
                    np.exp(np.interp(np.log(t), np.log(s), np.log(r)))))
grid = np.exp(np.linspace(np.log(1e-5), np.log(1e4), 40001)); d = dens(grid)
cum = np.concatenate([[0], np.cumsum(-(grid[1:] + grid[:-1]) / 2 * np.diff(d))])   # E(r) - C = - integral of s dr
exc = lambda t: np.interp(np.log(t), np.log(grid), cum)
t0 = np.exp(np.interp(-2 * G, -d, np.log(grid)))
print('excess at the density of the string: %.4f here, %.4f from the paths' % (exc(t0), np.interp(-2 * G, -r, E)))
x = (np.arange(20000) + .5) / 20000
for name, f, g in (('1/2+x', .5 + x, 1 + 0 * x), ('2x', 2 * x, 2 + 0 * x), ('3x^2', 3 * x * x, 6 * x)):
    th, w = (g * g / f) ** (1 / 3), (g * f) ** (2 / 3); lo, hi = 1e-4, 10.
    for _ in range(60):
        t = (lo * hi) ** .5
        if (th * dens(t / f)).mean() > 2 * G * th.mean(): lo = t
        else: hi = t
    m = th * dens(t / f)
    print('%-6s t %.4f  excess/J %.4f  bins in [0,1/2]: string %.3f best %.3f' % (
        name, t, (w * exc(t / f)).mean() / w.mean(), th[x < .5].sum() / th.sum(), m[x < .5].sum() / m.sum()))
