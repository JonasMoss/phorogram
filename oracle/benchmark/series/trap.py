"""trap: families that change with n. A member counts at its own n only, and the result is the worst over the family. Card: cards/trap.md"""
from lib import *

GOLD = (5**.5 - 1) / 2
TEN = [n for n in NS if abs(np.log10(n) % 1) < 1e-9]           # 10^2, 10^3, ..., 10^6


def turn(j, m): return int(m * ((j + .5) * GOLD % 1))          # a fixed pattern of the numbers 0, ..., m-1 that never repeats
def pair(n, sign): b = sign * n**-.75; return Density('I', [1, 'lines', dict(x=[0., 1.], left=[1 - b / 2, 1 + b / 2])])


def waves(n, sign, A=4., L=3.5):
    "1 plus tent waves, one up and one down in each block of about L natural lengths, with slope A or -A everywhere. A fixed pattern of signs, or its opposite"
    B = max(1, round(A**(2 / 3) * n**(1 / 3) / L)); h = A / (4 * B); x = np.linspace(0, 1, 4 * B + 1); y = np.ones(4 * B + 1)
    for j in range(B): s = sign * (1 - 2 * turn(j, 2)); y[4 * j + 1] += s * h; y[4 * j + 3] -= s * h
    return Density('I', [1, 'lines', dict(x=[float(v) for v in x], left=[float(v) for v in y])])


def stairs(n, k, L=1.86, width=.04):
    "1/2 + x cut into blocks of about L natural lengths. In each block all of the rise is in one ramp at one of five places. Block j has place k + (pattern) mod 5"
    lo, hi = .5**(2 / 3), 1.5**(2 / 3); B = round(1.5 * (hi - lo) * n**(1 / 3) / L)                 # natural lengths: the integral of f^(-1/3), times n^(1/3)
    f = (lo + (hi - lo) * np.arange(B + 1) / B)**1.5; a = f - .5; x, y = [0.], [float(f[0])]
    for j in range(B):
        d = a[j + 1] - a[j]; r = a[j] + ((k + turn(j, 5)) % 5) / 4 * (1 - width) * d; x += [float(r), float(r + width * d)]; y += [float(f[j]), float(f[j + 1])]
    x = [0. if v < 1e-12 else 1. if v > 1 - 1e-12 else v for v in x + [1.]]; y += [float(f[-1])]
    keep = [i for i in range(len(x)) if i == 0 or x[i] > x[i - 1] + 1e-12]; return Density('I', [1, 'lines', dict(x=[x[i] for i in keep], left=[y[i] for i in keep])])


def rows():
    for n in NS:
        for s, c in ((1, 'up'), (-1, 'down')): yield row(f'trap-pair-n{np.log10(n):g}-{c}', 'pair', f'n=1e{np.log10(n):g} {c}', pair(n, s), 'one of two slopes that nobody can tell apart at this n', special=True)
    for n in NS:
        for s, c in ((1, 'up'), (-1, 'down')): yield row(f'trap-waves-n{np.log10(n):g}-{c}', 'waves', f'n=1e{np.log10(n):g} {c}', waves(n, s), 'waves of slope 4 whose signs are hard to see at this n, but decide where the cuts should be', special=True)
    for n in TEN[1:]:
        for k in range(5): yield row(f'trap-stairs-n{np.log10(n):g}-{k}', 'stairs', f'n=1e{np.log10(n):g} place {k}', stairs(n, k), 'close to 1/2 + x, but all of the rise is in steep ramps whose places are hard to see at this n', special=True)
