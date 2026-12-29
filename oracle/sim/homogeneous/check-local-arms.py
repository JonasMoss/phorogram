"""Probabilities and score comparisons for a movable dip, d = 19/10."""
from argparse import ArgumentParser
from bisect import bisect_right
from functools import lru_cache
from math import isqrt
from pathlib import Path
from runpy import run_path
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

HERE = Path(__file__).resolve().parent
kernel = run_path(str(HERE / "check-local-sharing.py"))
S, decay, free, forward, backward = (
    kernel[key] for key in ("S", "decay", "free", "forward", "backward"))

# All times and heights are in thousandths. On each side the two walls
# apply from the indicated time to the next. J is a separate cap at 1.
SHIFT = 160


def walls(j):
    assert 4 <= j <= 16
    h = j-7
    return 2280+15*h, [
        (0, 0, 4000), (220, 590+15*h, 4000), (410, 800+35*h, 4000),
        (500, 1030+45*h, 4000), (625, 1260+45*h, 4000),
        (750, 1440+55*h, 4000), (875, 1550+55*h, 4000),
        (1000, 1570+55*h, 4000), (1250, 1500+65*h, 3600+30*h),
        (1500, 1420+70*h, 3450+30*h), (1750, 1200+80*h, 3400+30*h),
        (2000, 1050+100*h, 3630+30*h), (2250, 700+100*h, 3850+30*h),
        (2500, 300, 4000+30*h)]


def entrance(t, width, cell):
    a, b = cell
    assert 0 <= a < b <= width and width**2 >= 1000*t
    tau = 1000*t
    first = min(y*free(tau, y) for y in cell)
    u = 2*width-b
    upper = isqrt(S*S*10**6//(6283184*tau))+1
    loss = (u*upper*decay(u*u, 2*tau)[1]+S-1)//S
    return 2*(b-a)*max(0, first-loss)//t


@lru_cache(None)
def correction(x, width):
    assert x > width > 0
    return S-(width*width*S+6*(x*x-width*width)-1)//(6*(x*x-width*width))


def geometric(tau, lo, hi):
    """Lower geometric mean of the killed density on a rectangle, times width."""
    width = hi-lo

    @lru_cache(None)
    def half(x, y, a, b):
        u = decay(2*x*y, tau)[1]
        v = S-decay((2*x+a)*(2*y+b), 2*tau)[1]
        return u, v*correction(2*x+a, a)*correction(2*y+b, b)//S**2

    def weight(x, y):
        a, b = x[1]-x[0], y[1]-y[0]
        q, r = x[0]-lo, y[0]-lo
        if min(q, r, width-q-a, width-r-b) <= 0:
            return 0
        # The union bound is at least the product of the two
        # one-wall factors times the worst ratio over the cell.
        low, first = half(q, r, a, b)
        high, last = half(width-q-a, width-r-b, a, b)
        if low+high >= S:
            return 0
        factor = (S-low-high)*first*last//((S-low)*(S-high))
        center = 2*free(4*tau, abs(sum(x)-sum(y)))
        return b*center*factor*(24*tau-a*a-b*b)//(24*tau*S)

    return weight


def sides(j, step=25):
    cap, band = walls(j)
    ends = band+[(3000, 0, 6000)]
    cells, moves = {}, {}
    for (t, lo, hi), (u, a, b) in zip(band, ends[1:]):
        left, right = max(lo, a), min(hi, b, cap if u == 1000 else 6000)
        assert left < right
        cells[u] = [(y, min(right, y+step)) for y in range(left, right, step)]
        moves[t] = u, geometric(1000*(u-t), lo, hi)
    t, lo, hi = band[0]
    assert t == lo == 0
    t = moves[0][0]
    before = [entrance(t, hi, x) for x in cells[t]]
    while t < 500:
        u, trans = moves[t]
        before = forward(cells[t], before, cells[u], trans)
        t = u
    after = [S]*len(cells[3000])
    for t in sorted(moves, reverse=True):
        if t < 1500:
            break
        u, trans = moves[t]
        after = backward(cells[t], cells[u], after, trans)

    # Keep the half-unit cells separate until the third observation.
    z = cells[500]
    rows = [[p if k == i else 0 for k, p in enumerate(before)] for i in range(len(z))]
    t = 500
    while t < 1500:
        u, trans = moves[t]
        decay.cache_clear()
        columns = [[trans(x, y) for x in cells[t]] for y in cells[u]]
        rows = [[sum(p*q for p, q in zip(row, col))//S for col in columns] for row in rows]
        t = u
    for cell, row in zip(z, rows):
        order = sorted((distance(cell, y), p*q//S)
                       for y, p, q in zip(cells[1500], row, after))
        gaps, total = [], [0]
        for gap, w in order:
            gaps.append(gap)
            total.append(total[-1]+w)
        yield cell, gaps, total


def distance(x, y):
    return max(abs(x[0]-y[1]), abs(x[1]-y[0]))**2


def crossing(j):
    half = list(sides(j))
    total = 0
    for x, dx, wx in half:
        for y, dy, wy in half:
            rest = j*250000-distance(x, y)
            if rest < 0:
                continue
            for i, left in enumerate(dx):
                right = min((1000*rest-(500+r)*left)//(500-r) for r in (-SHIFT, SHIFT))
                if right < 0:
                    break
                total += (wx[i+1]-wx[i])*wy[bisect_right(dy, right)]
    return total*SHIFT*10**12//(1000*S*S)


def check_scores(program, j):
    cap, band = walls(j)
    rows = [(j, SHIFT, cap, len(band))]+band
    text = ''.join(' '.join(map(str, row))+'\n' for row in rows)
    out = run([program], input=text, stdout=PIPE, text=True, check=True)
    assert out.stdout == f'Resolved level {j}\n'


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--geometry', action='store_true', help='only check the scores')
    args = parser.parse_args()
    assert 26189**2 < 685900000 < 26190**2
    assert 5715*12 < 68590 and 1714*4 < 6859 < 1715*4
    levels = range(4, 17)
    with TemporaryDirectory() as work:
        binary = Path(work) / 'arms'
        run(['g++', '-std=c++17', '-O3', '-Wall', '-Wextra', '-fsanitize=undefined',
             '-fno-sanitize-recover=all', HERE / 'check-local-arms.cpp', '-o', binary], check=True)
        for j in levels:
            check_scores(binary, j)
    print('All score comparisons passed at levels 4 through 16.', flush=True)
    if not args.geometry:
        for j in levels:
            value = crossing(j)
            assert value > 0
            print('Movable dip, level and trillionths:', j, value, flush=True)
