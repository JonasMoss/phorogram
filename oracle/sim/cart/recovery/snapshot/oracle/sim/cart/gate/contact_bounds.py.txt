"""Two polygonal barriers for the sign probability. Floating quadrature only."""

import csv
from pathlib import Path
from math import isfinite, sqrt

import numpy as np

from wall_contact import Wall, knots, mass, read_walls


def polygons(times, walls):
    """Bound the envelope on each open segment with endpoint-preserving tents."""
    lower, upper = [], []
    for a, b in zip(times, times[1:]):
        active = [w for w in walls if isfinite(w.at((a+b)/2))]
        assert active and all(w.m >= 0 for w in active)
        ends = [(w.value(a), w.value(b)) for w in active]
        left, right = map(min, zip(*ends))
        # Joining the minimum endpoints may underestimate a switch of walls.
        gap = max(min(y-right for x, y in ends if x == left),
                  min(x-left for x, y in ends if y == right))
        # U'' = 1 - m/(4r^3), with the smallest r at a segment endpoint.
        down = 0.
        for w in active:
            r = min(sqrt((x-w.a)*(w.b-x)/(w.b-w.a)) for x in (a, b))
            down = max(down, w.m/(4*r**3)-1)
        mid = (left+right)/2
        error = (b-a)**2/4
        lo, hi = mid-error, mid+down*error+gap/2
        lower.extend([(left, lo), (lo, right)])
        upper.extend([(left, hi), (hi, right)])
    refined = np.sort(np.append(times, (times[:-1]+times[1:])/2))
    return refined, np.array(lower), np.array(upper)


def bounds(length, walls, n, rule):
    both = walls+[Wall(0., length, 0.)]
    times = knots(length, both, n)
    pairs = []
    for tests in (walls, both):
        refined, lower, upper = polygons(times, tests)
        lo, hi = (mass(refined, caps, True, rule) for caps in (lower, upper))
        assert 0 < lo <= hi
        pairs.append((lo, hi))
    (d, u), (a, b) = pairs
    return max(0., 1-b/d), 1-a/u


def main():
    with Path(__file__).with_name('wall_states.csv').open(newline='') as source:
        states = list(csv.DictReader(source))
    print('name,n,order,positive_lo,positive_hi')
    for n, order in ((32, 256), (64, 256), (64, 384)):
        rule = np.polynomial.legendre.leggauss(order)
        for row in states:
            length = float(row['length'])
            lo, hi = bounds(length, read_walls(row, length), n, rule)
            print(f"{row['name']},{n},{order},{lo:.9f},{hi:.9f}", flush=True)


if __name__ == '__main__':
    main()
