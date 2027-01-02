"""Check a three-wall discard and compare two ways of monitoring signed maxima.

Run python3 -B wall_contact.py. Requires NumPy. See wall_contact.md for the
different normalizations of the grid and polygonal masses. Floating point only.
"""

import csv
import math
from dataclasses import dataclass
from pathlib import Path

import numpy as np


@dataclass
class Wall:
    a: float
    b: float
    m: float
    wa: float = 0.
    wb: float = 0.
    shift: float = 0.

    def edges(self):
        return (3*self.a+self.b)/4, (self.a+3*self.b)/4

    def value(self, x):
        """Unrestricted formula. Call only where this wall is active."""
        q = (x-self.a)*(self.b-x)
        return (self.wa + (self.wb-self.wa)*(x-self.a)/(self.b-self.a)
                - q/2 + self.m*math.sqrt(q/(self.b-self.a)) - self.shift)

    def at(self, x):
        start, end = self.edges()
        return self.value(x) if start <= x <= end else math.inf


def read_walls(row, length):
    walls = []
    for i in (1, 2, 3):
        if row[f'a{i}']:
            walls.append(Wall(*(float(row[f'{k}{i}']) for k in ('a', 'b', 'm', 'wa', 'wb'))))
    # Restore the designated contacts lost to rounding in the export.
    for wall, pin in zip(walls, (0., length)):
        residual = wall.at(pin)
        if abs(residual) > 1e-12:
            raise ValueError('expected left and right contacts')
        wall.shift = residual
    return walls


def witness(length, walls):
    """Right child of the positive parent cut at 3/8 on path 1346."""
    old, keep, extra = walls
    new = Wall(0., length, .07)
    cut = 3*length/8
    assert new.at(cut) < min(w.at(cut) for w in walls) and length-cut > .67
    for n in (8, 16, 32):
        hits = [[], []]
        for j in range(3*n//8+1, n):
            x = j*length/n
            bound = min(new.at(x), keep.at(x))
            a, b = old.at(x), extra.at(x)
            if a < bound and a <= b:
                hits[0].append(j)
            if b < bound and b < a:
                hits[1].append(j)
        print(f'n={n} departing={hits[0]} extra={hits[1]} discard={all(hits)}')
        assert bool(hits[1]) and bool(hits[0]) == (n == 32)
    assert 23 in hits[0] and 28 in hits[1]


def knots(length, walls, n):
    """Include every domain edge, keeping the same knots in both integrals."""
    edges = sorted({0., length, *(x for w in walls for x in w.edges() if 0 < x < length)})
    parts = [np.linspace(a, b, max(1, round(n*(b-a)/length))+1)[:-1]
             for a, b in zip(edges, edges[1:])]
    return np.concatenate(parts + [[length]])


def segment_caps(times, walls):
    """Join envelope values along each open segment, allowing jumps at knots."""
    caps = []
    for a, b in zip(times, times[1:]):
        active = [w for w in walls if math.isfinite(w.at((a+b)/2))]
        caps.append((min(w.value(a) for w in active), min(w.value(b) for w in active)))
    return np.array(caps)


def mass(times, caps, contact, rule):
    """Gaussian transition integral divided by the free endpoint density.

    With contact=True use continuous monitoring and inward derivatives at
    both pins. Otherwise test only at interior sites using free transitions.
    """
    length = times[-1]
    assert len(caps) >= 2 and caps[0, 0] == caps[-1, 1] == 0
    nodes, weights = rule
    top = np.minimum(caps[:-1, 1], caps[1:, 0])
    previous, mass_at = np.zeros(1), np.ones(1)
    for j, (h, (left, right)) in enumerate(zip(np.diff(times), caps)):
        if j == len(top):
            current, weight = np.zeros(1), 1.
        else:
            scale = (top[j]+4.5*math.sqrt(length))/2
            current, weight = top[j]+(nodes-1)*scale, weights*scale
        kernel = np.exp(-.5*(current[:, None]-previous)**2/h)/math.sqrt(2*math.pi*h)
        if contact:
            a, b = left-previous, right-current[:, None]
            if j == 0:
                kernel *= 2*b/h
            elif j == len(top):
                kernel *= 2*a/h
            else:
                kernel *= -np.expm1(-2*a*b/h)
        mass_at = (kernel @ mass_at)*weight
        previous = current
    return mass_at[0]*math.sqrt(2*math.pi*length)


def compare(length, walls, n, rule):
    # A nonpositive signed maximum adds exactly the zero-height search wall.
    both = walls+[Wall(0., length, 0.)]
    grid = np.linspace(0., length, n+1)
    poly = knots(length, both, n)
    discrete, continuous = [], []
    for tests in (walls, both):
        values = np.array([min(w.at(t) for w in tests) for t in grid])
        discrete.append(mass(grid, np.column_stack((values[:-1], values[1:])), False, rule))
        continuous.append(mass(poly, segment_caps(poly, tests), True, rule))
    return 1-discrete[1]/discrete[0], 1-continuous[1]/continuous[0]


def main():
    with Path(__file__).with_name('wall_states.csv').open(newline='') as source:
        states = {}
        for row in csv.DictReader(source):
            length = float(row['length'])
            states[row['name']] = length, read_walls(row, length)
    witness(*states['d2_p1346_i3213_3494'])
    print('name,n,order,grid_positive,polygon_positive')
    for n, order in ((16, 256), (64, 256), (64, 384)):
        rule = np.polynomial.legendre.leggauss(order)
        # Cyclic exchangeability and the two-pin reflection formula.
        flat = np.zeros((n, 2))
        times = np.linspace(0., 1.5, n+1)
        assert abs(mass(times, flat, False, rule)-1/n) < 1e-10
        assert abs(mass(times, flat, True, rule)-2/1.5) < 1e-10
        for name, (length, walls) in states.items():
            grid, polygon = compare(length, walls, n, rule)
            print(f'{name},{n},{order},{grid:.9f},{polygon:.9f}')


if __name__ == '__main__':
    main()
