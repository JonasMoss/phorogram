"""Finite checks for grid-ties.md. Run with Python 3, standard library only."""
from fractions import Fraction as F
from itertools import combinations, product
from math import exp
from collections import Counter


def costs(z, t):
    # The preferred increments are t + z/2 and t - z/2.
    split = min((a - t - z/2)**2 + (b - t + z/2)**2
                for a, b in product(range(-2, 3), repeat=2)) + z*z/6
    join = min((m - 2*t)**2/2 for m in range(-3, 4)) + 2*z*z/3
    return split, join


def pairs():
    for j in range(1, 65):
        z = F(j, 64)
        for i in range(-32, 33):
            t = F(i, 64)
            split, join = costs(z, t)
            if abs(t) < min(F(1, 4), (1-z)/2):
                assert split == join
            if z > F(1, 2):
                assert split <= join
            if z < F(1, 2) and abs(t) > (1-z)/2:
                assert split - join == F(1, 2) - z


def partitions(ranks):
    for n in range(len(ranks)-1):
        for cuts in combinations(ranks[1:-1], n):
            edges = (0, *cuts, ranks[-1])
            yield tuple(zip(edges, edges[1:]))


def optimal(ranks, z, u):
    # Enumerate ALL nearest-integer assignments, including rounding ties.
    paths = []
    for edges in partitions(ranks):
        targets = [(j-i)*(u-z*(i+j)/2) for i, j in edges]
        choices = []
        for x in targets:
            lo = x.numerator // x.denominator
            choices.append([m for m in (lo, lo+1) if abs(x-m) <= F(1, 2)])
        for offsets in product(*choices):
            value = sum(F(m*m, j-i) + (z*(i+j)-2*u)*m
                        for (i, j), m in zip(edges, offsets))
            slopes = tuple(F(m, j-i) for (i, j), m in zip(edges, offsets)
                           for _ in range(j-i))
            moments = tuple(sum((-a)**r for a in slopes)
                            for r in range(3, ranks[-1]+1))
            paths.append(((value, sum(offsets), sum(a*a for a in slopes), moments),
                          slopes, len(edges)))
    # Keep distinct tied totals and distinct rational coefficients separate.
    best = min(key[0] for key, _, _ in paths)
    groups = {}
    for key, path, count in paths:
        if key[0] == best:
            groups.setdefault(key[:3], []).append((key[3], path, count))
    for candidates in groups.values():
        chosen = min(mom for mom, _, _ in candidates)
        yield [(path, count) for mom, path, count in candidates if mom == chosen]


def words():
    tests = Counter()
    for gaps in product((1, 2), repeat=4):
        ranks = [sum(gaps[:j]) for j in range(5)]
        for z in (F(1, 11), F(2, 7), F(3, 5), F(8, 7)):
            for u in (F(i, 11) for i in range(11)):
                for opts in optimal(ranks, z, u):
                    a = opts[0][0]
                    assert all(path == a for path, _ in opts)
                    assert list(a) == sorted(a, reverse=True)
                    counts = {count for _, count in opts}
                    runs = len(set(a))
                    refined = 1 + sum(sum(a[:r]).denominator == 1 for r in ranks[1:-1])
                    assert counts == set(range(runs, refined+1))
                    if z > F(1, 2):
                        assert refined == len(gaps)
                    tests['groups'] += 1
                    tests['ties'] += refined > runs
    assert tests['ties'] > 0
    print(tests['groups'], 'groups checked,', tests['ties'], 'with different counts')


def ramp():
    a, b = 2**(1/3), 1.5
    total = .75*(b**(4/3) - .5**(4/3))
    loss = exp(-2)*(.75*(b**(4/3)-a**(4/3)) + 1.2*(b**(-5/3)-a**(-5/3)))
    # Independent midpoint quadrature.
    n = 10000
    least = sum((x := .5+(j+.5)/n)**(1/3)*(1-exp(-2)*max(1-2/x**3, 0))
                for j in range(n))/n
    assert abs(least - (total-loss)) < 1e-9
    print('Ramp, d=2, ratio', total/(total-loss))


if __name__ == '__main__':
    pairs()
    words()
    ramp()
