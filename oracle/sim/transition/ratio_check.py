"""Exact checks for the short-run comparisons and powers in grid-ratio-upper.md."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, combinations, groupby


def compress(seq):
    return [(k, k*a) for a, run in groupby(seq) for k in [len(list(run))]]


def polynomial(left, right):
    # Low to high order. Numerator of the difference after clearing denominators.
    edges = left + right
    coeff = [0]*(len(edges)+1)
    for j, (_, m) in enumerate(edges):
        term = [0, (1 if j < len(left) else -1)*m*m]
        for i, (k, offset) in enumerate(edges):
            if i != j:
                term = [offset*a+k*b for a, b in zip(term+[0], [0]+term)]
        coeff = [a+b for a, b in zip(coeff, term)]
    return coeff


def compare(left, right):
    poly = polynomial(left, right)
    base = max(max(abs(c) for c in poly), max(abs(m) for _, m in left+right)) + 2
    def exact(path):
        return sum(F(m*m*base, k*base+m) for k, m in path)
    if all(c == 0 for c in poly):
        assert exact(left) == exact(right)
        return 0
    leading = next(c for c in reversed(poly) if c)
    assert (exact(left)-exact(right))*leading > 0
    def moment(path, j):
        return sum(k*F(-m, k)**j for k, m in path)
    for j in range(3, len(poly)+2):
        delta = moment(left, j)-moment(right, j)
        if delta:
            assert delta*leading > 0
            return j
    raise AssertionError('moments did not separate unequal rational costs')


def ties():
    counts = {}
    neutral = distinct = 0
    # Ordered integer slopes, grouped by the two rational primary coefficients
    # and total. These are comparisons, with no assertion of global optimality.
    for n in range(3, 9):
        groups = {}
        for seq in combinations_with_replacement(range(-2, 5), n):
            seq = tuple(reversed(seq))
            key = sum(seq), sum(m*m for m in seq), sum(i*m for i, m in enumerate(seq))
            path = compress(seq)
            groups.setdefault(key, []).append(path)
            if len(path) < n:
                assert compare(path, [(1, a) for a in seq]) == 0
                neutral += 1
        for group in groups.values():
            for left, right in combinations(group, 2):
                j = compare(left, right)
                assert j
                counts[j] = counts.get(j, 0)+1
                distinct += len(left) != len(right)
    assert distinct and neutral
    print('first separating moment', counts, 'different run counts', distinct,
          'neutral subdivisions', neutral)


def powers():
    # Powers of the word length M. Strict margins absorb subpolynomial factors.
    n, span, block = 1000, 3, 40
    mesh, freq, radius = F(9, 10), F(1, 100), F(1, 20)
    assert 2*freq-radius < 0
    assert 1+2*radius-2*mesh + (1-mesh) + freq == F(-59, 100)
    assert max(mesh, 1-freq) < F(995, 1000)
    assert max(6*span-n, 3*span-block) < -10
    assert 2*span-n < -block
    assert 4*block < F(n, 3)
    assert max(1-F(block, 2), 1-F(block, 4), 1-F(n, 3)) < 0
    print('resolution, Fourier, physical and deletion margins passed')


if __name__ == '__main__':
    ties()
    powers()
