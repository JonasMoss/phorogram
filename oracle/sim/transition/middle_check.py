"""Exact scale audit and finite tests of the middle-grid rotation bounds.

Run with python3 middle_check.py. No simulation of the limiting theorem.
"""
from fractions import Fraction as F
from itertools import combinations
from math import gcd


def scale_check():
    # x = log_n h, y = log_n S, ignoring fixed multiplicative constants.
    # Include both switching lines of the piecewise affine exponents.
    lines = [(1, 0, F(".135")), (1, 0, F(2, 9)), (0, 1, F(".69")),
             (0, 1, F(".63")), (-3, 1, F(0)), (F("-3.5"), 1, F(".005"))]
    vertices = set()
    for (a, b, c), (d, e, f) in combinations(lines, 2):
        det = a*e - b*d
        if det:
            x, y = (c*e - b*f)/det, (a*f - c*d)/det
            if F(".135") <= x and 3*x <= y <= F(".69"):
                vertices.add((x, y))
    margins = []
    for x, y in vertices:
        A = max(F("2.5")*x + F(".005"), y-x)
        L = min(y, F(".63"))
        margins.append((L-A, 1+x-2*A, A-2*x-F(".01"), 2*A-5*x,
                        F(".32")-L/2, (F(1, 3)-x)/3-F(".01")))
    minima = [min(z) for z in zip(*margins)]
    assert min(minima) > 0
    print("Margins for L/A, h/d, A/U, d/nu, cutoff, frequency",
          *minima)


def rotation_check():
    # D = 1/8, L = 128, C0 = 32, nu = h/j. Include exact rational
    # resonances, classify them *before* checking either orientation.
    tested = removed = 0
    for h in (256, 512, 1024):
        for j in (1, 2, 4):
            W = 128*h*j
            for q in range(1, 160):
                for p in range(1, q+1):
                    if gcd(p, q) != 1:
                        continue
                    # v = h/j + p/q. A bad denominator has a nearest
                    # positive numerator since v >= 4.
                    if any(min(r*p % q, -r*p % q)*h*r < 32*q
                           for r in range(1, 32*j+1)):
                        removed += 1
                        continue
                    for sign in (-1, 1):
                        hits = [0 < (sign*i*p % q)*8*j < q for i in range(q)]
                        full, rem = divmod(W//2, q)
                        count = full*sum(hits) + sum(hits[:rem])
                        for start in range(q):
                            # At least W beta / 8 in every translated half.
                            assert count*64*j >= W
                            tested += 1
                            count += hits[(start+rem) % q] - hits[start]
    assert tested and removed
    print("Translated half windows checked", tested, "excluded slopes", removed)


if __name__ == "__main__":
    scale_check()
    rotation_check()
