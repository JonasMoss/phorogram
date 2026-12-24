"""Python interface to rank_one.cpp. Grid indices are integers, widths are in cells."""
from dataclasses import dataclass
from fractions import Fraction as F
from pathlib import Path
import math
import os
import subprocess

import numpy as np


@dataclass
class Result:
    score: F
    max_hull: int
    generated: int
    cuts: tuple


def solve(count, k, d, budget, gamma=0):
    """Minimize half squared affine residual + gamma TV, conditional on the design."""
    exe = os.environ.get("RANK_ONE", Path(__file__).with_name("rank_one"))
    row = [len(count), k, d, budget, F(gamma), *count]
    ans = subprocess.check_output([exe], input=' '.join(map(str, row))+'\n', text=True)
    value, peak, size, *ends = ans.split()
    return Result(F(value), int(peak), int(size), (0, *map(int, ends)))


def design(sample, lam):
    """Dyadic grid and exact ordered-pair scale score, smallest scale on ties."""
    x = np.asarray(sample, dtype=float)
    n = len(x)
    if n < 2 or x.ndim != 1 or not np.all((0 <= x) & (x < 1)) or lam <= 0:
        raise ValueError("need n >= 2, sample in [0,1), lambda > 0")
    level = 1
    while 8**level < n:
        level += 1
    G = 2**(level + level//4 + 1)
    count = np.bincount((G*x).astype(int), minlength=G).tolist()
    # floor(lambda*cube_root(n)) with exact rational lambda
    target = F(lam)**3*n
    B = max(1, math.floor(float(lam)*np.cbrt(n)))
    while (B+1)**3 <= target:
        B += 1
    while B > 1 and B**3 > target:
        B -= 1

    def score(j):
        k = 2**j
        q = G//k
        pairs = F(0)
        for i in range(0, G, q):
            c = count[i:i+q]
            a = sum(c)
            b = sum(v*(2*r+1-q) for r, v in enumerate(c))
            e = sum(v*(2*r+1-q)**2 for r, v in enumerate(c))
            pairs += k*(a*(a-1)+F(3*(b*b-e), q*q-1))
        return 2*k*(n-1)-pairs

    j = min(range(level), key=score)
    return count, 2**j, 2**(j+max(1, (level-j)//2)), B, 2**level


def fit(sample, lam, c=1):
    """Return bin edges and honest heights. The TV coefficient is rounded once."""
    count, k, d, B, K = design(sample, lam)
    G, n = len(count), len(sample)
    if c < 0:
        raise ValueError("negative penalty")
    if B < d:
        b = 2**(min(B, K).bit_length()-1)
        cuts = np.arange(0, G+1, G//b)
    else:
        cuts = list(solve(count, k, d, B, float(c)*n**(-.75)).cuts)
    edges = np.asarray(cuts)/G
    return edges, np.diff(np.r_[0, np.cumsum(count)][cuts])/n/np.diff(edges)
