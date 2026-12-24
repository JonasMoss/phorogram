"""Width-constrained affine residual. No pilot, no TV."""
from pathlib import Path
import os
import subprocess
import numpy as np
from rank_one import design


def solve_width(count, k, B, m, pin=False, knots=None):
    exe = os.environ.get('WIDTH_SOLVER', Path(__file__).with_name('width'))
    row = [len(count), k, B, m, int(pin), *count]
    if knots is not None:
        if (len(knots)!=k+1 or knots[0]!=0 or knots[-1]!=len(count)
                or any(int(i)!=i for i in knots) or min(np.diff(knots))<=0):
            raise ValueError("need k+1 increasing grid indices including endpoints")
        row[1] = -k
        row.extend(map(int, knots[1:-1]))
    text = subprocess.check_output([exe], input=' '.join(map(str, row))+'\n', text=True)
    score, *ends = text.split()
    return float(score), np.array([0, *map(int, ends)])


def heights(count, cuts):
    return np.diff(np.r_[0, np.cumsum(count)][cuts])/sum(count)*len(count)/np.diff(cuts)


def relaxed(count, k, d, B, K, pin=False, factor=1.5):
    """Use a width cap in cells. On coarse designs check distance to regular fit."""
    G, n = len(count), sum(count)
    b = 2**(min(B, K).bit_length()-1)
    ref = np.arange(0, G+1, G//b)
    if B < 2:
        return ref, True
    # Keep room for at least two bins per trend block.
    blocks = min(k, b//2)
    q = G//blocks
    target = max((G+b-1)//b, int(factor*G/d))
    m = min(3*q//4, target)
    _, cuts = solve_width(count, blocks, B, m, pin)
    if d > B or blocks != k or 64*m > q:
        h = np.repeat(heights(count, cuts), np.diff(cuts))
        r = np.repeat(heights(count, ref), np.diff(ref))
        if np.mean((h-r)**2)*n**(2/3) > 64:
            return ref, True
    return cuts, False


def fit(x, lam=1, pin=False):
    count, k, d, B, K = design(x, lam)
    cuts, _ = relaxed(count, k, d, B, K, pin)
    return cuts/len(count), heights(count, cuts)
