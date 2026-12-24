"""Reference fit for the fixed 20-pilot, 32-cell benchmark."""
import numpy as np
from experiment import BETA, MENU, combine, tables


def partition(empirical, target):
    """Optimize every predecessor and trace the bins back to the origin."""
    g = len(empirical)-1
    loss = np.zeros(g+1)
    prev = np.zeros(g+1, dtype=int)
    for j in range(1, g+1):
        mass = empirical[j]-empirical[:j]
        height = mass*(g/np.arange(j, 0, -1))
        scores = loss[:j]+height*(mass-2*(target[j]-target[:j]))
        prev[j] = np.argmax(scores <= scores.min()+2e-14)
        loss[j] = scores[prev[j]]
    knots = [g]
    while knots[-1]:
        knots.append(prev[knots[-1]])
    ix = np.array(knots[::-1])
    return ix/g, np.diff(empirical[ix])*g/np.diff(ix)


def fit(sample, beta=BETA):
    """Return (edges, heights, pilot weights). Use observations in (0,1).

    Ties on cell boundaries go to the cell on the right. This implements
    the fixed finite-sample setting of the experiment, with no density input.
    """
    x = np.asarray(sample, dtype=float)
    if x.ndim != 1 or len(x) < 2 or not np.all((x > 0) & (x < 1)):
        raise ValueError("Need at least two observations in the open unit interval")
    if not np.isfinite(beta) or beta <= 0:
        raise ValueError("beta must be finite and positive")
    empirical, scores, pilots = tables(x[None, :])
    avg, weights = combine(scores, pilots, len(x), beta)
    edges, heights = partition(empirical[0], avg[0])
    return edges, heights, dict(zip(MENU, weights[0]))
