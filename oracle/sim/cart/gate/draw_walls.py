"""Independent rejection check of the one- and two-cut finite-grid scores.

From this directory run python3 -B draw_walls.py --draws 1000000.
D is the fraction of proposed bridges passing the inherited walls. All
scores are conditional means in raw cost units. Both depths use the same
accepted paths, and loss is the paired full minus three-wall score.
"""

import argparse
import csv
import math
import sys

import numpy as np


def inherited(row, x, i):
    """Ancestor cap in coordinates with the incoming chord removed."""
    if not row[f'a{i}']:
        return np.full_like(x, np.inf)
    a, b, m, wa, wb = (float(row[f'{key}{i}']) for key in ('a', 'b', 'm', 'wa', 'wb'))
    t = (x-a)/(b-a)
    q = (x-a)*(b-x)
    wall = wa + t*(wb-wa) - q/2 + m*np.sqrt(q/(b-a))
    return np.where((t >= .25) & (t <= .75), wall, np.inf)


def one_cut(y, step):
    """Score with forced children included. A zero split ends the branch."""
    rows, cols = y.shape
    n = cols-1
    length = step*n
    bias = length**3/12
    if length <= .67 or n < 2:
        return (np.full(rows, bias if length <= .67 else 0.),
                np.zeros(rows, dtype=int), np.zeros(rows))

    edge = (n+3)//4
    sites = np.arange(edge, n-edge+1)
    p = sites/n
    radius = np.sqrt(length*p*(1-p))
    chord = y[:, :1]*(1-p) + y[:, -1:]*p
    noise = (y[:, sites]-chord)/radius
    contrast = noise + length*radius/2
    winner = contrast.argmax(axis=1)
    ix = (np.arange(rows), winner)
    m = contrast[ix]
    v = -contrast.min(axis=1)
    at = sites[winner]
    left, right = at*step, (n-at)*step
    gain = length*left*right/4
    tau = math.sqrt(bias)/4
    stop = np.where(v > tau, bias, 9*bias/16)
    pay = np.where(v < m, np.minimum(gain, noise[ix]**2),
                   np.where(v > np.maximum(m, tau), gain, 0.))
    for child in (left, right):
        pay += np.where(child <= .67, child**3/12, 0.)
    return np.where(m <= 0, stop, pay), np.where(m <= 0, 0, at), m


def scores(y, length, walls):
    """Recompute both children on the same path, keeping original grid sites."""
    n = y.shape[1]-1
    step = length/n
    first, at, m = one_cut(y, step)
    full = first.copy()
    loss = np.zeros_like(first)
    left, right, extra = walls
    for cut in np.unique(at[at > 0]):
        rows = np.flatnonzero(at == cut)
        for a, b, keep, old in ((0, cut, left, right), (cut, n, right, left)):
            if (b-a)*step <= .67 or b-a < 2:
                continue  # forced tips are already included, empty searches pay zero
            child, _, _ = one_cut(y[rows, a:b+1], step)
            full[rows] += child

            # Compare the departing and extra walls at ALL interior sites.
            # The two endpoint walls are keep and the new signed ceiling.
            j = np.arange(a+1, b)
            q = (j*step)*((n-j)*step)
            new = m[rows, None]*np.sqrt(q/length) - q/2
            new[:, (4*j < n) | (4*(n-j) < n)] = np.inf
            cap = np.minimum(keep[j], new)
            need_old = ((old[j] < cap) & (old[j] <= extra[j])).any(axis=1)
            need_extra = ((extra[j] < cap) & (extra[j] < old[j])).any(axis=1)
            loss[rows] += child*(need_old & need_extra)
    assert np.all((0 <= loss) & (loss <= full) & (full <= length**3/12 + 1e-12))
    return np.column_stack((first, full-loss, full, loss))


def experiment(row, n, draws, seed):
    name = row['name']
    length = float(row['length'])
    rng = np.random.default_rng([seed, n, *name.encode()])
    sites = np.arange(n+1)/n
    walls = [inherited(row, sites*length, i) for i in (1, 2, 3)]
    ceiling = np.minimum.reduce(walls)[1:-1]
    batches = []
    for start in range(0, draws, 32768):
        count = min(32768, draws-start)
        y = np.zeros((count, n+1))
        increments = rng.normal(0, math.sqrt(length/n), (count, n))
        np.cumsum(increments, axis=1, out=y[:, 1:])
        y -= y[:, -1:]*sites
        passed = (y[:, 1:-1] <= ceiling).all(axis=1)
        if passed.any():
            batches.append(scores(y[passed], length, walls))
    accepted = sum(map(len, batches))
    if accepted < 2:
        raise ValueError(f'{name}, n={n}: too few survivors for a standard error')
    d = accepted/draws
    survival = (draws, accepted, d, math.sqrt(d*(1-d)/draws))
    # Sum along the contiguous axis for accurate means of nearly constant scores.
    sample = np.asfortranarray(np.concatenate(batches))
    means = sample.mean(axis=0)
    errors = sample.std(axis=0, ddof=1)/math.sqrt(accepted)
    first, three, full, loss = zip(means, errors)
    yield name, n, 1, *survival, *first, *first, 0., 0.
    yield name, n, 2, *survival, *three, *full, *loss


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('states', nargs='?', default='wall_states.csv')
    parser.add_argument('--draws', type=int, default=1000000)
    parser.add_argument('--grid', type=int, nargs='+', default=[4, 8, 12, 16])
    parser.add_argument('--seed', type=int, default=4792)
    args = parser.parse_args()
    if args.draws < 2 or min(args.grid) < 1:
        parser.error('need at least two draws and one cell')
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow('name n depth draws accepted D D_se three three_se full full_se loss loss_se'.split())
    with open(args.states, newline='') as source:
        for row in csv.DictReader(source):
            for n in args.grid:
                out.writerows(experiment(row, n, args.draws, args.seed))


if __name__ == '__main__':
    main()
