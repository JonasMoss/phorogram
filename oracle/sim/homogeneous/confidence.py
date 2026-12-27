"""Diagnostic only. See ../../notes/gap-certification.md for ideal sampling and arithmetic requirements."""
import csv
import sys
import math
from collections import Counter
import numpy as np
from fractional import cells, load, matrix, correction, two_edge, worst


def diagnostics(m):
    # Raw unnormalised margin; matrix() in fractional.py divides by q.
    if not (m > -12).all():
        return (-math.inf, -math.inf, -math.inf)
    logs = np.log1p(m / 12) - math.log1p(1e-8 / 12)
    summed = logs.sum(axis=0)
    # Jensen then simplex, Jensen then min entry, and samplewise min entry.
    return (worst(summed[None, :, :])[1], summed.min(), logs.min(axis=(1, 2)).sum())


def main(path, bound=correction):
    rows = load(path)
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['t0', 't1', 'price0', 'price1', 'half', 'q', 'paths',
                     'log_simplex', 'log_entry', 'log_path_entry'])
    best = []
    for cell, face, qs in cells(rows):
        assert 1.6 <= cell[0] < cell[1] <= 2.5 and 0 <= cell[2] < cell[3] <= 1
        values = []
        for q in qs:
            assert 0.7 <= q <= 1
            m = matrix(rows, face, q, bound) * q
            stats = diagnostics(m)
            writer.writerow([*cell, q, len(m), *stats])
            values.append((*stats, q))
        best.append(max(values))
    print('Worst after optimising q by simplex, each method:',
          np.min(np.array(best)[:, :3], axis=0), 'tilts:', Counter(x[-1] for x in best),
          '1% threshold:', math.log(len(best) * len(qs) / 0.01), file=sys.stderr)


if __name__ == '__main__':
    main(sys.argv[1], two_edge if "--two" in sys.argv else correction)
