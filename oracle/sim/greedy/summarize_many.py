"""Pool the two paired simulation batches. See greedy-many.md for commands."""
import csv
import sys
from pathlib import Path
from statistics import fmean, stdev


def read_samples(folder, n, sizes, fast):
    samples = {}
    for batch, size in zip(('many', 'supp'), sizes):
        for prefix in (['', 'fast_'] if fast else ['']):
            with open(folder / f'{prefix}{batch}_{n}.csv') as f:
                for row in csv.DictReader(f):
                    rep = int(row.pop('rep'))
                    assert int(row.pop('n')) == n and 0 <= rep < size
                    sample = samples.setdefault((batch, rep), {})
                    method = row.pop('method')
                    assert method not in sample
                    sample[method] = {k: float(v) for k, v in row.items()}
    assert len(samples) == sum(sizes)
    names = sorted(samples['many', 0])
    assert len(names) == (35 if fast else 31)
    assert all(sorted(s) == names for s in samples.values())
    return samples


def pair(xs):
    return [fmean(xs), stdev(xs) / len(xs)**.5]


def summary(folder, fast):
    for n, sizes in [(10000, (48, 208)), (100000, (24, 104)), (1000000, (8, 24))]:
        samples = read_samples(folder, n, sizes, fast)
        names = sorted(samples['many', 0])
        for name in names:
            if name.startswith('fast') != fast:
                continue
            values = [s[name] for s in samples.values()]

            def gain(ref):
                return pair([s[ref]['ise'] - s[name]['ise'] for s in samples.values()])

            cols = ['ise', 'grid'] if fast else ['ise', 'dist_one', 'dist_three']
            numbers = [v for k in cols for v in pair([row[k] for row in values])]
            cols = ['bins', 'points'] if fast else ['pilot', 'bins', 'points']
            numbers += [fmean(row[k] for row in values) for k in cols]
            numbers += gain('start1')
            if fast:
                ref = 'one_full' if name == 'fast1' else f'odd{name[4:]}_full'
                numbers += gain(ref) + pair([row['grid'] - row['ise'] for row in values])
            else:
                for ref in ['one_full', 'dy4_full', 'odd4_full', 'odd8_full']:
                    numbers += gain(ref)
            yield [n, len(samples), name, *[f'{x:.9g}' for x in numbers]]


if __name__ == '__main__':
    fast = sys.argv[2:] == ['fast']
    out = csv.writer(sys.stdout, lineterminator='\n')
    if fast:
        out.writerow(('n reps method ise se grid se_grid bins points gain se_gain '
                      'gain_over_full se_full gain_over_grid se_gain_grid').split())
    else:
        out.writerow(('n reps method ise se dist_one se1 dist_three se3 pilot bins points '
                      'gain se_gain gain_over_one_full se_one_full gain_over_dy4_full se_dy4_full '
                      'gain_over_odd4_full se_odd4_full gain_over_odd8_full se_odd8_full').split())
    out.writerows(summary(Path(sys.argv[1]), fast))
