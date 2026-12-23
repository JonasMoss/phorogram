"""Summarize paired scaled ISEs. Arguments are the CSV outputs of thirds.cpp."""
import csv
import sys
from statistics import fmean, stdev


def summarize(files):
    groups = {}
    for name in files:
        with open(name) as source:
            for row in csv.DictReader(source):
                key = (int(row['n']), row['target'])
                group = groups.setdefault(key, {})
                rep = int(row['rep'])
                assert rep not in group
                group[rep] = tuple(float(row[k]) for k in ('one', 'three', 'splice'))
    for (n, target), group in sorted(groups.items()):
        vals = list(group.values())
        one, three, sp = map(fmean, zip(*vals))
        paired = [b-a for a,b,_ in vals]
        gains = [min(a,b)-c for a,b,c in vals]
        reps = len(group)
        row = [one, three, sp, fmean(paired), stdev(paired)/reps**.5,
               fmean(gains), stdev(gains)/reps**.5,
               fmean(d<0 for d in paired), fmean(g<0 for g in gains)]
        yield [n, target, reps, *[f'{x:.8g}' for x in row]]


if __name__ == '__main__':
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow('n target reps one three splice three_minus_one se_diff gain_vs_best se_gain three_wins splice_worse'.split())
    out.writerows(summarize(sys.argv[1:]))
