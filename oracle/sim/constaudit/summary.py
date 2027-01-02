from csv import DictReader
from statistics import mean, stdev
import sys

batches = {}
for path in sys.argv[1:] or ['raw.csv']:
    with open(path) as f:
        for row in DictReader(f):
            batches.setdefault(int(row['G']), []).append(row)
for G,rows in sorted(batches.items()):
    c,ell = [[float(r[k]) for r in rows] for k in ('c','ell')]
    ratio = mean(c)/mean(ell)
    err = lambda x: stdev(x)/len(rows)**.5
    print(G,len(rows), *(f'{a:.4f}' for a in (
        mean(c),err(c),mean(ell),err(ell),ratio,
        err([(x-ratio*y)/mean(ell) for x,y in zip(c,ell)]),
        max(float(r['longest']) for r in rows))))
