"""Final table of M, V, C, edge: long windows where available, else windows of length 16.
Usage: python merge.py est_T16.csv est_T48.csv out.csv
For the rates with long windows M, V and edge all come from them (less pull from the window ends, longer covariance sums)."""
import csv, sys
a = list(csv.DictReader(open(sys.argv[1]))); b = {float(r['N']): r for r in csv.DictReader(open(sys.argv[2]))}
w = csv.DictWriter(open(sys.argv[3], 'w', newline=''), a[0].keys()); w.writeheader()
for r in a:
    q = b.get(float(r['N']))
    if q:
        for k in ('M', 'Mse', 'V', 'Vse', 'edge', 'edgese'): r[k] = q[k]
        r['windows'] = '%s+%s' % (r['windows'], q['windows'])
    w.writerow(r)
