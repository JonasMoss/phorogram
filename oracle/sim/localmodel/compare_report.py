"""Summary of compare.exe files. Usage: python compare_report.py file ..."""
import csv, math, sys
from collections import defaultdict
D = defaultdict(list)
for f in sys.argv[1:]:
    for r in csv.DictReader(open(f)): D[r['density'], int(r['n'])].append(r)
def ms(z): m = sum(z)/len(z); return m, math.sqrt(sum((a-m)**2 for a in z)/(len(z)-1)/len(z))
for (d, n), R in sorted(D.items()):
    A = [r for r in R if int(r['lo']) == int(r['hi']) >= 0]; m = [int(r['lo']) for r in A]; mu, se = ms(m); v = se*se*len(m)
    print('%s n=%d: %d fits, %d open, S-m total %d. certified mean %.3f (%.3f), var/n %.4f, share of one %.4f, %.2f s' % (d, n, len(R), len(R)-len(A), sum(int(r['deficit']) for r in A), mu, se, v/n, sum(int(r['s1']) for r in A)/sum(m), ms([float(r['sec']) for r in R])[0]))
    B = [r for r in A if int(r['old'])]
    if len(B) > 1:
        x = [int(r['old'])-int(r['lo']) for r in B]; l = [float(r['oldloss'])-float(r['loss']) for r in B]; t = sum(float(r['loss']) for r in B); a, b = ms(x)
        v0 = ms([int(r['lo']) for r in B])[1]**2; v1 = ms([int(r['old']) for r in B])[1]**2
        print('    old solver: count differs in %d, mean difference %.3f (%.3f) = %.2f%%, extremes %d %d, variance ratio %.3f; loss higher in %d, lower in %d, by %.1e of the total; S-m>0 in %d (mean %.2f); share of one %.4f' % (
            sum(q != 0 for q in x), a, b, 100*a/mu, min(x), max(x), v1/v0, sum(q > 1e-9 for q in l), sum(q < -1e-9 for q in l), sum(l)/t, sum(int(r['olddeficit']) > 0 for r in B), ms([int(r['olddeficit']) for r in B])[0], sum(int(r['olds1']) for r in B)/sum(int(r['old']) for r in B)))
