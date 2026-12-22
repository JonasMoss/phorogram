"""Usage: python summary.py risk.csv. Ratios of means over paired samples."""
import csv, sys, collections, statistics as s
R = collections.defaultdict(list)
for r in csv.DictReader(open(sys.argv[1])): R[int(r['density']), int(r['n'])].append(r)
name = ['1/2+x', 'Beta(2,2)', 'cusp |x-1/2|^.55', 'Weierstrass s=1.02']
def ratio(v, a, b):
    x = [float(r[a]) for r in v]; y = [float(r[b]) for r in v]; q = s.mean(x)/s.mean(y)
    return q, s.stdev([i-q*j for i, j in zip(x, y)])/len(v)**.5/s.mean(y)
for k, v in sorted(R.items()):
    m = lambda c: s.mean(float(r[c]) for r in v); T = k[1]**(2/3)
    o = '%-20s n=%-6d b_cv %.3f b_log %.3f  T^2 ISE %.2f %.2f  risk/oracle' % (name[k[0]], k[1], m('b_cv'), m('b_log'), T*m('ise_cv'), T*m('ise_log'))
    for a, b in (('L_cv', 'L_oracle'), ('L_log', 'L_oracle')): o += ' %.2f (%.2f)' % ratio(v, a, b)
    o += '  count/oracle'
    for a in ('m_cv', 'm_log'): o += ' %.2f (%.2f)' % ratio(v, a, 'm_oracle')
    print(o)
