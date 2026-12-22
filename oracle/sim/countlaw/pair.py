"""Paired pilot versus oracle counts. Usage: python pair.py oracle.csv pilot.csv"""
import csv, sys
o = {r['rep']: r for r in csv.DictReader(open(sys.argv[1]))}
p = [r for r in csv.DictReader(open(sys.argv[2])) if r['rep'] in o]
x = [int(o[r['rep']]['occupied']) for r in p]; y = [int(r['occupied']) for r in p]; R = len(p)
ms = lambda a: (sum(a)/R, (sum((b-sum(a)/R)**2 for b in a)/(R-1))**.5)
(a, sa), (b, sb), (d, sd) = ms(x), ms(y), ms([v-u for u, v in zip(x, y)])
cor = sum((u-a)*(v-b) for u, v in zip(x, y))/(R-1)/sa/sb
print('n=%s reps %d oracle %.1f pilot %.1f ratio %.3f (paired se %.3f) Var/n %.3f vs %.3f corr %.2f' % (p[0]['n'], R, a, b, b/a, sd/R**.5/a, sa**2/int(p[0]['n']), sb**2/int(p[0]['n']), cor))
