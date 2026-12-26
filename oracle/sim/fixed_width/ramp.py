"""Read slopes.cpp -DRAMP output. Tune once at L=128 and evaluate on fresh paths."""
import csv
import statistics
import sys
from collections import defaultdict

paths = defaultdict(dict)
for row in csv.DictReader(sys.stdin):
    i, length, theta, price, loss = map(float, row.values())
    paths[length, theta, price][int(i)] = loss
assert all(len(path) == 120 for path in paths.values())
assert len(paths) == 2*11*12
grid = [(t,p) for length,t,p in paths if t>0 and length==128]
regular = 1.5/6**(1/3)

def ratio(mass,theta,price,length,i):
    risk = ((1-mass)*paths[length,0,price][i]
            +mass*paths[length,theta,price][i])
    return risk/(regular*(mass*theta**2)**(1/3))

def select(mass):
    def objective(x):
        return statistics.mean(ratio(mass,*x,128,i) for i in range(60))
    return min(grid,key=objective)

print('ramp_mass,theta,price,width_scale,ratio_L64,se_L64,ratio_L128,se_L128')
for mass in (.001,.005,.01,.025,.05,.1,.15,.2,.25,.3,.4,.5,.75,1):
    theta,price = select(mass)
    result = [mass,theta,price,(mass*theta**2)**(1/3)]
    for length in (64,128):
        xs = [ratio(mass,theta,price,length,i) for i in range(60,120)]
        result.extend((statistics.mean(xs),statistics.stdev(xs)/len(xs)**.5))
    print(','.join(f'{x:.7g}' for x in result))
