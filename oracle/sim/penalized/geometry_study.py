"""Paired comparisons for the geometric trend costs."""
from concurrent.futures import ProcessPoolExecutor
import csv
from functools import partial
import numpy as np
from adaptive_study import draws, trial

METHODS = [('regular',None),('none',dict(steep=0)),('slope',dict(geometry='slope')),
           ('residual',dict(geometry='residual')),('haar',dict(geometry='haar')),
           ('adaptive',{})]


def summarize(path):
    groups = {}
    with open(path) as f:
        for row in csv.DictReader(f):
            key = row['law'],row['n'],row['shift']
            by_method = groups.setdefault(key,{})
            by_method.setdefault(row['method'],{})[int(row['rep'])] = float(row['loss'])
    print('law n shift',*(m for m,_ in METHODS),'SE(haar-adaptive)')
    for key,group in groups.items():
        losses = np.array([[group[m][i] for i in range(100)] for m,_ in METHODS])
        se = (losses[-2]-losses[-1]).std(ddof=1)/10
        print(*key,*(f'{x:.3f}' for x in losses.mean(1)),f'{se:.3f}')


if __name__=='__main__':
    path = 'geometry.csv'
    with ProcessPoolExecutor(4) as pool,open(path,'w') as out:
        w = csv.writer(out,lineterminator='\n')
        w.writerow('rep law n shift k d method blocks bins guard oracle loss knots'.split())
        w.writerows(row for rows in pool.map(partial(trial,methods=METHODS),draws(83715))
                    for row in rows)
    summarize(path)
