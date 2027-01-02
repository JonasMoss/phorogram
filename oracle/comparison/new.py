"""100 new densities from the law of `drawn` in ../benchmark/series/natural.py, with seeds from 101 on that the benchmark does not use. Writes new.json. By an AI agent.
40 on [0,1], 30 on [0,inf), 30 on the line, with 2, 4, 7 and 12 curves in turn. They are used once, to test the advice."""
import json, os, sys
from multiprocessing import Pool
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [os.path.join(HERE, '../benchmark', p) for p in ('series', '')]      # so `lib` is that of the benchmark
from natural import drawn
from curves import best_partition, grid
from tags import Table, tags


def one(a):
    d, i = a; k = (2, 4, 7, 12)[i % 4]; m = drawn(d, k, 101 + i); t = Table(m); g = tags(m, t); V = {}
    for n in (100, 1000, 10000, 100000): V[n] = float(best_partition(m, grid(m, t, int(np.clip(12 * g['Theta'] * n**(1 / 3), 3000, 12000))), n, g['f2']))
    return f'new-{d}-{k}-{101 + i}', dict(domain=d, parts=m.spec, f2=float(g['f2']), J=float(g['J']), V=V)


if __name__ == '__main__':
    with Pool(1) as p: D = dict(p.map(one, [(d, i) for d, c in (('I', 40), ('H', 30), ('R', 30)) for i in range(c)], chunksize=1))
    with open(os.path.join(HERE, 'new.json'), 'w') as f: json.dump(D, f, indent=0)
    print(len(D), 'V_n/(0.8255 J n^(-2/3)) at 10^5:', np.quantile([d['V'][100000] / d['J'] / .8255 * 1e5**(2 / 3) for d in D.values()], [0, .5, 1]).round(3))
