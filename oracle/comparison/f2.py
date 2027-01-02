"""The integral of f^2 with all digits, for every density of the benchmark. Writes f2.json. By an AI agent.

`numbers.tsv` has 7 digits, and run.py took the integral from there. So each loss of a density is off by one and the same number, at most 5e-7 times the integral. summary.py adds the difference.
The values here are those that V_n was computed from."""
import json, os
from multiprocessing import Pool
from lib import HERE
import bench


def one(id):
    import sys; sys.path.insert(0, os.path.join(HERE, '../benchmark'))
    from tags import Table, tags
    m = bench.density(id); return id, float(tags(m, Table(m))['f2'])


if __name__ == '__main__':
    with Pool(4) as p: D = dict(p.imap(one, bench.read('catalogue.json'), chunksize=4))
    for k, v in D.items(): assert abs(v / bench.numbers(k)['f2'] - 1) < 1e-6, k
    with open(HERE + '/f2.json', 'w') as f: json.dump(D, f, indent=0)
    print(len(D), 'densities, largest difference', max(abs(v / bench.numbers(k)['f2'] - 1) for k, v in D.items()))
