"""Tables of version 2. By an AI agent. No human has read this.
    python3 build2.py hist          numbers.tsv and curves.tsv for the new densities, in the format of version 1, so that they serve histograms too
    python3 build2.py units DIR ... units.tsv and knots.json from the files that run.py wrote"""
import json, multiprocessing, os, sys
import numpy as np
from lib2 import *
from build import CURVES, one
from curves import NS
import bench
NEW = bench.read('v2/catalogue.json'); KEYS = [k for k in bench.read('numbers.tsv')[0] if k != 'id']
g = lambda v: '' if v is None else '0' if isinstance(v, float) and 0 < v < 1e-200 else '%.7g' % v if isinstance(v, float) else json.dumps(v) if isinstance(v, (list, tuple)) else str(v)
def w(name, head, R):
    with open(os.path.join(HERE, name), 'w') as f: f.write('\n'.join('\t'.join(r) for r in [head, *R]) + '\n')
def hist():
    with multiprocessing.Pool(int(os.environ.get('JOBS', 2))) as pool: N = dict(pool.imap_unordered(one, list(NEW.items())))
    w('numbers.tsv', ['id', *KEYS], [[i, *(g(N[i].get(k)) for k in KEYS)] for i in NEW]); w('curves.tsv', ['id', 'curve', *(f'{n:.0f}' for n in NS)], [[i, c, *('%.6g' % x for x in N[i][c])] for i in NEW for c in CURVES if N[i].get(c) is not None]); print(len(N))
def units_():
    D = sys.argv[2:]; R = {}
    for i in [i for i, d in bench.read('catalogue.json').items() if not d['special']] + list(NEW):
        for d in D:
            if os.path.exists(f'{d}/{i}.json'):
                with open(f'{d}/{i}.json') as f: R[i] = json.load(f)
        if i not in R: print('missing', i)
    w('units.tsv', ['id', 'unit', *(f'{n:.0f}' for n in NS)], [[i, c, *('%.10g' % x for x in R[i][c])] for i in R for c in ('V', 'P1', 'P3', 'U1', 'U3', 'E1', 'E3', 'K', 'Kopen') if c in R[i]])
    with open(os.path.join(HERE, 'knots.json'), 'w') as f: f.write('{\n' + ',\n'.join(f'{json.dumps(i)}: {json.dumps({k: r[k] for k in ("knots1", "knots3")})}' for i, r in R.items()) + '\n}\n')
    print(len(R), 'densities')
if __name__ == '__main__': {'hist': hist, 'units': units_}[sys.argv[1]]()
