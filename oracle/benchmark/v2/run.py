"""Units for many densities, one JSON file each. By an AI agent. No human has read this.

    python3 run.py OUT PART OF          version 1, the densities with index PART modulo OF. Files that exist are kept, so it can be stopped and started again
    python3 run.py OUT PART OF new      the densities of version 2, from catalogue.json in this folder"""
import json, os, sys, time, traceback
import numpy as np
import units, parts2
import bench
from parts import Density
HERE = os.path.dirname(os.path.abspath(__file__))

if __name__ == '__main__':
    out, part, of = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); os.makedirs(out, exist_ok=True)
    if sys.argv[4:] == ['new']:
        with open(os.path.join(HERE, 'catalogue.json')) as f: cat = json.load(f)
    else: cat = {i: d for i, d in bench.read('catalogue.json').items() if not d['special']}
    for i in list(cat)[part::of]:
        name = os.path.join(out, i + '.json')
        if os.path.exists(name): continue
        t0 = time.time()
        try: r = units.units(Density(cat[i]['domain'], *cat[i]['parts']))
        except Exception as e: print('FAILED', i, repr(e)[:200], flush=True); continue
        r = {k: v.tolist() if isinstance(v, np.ndarray) else v for k, v in r.items()}; r['seconds'] = round(time.time() - t0, 1)
        with open(name + '.tmp', 'w') as f: json.dump(r, f)
        os.replace(name + '.tmp', name)
    print('part', part, 'done', flush=True)
