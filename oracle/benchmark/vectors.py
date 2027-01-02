"""python3 vectors.py    writes vectors.tsv: f, f' and the distribution function at three places of one density for each kind of part, to check an implementation in another language"""
import json, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
from parts import Density

if __name__ == '__main__':
    with open(os.path.join(HERE, 'catalogue.json')) as f: cat = json.load(f)
    seen, R = set(), []
    for i, d in cat.items():
        new = {p[1] for p in d['parts']} - seen
        if not new: continue
        seen |= new; m = Density(d['domain'], *d['parts'])
        for x in np.sort(m.quantiles(np.array([.13, .47, .88])))[[0, len(d["parts"]), -1]]:
            x = float('%.6g' % x); R.append([i, ' '.join(sorted(new)), repr(x), *('%.15g' % v for v in (m.pdf(np.array([x]))[0], m.dpdf(np.array([x]))[0], m.cdf(np.array([x]))[0]))])
    with open(os.path.join(HERE, 'vectors.tsv'), 'w') as f: f.write('\n'.join('\t'.join(r) for r in [['id', 'parts', 'x', 'f', 'slope', 'F'], *R]) + '\n')
    print(len(R), 'rows,', len(seen), 'kinds of parts')
