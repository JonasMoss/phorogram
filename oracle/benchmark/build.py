"""python3 build.py            reads all files in series/ and writes catalogue.json, members.tsv, numbers.tsv and curves.tsv
python3 build.py onset jumps   prints a report for these problems and writes nothing"""
import importlib, json, multiprocessing, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE, os.path.join(HERE, 'series')]
from parts import Density, INF
from tags import RULES
from curves import NS, study

CURVES = ['V', 'E', 'Emin', 'D', 'G', 'ratio', 's_n']
FIXED = ['J', 'Theta', 'F', 'u', 'rho', 'flat', 'turns', 'B']


def plain(v):
    if isinstance(v, np.ndarray): return [float(x) for x in v]
    if isinstance(v, (np.floating, np.integer, np.bool_)): return v.item()
    return v
def one(a): i, j = a; m = Density(j['domain'], *j['parts']); return i, {k: plain(v) for k, v in study(m).items()}


def collect(problems):
    dens, members = {}, []
    for p in problems:
        for r in importlib.import_module(p.replace('-', '_')).rows():
            if r['density'] is not None:
                if r['id'] in dens: raise ValueError(f"{p}: the id {r['id']} is taken")
                dens[r['id']] = dict(r['density'].json(), why=r['why'], special=r['special'])
            members.append(dict(problem=p, **{k: r[k] for k in ('id', 'role', 'series', 'value', 'breaks')}))
    return dens, members


def numbers(dens):
    with multiprocessing.Pool(min(4, os.cpu_count())) as pool: return dict(pool.imap_unordered(one, list(dens.items())))


def problems_in_rule(members, N):
    "rows of the role `series` that break the rule of their problem"
    return [(r['problem'], r['id']) for r in members if r['role'] == 'series' and not RULES[r['problem']](N[r['id']])]


def near_copies(members, N, tol=.05):
    "pairs in one series whose curves and factor are all within 5 percent"
    out = []; G = {}
    for r in members: G.setdefault((r['problem'], r['series']), []).append(r)
    for (p, s), R in G.items():
        for i, a in enumerate(R):
            for b in R[:i]:
                x, y = N[a['id']], N[b['id']]; va, vb = a['value'], b['value']
                same = va == vb or (isinstance(va, (int, float)) and isinstance(vb, (int, float)) and max(abs(va), abs(vb)) < INF and abs(va - vb) <= tol * max(abs(va), abs(vb)))
                if same and all(x.get(c) is None or y.get(c) is None or np.all(np.abs(np.array(x[c]) - y[c]) <= tol * np.maximum(x[c], y[c]) + 1e-15) for c in ('V', 'E', 'Emin', 'D', 'G')): out.append((p, s, b['id'], a['id']))
    return out


def show(v): return '-' if v is None else v if isinstance(v, str) else f'{v:.4g}' if isinstance(v, float) else str(v)


def report(members, N):
    for r in members:
        t = N[r['id']]; q = lambda a, b: '-' if t.get(a) is None or t.get(b) is None or min(t[b]) == 0 else ' '.join(f'{x / y:.3g}' for x, y in zip(t[a][::2], t[b][::2]))
        print(f"{r['problem']} | {r['series']} | {show(r['value'])} | {r['id']} | {r['role']} |", ' '.join(f'{k}={show(t[k])}' for k in FIXED), f"p*={show(t['pstar'])} onset={show(t['onset'])}", '| V/limit', '-' if t['ratio'] is None else ' '.join(f'{x:.3g}' for x in t['ratio'][::2]),
              '| E/V', q('E', 'V'), '| Emin/V', q('Emin', 'V'), '| D/V', q('D', 'V'), '| G/V', q('G', 'V'), '| cuts', show(t.get('one_cut')), show(t.get('two_cuts')))


if __name__ == '__main__':
    every = [f[:-3].replace('_', '-') for f in sorted(os.listdir(os.path.join(HERE, 'series'))) if f.endswith('.py')]
    want = sys.argv[1:]; dens, members = collect(every)
    if want: members = [r for r in members if r['problem'] in want]; dens = {i: d for i, d in dens.items() if any(r['id'] == i for r in members)}
    N = numbers(dens)
    if want: report(members, N)
    for x in problems_in_rule(members, N): print('breaks the rule of its problem:', *x)
    for x in near_copies(members, N): print('near copies:', *x)
    if not want:
        with open(os.path.join(HERE, 'catalogue.json'), 'w') as f: f.write('{\n' + ',\n'.join(f'{json.dumps(i)}: {json.dumps(d)}' for i, d in dens.items()) + '\n}\n')
        
        def w(name, head, R):
            with open(os.path.join(HERE, name), 'w') as f: f.write('\n'.join('\t'.join(r) for r in [head, *R]) + '\n')
        w('members.tsv', ['problem', 'id', 'role', 'series', 'value', 'breaks'], [[r['problem'], r['id'], r['role'], r['series'], show(r['value']), r['breaks'] or ''] for r in members])
        keys = [k for k in N[next(iter(N))] if k not in CURVES + ['sequence']]; keys += [k for k in ('one_cut', 'two_cuts') if k not in keys]
        g = lambda v: '' if v is None else '%.7g' % v if isinstance(v, float) else json.dumps(v) if isinstance(v, (list, tuple)) else str(v)
        w('numbers.tsv', ['id', *keys], [[i, *(g(N[i].get(k)) for k in keys)] for i in dens])
        w('curves.tsv', ['id', 'curve', *(f'{n:.0f}' for n in NS)], [[i, c, *('%.6g' % x for x in N[i][c])] for i in dens for c in CURVES if N[i].get(c) is not None])
        print(len(dens), 'densities,', len(members), 'rows')
