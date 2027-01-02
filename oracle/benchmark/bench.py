"""Load the benchmark.

    from bench import select, density, numbers, curve
    for r in select('poles', series='end'):            # rows of members.tsv
        m = density(r['id']); x = m.sample(1000, [1, 7]); numbers(r['id'])['J']; curve(r['id'], 'V')

    select('log-poles', version=2)                     # version 2 and everything before it. Without `version` only version 1
    units('pole-end-0.25', 'U3'); tags('pole-end-0.25')['F2']          # version 2: units for splines and kernels, and tags, for the densities of both versions
    m.sample(1000, seed(m, 1000, 7))                   # the seventh sample of size 1000. The same for every study

    python3 bench.py        prints the hash of the files of each version, and fails if a frozen one has changed
"""
import csv, functools, hashlib, json, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [os.path.join(HERE, 'v2'), HERE]
from parts import Density
import parts2             # the kinds of version 2
FILES = ['catalogue.json', 'members.tsv', 'numbers.tsv', 'curves.tsv', 'coverage.tsv', 'vectors.tsv', 'parts.py']
FILES2 = ['catalogue.json', 'members.tsv', 'tags.tsv', 'units.tsv', 'knots.json', 'numbers.tsv', 'curves.tsv', 'parts2.py', 'units.py', 'loss.py']
NS = 10**np.linspace(2, 6, 9)


@functools.cache
def read(name):
    with open(os.path.join(HERE, name)) as f: return json.load(f) if name.endswith('.json') else list(csv.DictReader(f, delimiter='\t'))


def value(s):
    "a cell of a table as a number, a truth value, a list or a text. None if empty"
    if s in ('True', 'False', ''): return {'True': True, 'False': False, '': None}[s]
    if s[0] in '[{': return json.loads(s)
    try: return float(s)
    except ValueError: return s


@functools.cache
def numbers(id): return next({k: value(v) for k, v in r.items()} for r in read('numbers.tsv') + read('v2/numbers.tsv') if r['id'] == id)
def curve(id, name):
    "V, E, Emin, D, G, ratio or s_n at n = 10^2, 10^2.5, ..., 10^6. None if it is not defined"
    for r in read('curves.tsv') + read('v2/curves.tsv'):
        if r['id'] == id and r['curve'] == name: return np.array([float(x) for x in list(r.values())[2:]])
def density(id): d = entry(id); return Density(d['domain'], *d['parts'])
def entry(id):
    for name in ('catalogue.json', 'v2/catalogue.json'):
        if id in read(name): return read(name)[id]
    raise KeyError(id)


@functools.cache
def tags(id): return next({k: value(v) for k, v in r.items()} for r in read('v2/tags.tsv') if r['id'] == id)
@functools.cache
def table():
    T = {}
    for r in read('v2/units.tsv'): T.setdefault(r['id'], {})[r['unit']] = np.array([float(x) for x in list(r.values())[2:]])
    return T
def units(id, name=None):
    "the least mean loss at n = 10^2, 10^2.5, ..., 10^6 of: V bins, P1 P3 separate pieces, U1 U3 splines (each with free knots), E1 E3 splines on equal cells, K one bandwidth, Kopen the same without reflection"
    return table()[id] if name is None else table()[id][name]
def seed(m, n, i):
    "for sample number i of size n. The 10001 names this stream of samples. It is not the version, and it stays"
    return [10001, int.from_bytes(hashlib.sha256(json.dumps(m.spec).encode()).digest()[:8], 'big'), n, i]


def select(problem, domain=None, role=None, series=None, special=False, version=1):
    "the rows of a problem, in this version and all before it. Densities that change with n are left out, unless special=True. Then each is for its own n only"
    rows = read('members.tsv') + (read('v2/members.tsv') if version >= 2 else [])
    return [r for r in rows if r['problem'] == problem and (role is None or r['role'] == role) and (series is None or r['series'] == series) and (domain is None or entry(r['id'])['domain'] == domain)
            and (special or not entry(r['id'])['special'])]


def digest(version=1):
    "the hash of version 2 covers that of version 1"
    h = hashlib.sha256(b'' if version == 1 else digest(1).encode()); here = HERE if version == 1 else os.path.join(HERE, 'v2')
    for name in (FILES if version == 1 else FILES2) + sorted('cards/' + c for c in os.listdir(os.path.join(here, 'cards'))):
        with open(os.path.join(here, name), 'rb') as f: h.update(name.encode() + b'\0' + hashlib.sha256(f.read()).digest())
    return h.hexdigest()


if __name__ == '__main__':
    bad = False
    for v, name in ((1, 'VERSION'), (2, 'v2/VERSION')):
        if not os.path.exists(os.path.join(HERE, name)): print(f'version {v} is not frozen'); continue
        with open(os.path.join(HERE, name)) as f: version, frozen = f.read().split()
        same = digest(v) == frozen; bad |= not same; print(digest(v), f'is version {version}' if same else f'differs from version {version}, {frozen}')
    sys.exit(bad)
