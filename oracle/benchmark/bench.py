"""Load the benchmark.

    from bench import select, density, numbers, curve
    for r in select('poles', series='end'):            # rows of members.tsv
        m = density(r['id']); x = m.sample(1000, [1, 7]); numbers(r['id'])['J']; curve(r['id'], 'V')

    python3 bench.py        prints the hash of the files, and fails if they are not the frozen version in the file VERSION
"""
import csv, functools, hashlib, json, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from parts import Density
FILES = ['catalogue.json', 'members.tsv', 'numbers.tsv', 'curves.tsv', 'coverage.tsv', 'vectors.tsv', 'parts.py']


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
def numbers(id): return next({k: value(v) for k, v in r.items()} for r in read('numbers.tsv') if r['id'] == id)
def curve(id, name):
    "V, E, Emin, D, G, ratio or s_n at n = 10^2, 10^2.5, ..., 10^6. None if it is not defined"
    for r in read('curves.tsv'):
        if r['id'] == id and r['curve'] == name: return np.array([float(x) for x in list(r.values())[2:]])
def density(id): d = read('catalogue.json')[id]; return Density(d['domain'], *d['parts'])


def select(problem, domain=None, role=None, series=None, special=False):
    "the rows of a problem. Densities that change with n are left out, unless special=True. Then each is for its own n only"
    cat = read('catalogue.json')
    return [r for r in read('members.tsv') if r['problem'] == problem and (role is None or r['role'] == role) and (series is None or r['series'] == series) and (domain is None or cat[r['id']]['domain'] == domain)
            and (special or not cat[r['id']]['special'])]


def digest():
    h = hashlib.sha256()
    for name in FILES + sorted('cards/' + c for c in os.listdir(os.path.join(HERE, 'cards'))):
        with open(os.path.join(HERE, name), 'rb') as f: h.update(name.encode() + b'\0' + hashlib.sha256(f.read()).digest())
    return h.hexdigest()


if __name__ == '__main__':
    with open(os.path.join(HERE, 'VERSION')) as f: version, frozen = f.read().split()
    same = digest() == frozen; print(digest(), f'is version {version}' if same else f'differs from version {version}, {frozen}'); sys.exit(not same)
