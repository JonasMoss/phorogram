"""Run the rules on samples. By an AI agent.

    python3 run.py OUT n count first ID [ID ...]        # samples first, first+1, ... (count of them) of each density. One file OUT/ID.n.first.npz each, with the loss, the bins and the time of each rule and sample
    python3 run.py OUT n count first ID ... --rules 2,3,4,5,102
    python3 run.py OUT n count first ID ... --vary      # the constants of our own rules at half and at double their value

The seed of a sample is [10001, the first 8 bytes of the SHA-256 of the parts of the density as JSON, n, number of the sample]. 10001 stands for version 1.0.1 of the benchmark.
So the two entries of `domain` with the same density and another domain get the same samples. A file that exists is not made again."""
import hashlib, json, os, sys, time
import numpy as np
from lib import HERE, NAMES, PAR, check, fit
import bench
from curves import grid
from parts import Density
from tags import Table
VARY = [(10, None), (11, None), (12, None), (16, None), (18, None), (10, (.2, 2.)), (10, (.8, 2.)), (10, (.4, 1.)), (10, (.4, 4.)), (11, (.2,)), (11, (.8,)), (12, (.5,)), (12, (2.,)), (16, (3., 2.)), (16, (12., 2.)), (16, (6., 1.)), (16, (6., 4.)),
        (18, (.45, 16., .01)), (18, (1., 16., .01)), (18, (.9, 8., .01)), (18, (.9, 32., .01)), (18, (.9, 16., .005)), (18, (.9, 16., .02))]


def seed(m, n, i): return [10001, int.from_bytes(hashlib.sha256(json.dumps(m.spec).encode()).digest()[:8], 'big'), n, i]
def one_bin(domain, x): a, b = {'I': (0., 1.), 'H': (0., x[-1]), 'R': (x[0], x[-1])}[domain]; return np.array([a, b]), np.array([1 / (b - a)])
def load(name):
    "(density, integral of its square). name: an id of the benchmark, or FILE:id for the new densities"
    if ':' not in name: return bench.density(name), bench.numbers(name)['f2']
    file, id = name.split(':')
    with open(file) as f: d = json.load(f)[id]
    return Density(d['domain'], *d['parts']), d['f2']


def tables(m, n):
    "for the references: about 64 candidate cuts per natural length, at least 4000 and at most 200000, and 24000 points to interpolate F"
    t = Table(m); y = np.where(np.isfinite(t.w * t.theta), t.w * t.theta, 0); T = np.cumsum(y) * n**(1 / 3); out = []
    for M in (int(np.clip(64 / .6 * T[-1], 4000, 200000)), 24000): x = grid(m, t, M); out.append((x, m.cdf(x), np.interp(x, t.x, T)))
    if n < 300: out[0][2][:] = 0                     # no limit on the length of a bin
    return out


def code():
    "hash of all files that decide a loss"
    h = hashlib.sha256()
    for p in ('rules.cpp', 'pmden.hpp', 'lib.py', 'run.py', '../sim/treepilot/pilot.hpp', '../../forest/sim/learn.py', '../../forest/sim/widths.py', '../benchmark/VERSION'):
        with open(os.path.join(HERE, p), 'rb') as f: h.update(hashlib.sha256(f.read()).digest())
    return h.hexdigest()[:16]


def study(m, f2, n, samples, todo):
    "loss, bins (-1: the rule failed or took more than a minute, and got the loss of one bin) and seconds"
    L, K, S = (np.zeros((len(samples), len(todo)), np.float32) for _ in range(3)); L = L.astype(float); tab = tables(m, n) if any(r > 100 for r, _ in todo) else None
    for i, s in enumerate(samples):
        x = np.sort(m.sample(n, seed(m, n, s)))
        for j, (r, par) in enumerate(todo):
            t = time.perf_counter(); 
            try: o = fit(r, x, m.domain, par, tab[r - 101] if r > 100 else None)
            except Exception as e: o = None; print('error in rule', r, 'sample', s, repr(e), file=sys.stderr)
            S[i, j] = time.perf_counter() - t; bad = o is None or not check(x, *o) or n <= 1e5 and S[i, j] > 60
            if bad: o = one_bin(m.domain, x)
            L[i, j] = m.loss(*o, f2); assert np.isfinite(L[i, j]), (r, n, s); K[i, j] = -1 if bad else np.count_nonzero(np.diff(o[1])) + 1
    return L, K, S


if __name__ == '__main__':
    a = sys.argv[1:]; todo = [(r, None) for r in NAMES]
    if '--vary' in a: a.remove('--vary'); todo = VARY
    if '--rules' in a: i = a.index('--rules'); todo = [(int(r), None) for r in a[i + 1].split(',')]; del a[i:i + 2]
    out, n, count, first, ids = a[0], int(float(a[1])), int(a[2]), int(a[3]), a[4:]; os.makedirs(out, exist_ok=True)
    if n > 2e5: todo = [q for q in todo if q[0] != 8]
    for id in ids:
        file = f"{out}/{id.split(':')[-1]}.{n}.{first}.npz"
        if os.path.exists(file): continue
        t = time.time(); L, K, S = study(*load(id), n, range(first, first + count), todo)
        np.savez(file[:-4] + '.tmp.npz', rules=np.array([r for r, _ in todo]), par=np.array([str(p) for _, p in todo]), loss=L, bins=K, time=S, code=code()); os.replace(file[:-4] + '.tmp.npz', file); print(id, n, first, f'{time.time() - t:.1f}s', flush=True)
