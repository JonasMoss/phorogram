"""Means, covariances and tables from the files of run.py. By an AI agent.

    python3 summary.py PART DIR PARTS ...   # writes results/PART.npz and results/PART.tsv from the files of these parts of jobs.py, which all lie in DIR/main, DIR/choice or DIR/vary
                                            # stops if a run is missing, has the wrong number of samples or was made by other code than now

PART.npz: id, n, count, rules, par (the constants, or None), and for each density and n: mean, median and covariance matrix of the loss, mean number of bins, seconds, failures.
The losses of `domain` are also kept sample by sample (loss, and where: the id and n), since twins are compared on the same samples.
PART.tsv: Q = mean loss / V_n for each density, n and rule, and n times the mean loss for the uniform density."""
import json, os, sys
import numpy as np
from lib import HERE
import bench
from jobs import jobs
from run import code
with open(os.path.join(HERE, 'f2.json')) as f: EXACT = json.load(f)


def unit(id, n):
    "V_n, or 1/n for the uniform density"
    if id.startswith('new-'):
        with open(os.path.join(HERE, 'new.json')) as f: return json.load(f)[id]['V'][str(n)]
    v = bench.curve(id, 'V')[round(2 * np.log10(n) - 4)]; return v if v > 0 else 1 / n


def shift(id):
    "what to add to each loss of run.py, which took the integral of f^2 with 7 digits. See the corrections in SPEC.md"
    return 0. if id.startswith('new-') else EXACT[id] - bench.numbers(id)['f2']


def collect(out, parts):
    now, F = code(), {}
    for p in parts:
        for n, count, first, opt, ids in jobs(p):
            for id in ids: d = 'choice' if '--rules' in opt else 'vary' if opt else 'main'; id = id.split(':')[-1]; F.setdefault((id, n), []).append((first, count, f'{out}/{d}/{id}.{n}.{first}.npz'))
    for key in sorted(F, key=lambda k: (k[1], k[0])):
        Z = []
        for first, count, f in sorted(F[key]):
            z = np.load(f); Z.append(z)
            if str(z['code']) != now: raise SystemExit(f'{f} was made by other code')
            if len(z['loss']) != count: raise SystemExit(f'{f} has {len(z["loss"])} samples and not {count}')
        L, K, S = (np.concatenate([z[k] for z in Z]) for k in ('loss', 'bins', 'time')); L = L + shift(key[0]); yield key, Z[0]['rules'], Z[0]['par'], L, K, S


if __name__ == '__main__':
    part, rows, rules, par = sys.argv[1], [], None, None
    for (id, n), r, p, L, K, S in collect(sys.argv[2], sys.argv[3:]):
        if rules is None or len(r) > len(rules): rules, par = r, p
        rows.append((id, n, r, p, L, K, S))
    k = len(rules); N = len(rows); A = {q: np.full((N, k), np.nan, t) for q, t in (('mean', float), ('median', float), ('bins', np.float32), ('seconds', np.float32), ('failures', np.float32))}; C = np.full((N, k, k), np.nan, np.float32); key = [*zip(rules, par)]
    for i, (id, n, r, p, L, K, S) in enumerate(rows):
        j = np.array([key.index(q) for q in zip(r, p)]); u = unit(id, n); A['mean'][i, j] = L.mean(0); A['median'][i, j] = np.median(L, 0); A['seconds'][i, j] = S.mean(0); A['failures'][i, j] = (K < 0).sum(0); A['bins'][i, j] = np.where(K < 0, 1, K).mean(0)
        C[np.ix_([i], j, j)] = np.cov(L.T / u)[None]                     # in the unit V_n^2
    os.makedirs(HERE + '/results', exist_ok=True); un = np.array([unit(r[0], r[1]) for r in rows])
    twin = [r for r in rows if r[0].startswith('domain-') and part[0] in '12']; A['loss'] = np.concatenate([r[4].astype(np.float32) for r in twin]) if twin else np.zeros(0); A['where'] = np.array([f'{r[0]} {r[1]}' for r in twin for _ in r[4]])
    np.savez_compressed(f'{HERE}/results/{part}.npz', id=np.array([r[0] for r in rows]), n=np.array([r[1] for r in rows]), count=np.array([len(r[4]) for r in rows]), unit=un, rules=rules, par=par, cov=C, code=code(), **A)
    with open(f'{HERE}/results/{part}.tsv', 'w') as f:
        name = [str(r) if p == 'None' else f'{r}{p}'.replace(' ', '') for r, p in key]; print('id', 'n', 'samples', 'V_n', *name, sep='\t', file=f)
        for i, r in enumerate(rows): print(r[0], r[1], len(r[4]), f'{un[i]:.4g}', *('' if np.isnan(q) else f'{q:.3g}' for q in A['mean'][i] / un[i]), sep='\t', file=f)
    print(part, N, 'rows', 'failures', {int(r): int(x) for r, x in zip(rules, np.nansum(A['failures'], 0)) if x})
