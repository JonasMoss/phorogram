"""Means, covariances and tables from the files of run.py. By an AI agent.

    python3 summary.py PART DIR ...         # writes results/PART.npz and results/PART.tsv from all files in the directories

PART.npz: id, n, count, rules, par (the constants, or None), and for each density and n: mean, median and covariance matrix of the loss, mean number of bins, seconds, failures.
PART.tsv: Q = mean loss / V_n for each density, n and rule, and n times the mean loss for the uniform density."""
import glob, os, re, sys
import numpy as np
from lib import HERE
import bench


def unit(id, n):
    "V_n, or 1/n for the uniform density"
    if id.startswith('new-'):
        import json
        with open(os.path.join(HERE, 'new.json')) as f: return json.load(f)[id]['V'][str(n)]
    v = bench.curve(id, 'V')[round(2 * np.log10(n) - 4)]; return v if v > 0 else 1 / n


def collect(dirs):
    F = {}
    for d in dirs:
        for f in glob.glob(d + '/*.npz'):
            m = re.fullmatch(r'(.+)\.(\d+)\.(\d+)\.npz', os.path.basename(f))
            if m: F.setdefault((m[1], int(m[2])), []).append((int(m[3]), f))
    for key in sorted(F, key=lambda k: (k[1], k[0])):
        Z = [np.load(f) for _, f in sorted(F[key])]; L, K, S = (np.concatenate([z[k] for z in Z]) for k in ('loss', 'bins', 'time')); yield key, Z[0]['rules'], Z[0]['par'], L, K, S


if __name__ == '__main__':
    part, rows, rules, par = sys.argv[1], [], None, None
    for (id, n), r, p, L, K, S in collect(sys.argv[2:]):
        if rules is None or len(r) > len(rules): rules, par = r, p
        rows.append((id, n, r, p, L, K, S))
    k = len(rules); N = len(rows); A = {q: np.full((N, k), np.nan, t) for q, t in (('mean', float), ('median', float), ('bins', np.float32), ('seconds', np.float32), ('failures', np.float32))}; C = np.full((N, k, k), np.nan, np.float32); key = [*zip(rules, par)]
    for i, (id, n, r, p, L, K, S) in enumerate(rows):
        j = np.array([key.index(q) for q in zip(r, p)]); u = unit(id, n); A['mean'][i, j] = L.mean(0); A['median'][i, j] = np.median(L, 0); A['seconds'][i, j] = S.mean(0); A['failures'][i, j] = (K < 0).sum(0); A['bins'][i, j] = np.where(K < 0, 1, K).mean(0)
        C[np.ix_([i], j, j)] = np.cov(L.T / u)[None]                     # in the unit V_n^2
    os.makedirs(HERE + '/results', exist_ok=True); un = np.array([unit(r[0], r[1]) for r in rows])
    np.savez_compressed(f'{HERE}/results/{part}.npz', id=np.array([r[0] for r in rows]), n=np.array([r[1] for r in rows]), count=np.array([len(r[4]) for r in rows]), unit=un, rules=rules, par=par, cov=C, **A)
    with open(f'{HERE}/results/{part}.tsv', 'w') as f:
        name = [str(r) if p == 'None' else f'{r}{p}'.replace(' ', '') for r, p in key]; print('id', 'n', 'samples', 'V_n', *name, sep='\t', file=f)
        for i, r in enumerate(rows): print(r[0], r[1], len(r[4]), f'{un[i]:.4g}', *('' if np.isnan(q) else f'{q:.3g}' for q in A['mean'][i] / un[i]), sep='\t', file=f)
    print(part, N, 'rows', 'failures', {int(r): int(x) for r, x in zip(rules, np.nansum(A['failures'], 0)) if x})
