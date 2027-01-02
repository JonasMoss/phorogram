"""The table of problems by rules, the regrets and the advice, by "Reporting" in SPEC.md. By an AI agent.

    python3 advice.py          # writes results/problems.tsv (Q of each problem, n and rule, and the worst density) and prints the largest regrets
    python3 advice.py new      # the same for the 100 new densities, from results/na.npz, nb.npz and nc.npz

Q of a series is the geometric mean over its densities, and Q of a problem the mean over its series. `composite` is one series. Controls, near misses, `trap` and densities with V_n=0 are left out.
Regret is Q over the least Q of rules 1 to 18. The advice is the rule with the least largest regret over problems and n=10^3, 10^4, 10^5.
Rules 19 and 20 are averages, and are listed apart."""
import csv, sys
import numpy as np
from lib import HERE, NAMES
import bench
NS = (10**3, 10**4, 10**5); ONE = range(1, 19)


def load(parts):
    "(id, n) -> Q by rule, from the runs of all rules"
    Q = {}
    for p in parts:
        Z = np.load(f'{HERE}/results/{p}.npz'); r = [int(k) for k in Z['rules']]
        for i, (id, n) in enumerate(zip(Z['id'], Z['n'])):
            q = Z['mean'][i] / Z['unit'][i]
            if not np.isnan(q[r.index(17)]): Q[str(id), int(n)] = dict(zip(r, q))
    return Q


def problems(Q):
    "(problem, n) -> (Q by rule, worst Q by rule, densities)"
    S, out = {}, {}
    for r in bench.read('members.tsv'):
        if r['role'] not in ('series', 'composite') or r['problem'] == 'trap' or max(bench.curve(r['id'], 'V')) == 0: continue
        S.setdefault(r['problem'], {}).setdefault('all' if r['problem'] == 'composite' else r['series'], []).append(r['id'])
    for p, s in S.items():
        for n in (100, *NS, 10**6):
            ids = [i for v in s.values() for i in v]
            if not all((i, n) in Q for i in ids): continue
            R = [k for k in NAMES if not np.isnan(Q[ids[0], n].get(k, np.nan))]
            out[p, n] = ({k: float(np.mean([np.exp(np.mean([np.log(Q[i, n][k]) for i in v])) for v in s.values()])) for k in R}, {k: max(ids, key=lambda i: Q[i, n][k]) for k in R}, len(ids))
    return out


def regrets(table):
    "rule -> {(problem, n): regret}, for n in NS"
    out = {}
    for (p, n), (q, *_) in table.items():
        if n in NS: m = min(q[k] for k in ONE); [out.setdefault(k, {}).__setitem__((p, n), q[k] / m) for k in q]
    return out


def show(G):
    print('rule, largest regret over problems and n, where, and the geometric mean of the regrets')
    for k in sorted((k for k in G if k < 100), key=lambda k: max(G[k].values())): w = max(G[k], key=G[k].get); print(f'{k:>3} {NAMES[k]:<26}{max(G[k].values()):9.3g}  {w[0]} {w[1]:<8} {np.exp(np.mean(np.log([*G[k].values()]))):6.3g}{"  (average of histograms, not a candidate)" if k > 18 else ""}')
    print('advice:', NAMES[min(ONE, key=lambda k: max(G[k].values()))])


if __name__ == '__main__':
    if 'new' in sys.argv:
        Q = load(('na', 'nb', 'nc')); T = {}
        for d in 'IHR':
            for n in (100, *NS): ids = [i for i, m in Q if m == n and i.startswith(f'new-{d}-')]; T[f'new, {d}', n] = ({k: float(np.exp(np.mean([np.log(Q[i, n][k]) for i in ids]))) for k in NAMES}, {k: max(ids, key=lambda i: Q[i, n][k]) for k in NAMES}, len(ids))
        name = 'new-problems'
    else: Q = load([p for p in ('1a', '1b', '1c', '1e', '2a', '2b', '2c', '2e')]); T = problems(Q); name = 'problems'
    with open(f'{HERE}/results/{name}.tsv', 'w') as f:
        w = csv.writer(f, delimiter='\t', lineterminator='\n'); w.writerow(['problem', 'n', 'densities', 'number', *NAMES])
        for (p, n), (q, b, c) in sorted(T.items()): w.writerow([p, n, c, 'Q', *(f'{q[k]:.3g}' if k in q else '' for k in NAMES)]); w.writerow([p, n, c, 'worst Q', *(f'{Q[b[k], n][k]:.3g}' if k in q else '' for k in NAMES)]); w.writerow([p, n, c, 'worst density', *(b.get(k, '') for k in NAMES)])
    show(regrets(T))
