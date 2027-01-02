"""All runs of one part, on four processes. By an AI agent.

    python3 jobs.py PART OUT [--hours 1.9]      # stops giving out work after that time. The same command goes on where it stopped
    python3 jobs.py PART OUT --list

Parts: 1a 1b 1c 1d 1e  round 1, [0,1]:  n=10^2 and 10^3, 10^4, 10^5, trap and equal-choice, 10^6
       2a 2b 2c 2e     round 2, [0,inf) and the line, in the same way
       va vb           the constants at half and double, n=10^3 and 10^4
       na nb nc        the new densities, n=10^2 and 10^3, 10^4, 10^5"""
import json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from lib import HERE
import bench
MILLION = 'onset turns hidden place poles roughness tails'.split()


def jobs(part):
    "lists of (n, count, first, options, ids)"
    cat = bench.read('catalogue.json'); rd = {'1': 'I', '2': 'HR'}.get(part[0]); plain = [k for k, c in cat.items() if not c['special'] and (rd is None or c['domain'] in rd)]
    if part[0] == 'n':
        with open(os.path.join(HERE, 'new.json')) as f: plain = [f'{HERE}/new.json:{k}' for k in json.load(f)]
    J = []
    def add(ids, n, count, first=0, opt=(), pack=1): J.extend((n, count, first, tuple(opt), tuple(ids[i:i + pack])) for i in range(0, len(ids), pack))
    if part[0] == 'v': add(plain, {'a': 1000, 'b': 10000}[part[1]], {'a': 100, 'b': 25}[part[1]], opt=['--vary'], pack=4); return J
    if part[1] == 'a': add(plain, 100, 400, pack=4); add(plain, 1000, 400, pack=2)
    if part[1] == 'b': add(plain, 10000, 100, pack=2)
    if part[1] == 'c': add(plain, 100000, 24)
    if part == '1d':
        for k in cat:
            if cat[k]['special']: n = round(10**float(k.split('-')[2][1:])); add([k], n, 400 if n < 4000 else 100 if n < 40000 else 24 if n < 400000 else 10)
        ids = [r['id'] for r in bench.select('equal-choice')]
        for n, blocks, c in ((1000, 4, 1000), (10000, 4, 1000), (100000, 4, 250)):
            for b in range(blocks): add(ids, n, c, b * c, ['--rules', '2,3,4,5,102'])
    if part[1] == 'e': need = {r['id'] for p in MILLION for r in bench.select(p)}; add([k for k in plain if k in need], 1000000, 10)
    return J


if __name__ == '__main__':
    part, out = sys.argv[1:3]; J = jobs(part); hours = float(sys.argv[sys.argv.index('--hours') + 1]) if '--hours' in sys.argv else 1e9; end = time.time() + 3600 * hours; bad = []
    if '--list' in sys.argv: print(part, len(J), 'jobs', sum(len(j[4]) * j[1] for j in J), 'samples'); print(*J[:3], sep='\n'); sys.exit()
    env = {**os.environ, 'OMP_NUM_THREADS': '1', 'OPENBLAS_NUM_THREADS': '1', 'MKL_NUM_THREADS': '1'}; os.makedirs(out, exist_ok=True); skipped = 0
    def go(j):
        global skipped
        if time.time() > end: skipped += 1; return
        n, count, first, opt, ids = j; d = os.path.join(out, 'choice' if '--rules' in opt else 'vary' if opt else 'main')
        p = subprocess.run([sys.executable, os.path.join(HERE, 'run.py'), d, str(n), str(count), str(first), *ids, *opt], env=env, capture_output=True, text=True)
        if p.stderr and not p.returncode: print('said', j, p.stderr[-600:], flush=True)
        if p.returncode: bad.append(j); print('FAILED', j, p.stderr[-600:], flush=True)
    with ThreadPoolExecutor(4) as ex: list(ex.map(go, J))
    print('part', part, 'jobs', len(J), 'failed', len(bad), 'left for later', skipped)
