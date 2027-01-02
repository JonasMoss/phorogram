"""The runs of jobs.py on Modal, one container per job. By an AI agent.

    modal run modal_app.py --out OUT --parts 1b,1c [--most 100]

It writes the same files as jobs.py to OUT, skips those that exist, and refuses a container whose code has another hash. The code is compiled in each container for its own processor,
so the last digits of a loss can differ from those of another machine."""
import os, subprocess, sys
import modal
REPO = '/repo'; NEED = ('oracle/comparison', 'oracle/benchmark', 'oracle/sim/treepilot', 'forest/sim')
image = modal.Image.debian_slim(python_version='3.13').apt_install('g++').pip_install('numpy==2.5.3', 'scipy==1.18.1')
if modal.is_local():
    HERE = os.path.dirname(os.path.abspath(__file__)); top = os.path.join(HERE, '../..')
    for p in NEED: image = image.add_local_dir(os.path.join(top, p), f'{REPO}/{p}', ignore=['**/*.so', '**/__pycache__', '**/*.npz', '**/*.html', '**/*.csv'])
app = modal.App('histogram-comparison', image=image)


def work(job, repo=REPO, out='/tmp/out'):
    "one job of jobs.py. Returns its files by name, and what it said"
    n, count, first, opt, ids = job; d = out + '/' + ('choice' if '--rules' in opt else 'vary' if opt else 'main'); ids = [i.replace('HERE', repo + '/oracle/comparison', 1) if ':' in i else i for i in ids]
    p = subprocess.run([sys.executable, repo + '/oracle/comparison/run.py', d, str(n), str(count), str(first), *ids, *opt], env={**os.environ, 'OMP_NUM_THREADS': '1', 'OPENBLAS_NUM_THREADS': '1'}, capture_output=True, text=True)
    if p.returncode: raise RuntimeError(p.stderr[-1500:])
    files = {}
    for i in ids:
        name = f"{i.split(':')[-1]}.{n}.{first}.npz"
        with open(f'{d}/{name}', 'rb') as f: files[os.path.basename(d) + '/' + name] = f.read()
        os.remove(f'{d}/{name}')
    return files, p.stderr


@app.function(cpu=1.0, memory=2048, timeout=2 * 3600, retries=1)
def go(job): return work(job)


def todo(parts, out):
    from jobs import jobs
    from lib import HERE as here
    J = []
    for p in parts:
        for n, count, first, opt, ids in jobs(p):
            d = 'choice' if '--rules' in opt else 'vary' if opt else 'main'; ids = [i for i in ids if not os.path.exists(f"{out}/{d}/{i.split(':')[-1]}.{n}.{first}.npz")]
            if ids: J.append((n, count, first, list(opt), [i.replace(here, 'HERE', 1) for i in ids]))
    return J


def keep(out, files, now):
    import io
    import numpy as np
    for name, b in files.items():
        if str(np.load(io.BytesIO(b))['code']) != now: raise SystemExit('a container has other code: ' + name)
        f = os.path.join(out, name); os.makedirs(os.path.dirname(f), exist_ok=True)
        with open(f + '.tmp', 'wb') as g: g.write(b)
        os.replace(f + '.tmp', f)


@app.local_entrypoint()
def main(out: str, parts: str, most: int = 100):
    sys.path.insert(0, HERE); from run import code
    now, J = code(), todo(parts.split(','), out); print(len(J), 'jobs', flush=True); done = bad = 0; go.update_autoscaler(max_containers=most)
    for r in go.map(J, order_outputs=False, return_exceptions=True):
        if isinstance(r, Exception): bad += 1; print('FAILED', repr(r)[:800], flush=True); continue
        keep(out, r[0], now); done += 1
        if r[1]: print('said', r[1][-400:], flush=True)
        if done % 20 == 0: print(done, 'done', flush=True)
    print('done', done, 'failed', bad)
