"""Paired estimates and sampling errors for the continuous-height range DP.

Run without arguments for the stored experiment. Pass a solver executable
to reproduce all rows and write ranges.csv.gz in the working directory.
"""
import gzip
from pathlib import Path
import subprocess
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
# count, first seed, length, finest and coarsest ranges per unit time
RUNS = [(16384, 6100000, 32, 16, 8), (4096, 6200000, 32, 32, 16),
        (1024, 6300000, 32, 64, 32), (256, 6400000, 32, 128, 64),
        (16384, 6500000, 48, 16, 16)]
GAMMA = 0.58259715794


def reproduce(executable):
    subprocess.run([executable, "--check"], check=True)
    rows = []
    for args in RUNS:
        result = subprocess.check_output([executable, *map(str, args)])
        header, *body = result.splitlines()
        rows.extend(sorted(body, key=lambda s: tuple(map(int, s.split(b",")[:3]))))
    output = Path("ranges.csv.gz")
    output.write_bytes(gzip.compress(b"\n".join([header, *rows, b""]), mtime=0))
    return output


def load(path):
    data = np.loadtxt(path, delimiter=",", skiprows=1)
    assert data.shape[1] == 9 and np.isfinite(data).all()
    blocks = []
    total = 0
    for n, seed, T, fine, coarse in RUNS:
        pair = []
        for r in sorted({coarse, fine}):
            x = data[(seed <= data[:, 0]) & (data[:, 0] < seed+n) & (data[:, 2] == r)]
            x = x[x[:, 0].argsort()]
            assert np.array_equal(x[:, 0], np.arange(seed, seed+n))
            assert (x[:, 1] == T).all() and (x[:, 5:7] >= 0).all()
            assert (x[:, 5:7] <= T/np.array([T-10, T-20])).all()
            assert (x[:, 7] > 0).all() and (x[:, 8] <= T).all()
            pair.append(x[:, 3:7])  # range minus point, range, TV, central TV
            total += len(x)
        if len(pair) == 2:
            assert np.allclose(*(p[:, 1]-p[:, 0] for p in pair), atol=1e-10, rtol=0)
        blocks.append(pair)
    assert total == len(data)
    return blocks


def estimate(x):
    return x.mean(axis=0), x.var(axis=0, ddof=1)/len(x)


def show(label, mean, var):
    print(f"{label:>12}", *(f"{m:.7f} ({s:.7f})" for m, s in zip(mean, np.sqrt(var))))


def anchor():
    anchors = np.loadtxt(HERE.parent / "placement" / "multilevel.txt")[:4]
    assert np.array_equal(anchors[:, 0], [2, 4, 8, 16])
    phi = anchors[0, 1]-anchors[1:, 1].sum()
    phi_var = (anchors[:, 2]**2).sum()
    return phi, phi_var


def analyze(blocks):
    phi, phi_var = anchor()
    print(f"phi(16) = {phi:.7f} ({phi_var**.5:.7f})")
    print("columns: contrast with point grid, unadjusted cost, beta, central beta")
    base, *levels, longer = blocks
    m, v = estimate(base[-1])
    ml, vl = estimate(longer[-1])
    show("T=32 r=16", m, v)
    show("T=48 r=16", ml, vl)
    for pair, r in zip([base, *levels], [16, 32, 64, 128]):
        show(f"change to {r}", *estimate(pair[1]-pair[0]))

    # Weight the base runs by the lengths of their observation windows.
    # Other levels and the archived grid estimate use independent seeds.
    w = np.array([22/60, 22/60, 22/60, 12/40])
    m, v = w*m+(1-w)*ml, w*w*v+(1-w)**2*vl
    m[0] += phi
    v[0] += phi_var
    print("columns: adjusted cost, unadjusted cost, beta, central beta")
    show("r=16", m, v)
    for pair, r in zip(levels, [32, 64, 128]):
        dm, dv = estimate(pair[1]-pair[0])
        m += dm
        v += dv
        show(f"r={r}", m, v)
        print(f"  c from TV = {2*GAMMA*m[2]:.7f} ({2*GAMMA*v[2]**.5:.7f})")
    # If the remaining bias scales as h^p the tail is the last
    # increment divided by 2^p - 1. Its sampling error is correlated
    # with the last estimate, which already includes this increment.
    print("Sensitivity only. No rate is proved for TV.")
    for p in (0.5, 0.75, 1, 1.25, 1.5):
        k = 1/(2**p-1)
        scale = np.array([1, 2*GAMMA])
        show(f"p={p:g} C,c", scale*(m+k*dm)[[0, 2]],
             scale**2*(v+(2*k+k*k)*dv)[[0, 2]])


if __name__ == "__main__":
    analyze(load(reproduce(sys.argv[1]) if len(sys.argv)>1 else HERE / "ranges.csv.gz"))
