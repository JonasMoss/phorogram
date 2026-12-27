"""Summarize the output of ./family. python3 summary.py DIR writes results.csv and lambda.csv here, prints checks.

results.csv: for each run, rule and method the row with the best lambda, and for a data-only rule also the loss on the
run `fresh` with the lambda chosen on `main`. diff: loss minus that of the string (s:0) by the same method, paired by path.
lambda.csv: the run `main` for all lambda.
"""
import sys
from pathlib import Path
import numpy as np

D, HERE = Path(sys.argv[1]), Path(__file__).parent
RUNS = {"main": (64, 64, 1), "fresh": (64, 64, 2), "m16": (16, 64, 3), "m256": (256, 64, 4), "m1024": (1024, 64, 7),
        "L90": (64, 90.5, 5), "L256": (64, 256, 6)}
se = lambda x: x.std(ddof=1) / len(x) ** .5
out = ["run,mesh,L,seed,samples,rule,method,lambda,loss,se,diff,se_diff,bins"]
lam = ["rule,method,lambda,loss,se,bins"]
chosen = {}
for run, (r, L, seed) in RUNS.items():
    cols = [c.split(",") for c in Path(f"{D}/{run}.bin.cols").read_text().split("\n")[:-1]]
    A = np.fromfile(f"{D}/{run}.bin").reshape(-1, len(cols), 2)
    X, bins, n = A[:, :, 0], A[:, :, 1].mean(0), len(A)
    m = X.mean(0)
    best = {}
    for j, (rule, meth, _) in enumerate(cols):
        if (rule, meth) not in best or m[j] < m[best[rule, meth]]:
            best[rule, meth] = j
    if run == "main":
        chosen = dict(best)
        lam += [f"{','.join(c)},{m[j]:.4f},{se(X[:, j]):.4f},{bins[j]:.3f}" for j, c in enumerate(cols)]
    if run == "fresh":
        assert set(best) == set(chosen)
        best = chosen
    for (rule, meth), j in best.items():
        d = X[:, j] - X[:, best["s:0", meth]]
        out.append(f"{run},1/{r},{L},{seed},{n},{rule},{meth},{cols[j][2]},{m[j]:.4f},{se(X[:, j]):.4f},"
                   f"{d.mean():.5f},{se(d):.5f},{bins[j]:.3f}")
        if meth != "subtree" and cols[j][2] == "27":
            print("best lambda at the edge:", run, rule, meth)
    z = {c[0]: j for j, c in enumerate(cols) if c[1:] == ["prune", "0"]}
    for g in ("s:0.125", "s:0.25", "s:0.375", "s:0.5", "s:0.75", "s:1", "s:1.5", "s:2", "s:-0.125"):
        if g in z:
            e = np.abs(A[:, z[g]] - A[:, z["s:0"]]).max(1)
            print(f"{run}: {g} at lambda=0, paths where loss or bin count differs from the string: {(e > 1e-9).sum()} of {n}")
(HERE / "results.csv").write_text("\n".join(out) + "\n")
(HERE / "lambda.csv").write_text("\n".join(lam) + "\n")
