"""Mesh limit of the histogram bound in bayes.csv: (hist - any) is fitted by a + b/sqrt(m) over batches with different seeds.
Usage: python3 mesh.py path/to/so_bayes"""
import subprocess, sys
import numpy as np
for a, s in [("2.5", "2"), ("2.75", "3"), ("3", "4"), ("3.25", "6")]:
    pts, anyv = [], []
    for m, runs in [(32, 120), (64, 60), (128, 30), (256, 12)]:
        for seed in range(4):
            r = subprocess.run([sys.argv[1], str(m), "420", str(runs), str(1000*m+seed), a, s, "1"], capture_output=True, text=True).stdout.split(",")
            pts.append((m, float(r[8])-float(r[6]))); anyv.append((float(r[6]), runs))
    m = np.array([p[0] for p in pts]); d = np.array([p[1] for p in pts])
    w = np.array([{32: 1, 64: .7, 128: .5, 256: .32}[k] for k in m])   # rough weights, square roots of the lengths simulated
    X = np.c_[np.ones(len(m)), m**-.5]; c = np.linalg.lstsq(X*w[:, None], d*w, rcond=None)[0]; res = (d-X@c)*w
    cov = np.linalg.inv((X*w[:, None]).T@(X*w[:, None]))*res.var(ddof=2)
    v = np.array([x for x, _ in anyv]); W = np.array([x for _, x in anyv]); av = (v*W).sum()/W.sum(); se = np.sqrt((W*(v-av)**2).sum()/W.sum()/(len(v)-1))
    means = " ".join(f"m={k}:{d[m==k].mean():.4f}" for k in (32, 64, 128, 256))
    print(f"a={a} s={s} any={av:.4f}({se:.4f}) hist-any {means} limit={c[0]:.4f}({cov[0,0]**.5:.4f}) slope={c[1]:.3f} hist limit={av+c[0]:.4f}", flush=True)
