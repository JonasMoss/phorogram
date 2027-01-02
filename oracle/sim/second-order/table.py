"""Tables from batches.txt: the constants of the local model, and D(f) from parts and from samples."""
import math
from collections import defaultdict
import numpy as np
loc, fin, pil = defaultdict(list), defaultdict(list), defaultdict(list)
head = None
for line in open("batches.txt"):
    t = line.split()
    if t[0] in "WPQ":
        g = int(t[4][2:]) if t[0] == "P" else 0
        loc[t[0], int(t[1]), float(t[2]), g].append((int(t[3]), *map(float, t[5 if g else 4:])))
    elif t[0] == "oracle" or ":" in t[0]:
        pil[t[0]].append(tuple(map(float, t[1:])))
    elif t[0].isdigit():
        fin[int(t[0]), int(t[1]), " ".join(t[2:-5])].append(tuple(map(float, t[-5:])))
def pool(rows, i):  # mean and standard error of batches (R, mean, se, mean, se)
    w = np.array([r[0] for r in rows]); m = np.array([r[i] for r in rows]); s = np.array([r[i + 1] for r in rows])
    return (w * m).sum() / w.sum(), math.sqrt(((w * s) ** 2).sum()) / w.sum()
E2 = [pool(v, 3) for k, v in loc.items() if k[0] in "WP"]
w = np.array([1 / s**2 for _, s in E2]); e2 = (w * [m for m, _ in E2]).sum() / w.sum(); se2 = w.sum() ** -.5
print(f"two ends 2e = {e2:.4f} +- {se2:.4f}")
C = 0.2198  # middle of the 95% interval of notes/brownian-constant.md, half width 0.0024
print("cost per natural length, two ends removed; then (cost - C) sqrt(m)")
CW = {}
for k in sorted(loc):
    if k[0] == "Q": continue
    m, s = pool(loc[k], 1); m -= e2 / k[2]
    if k[0] == "W": CW[k[1]] = m
    print(f"  {k[0]} m={k[1]} g={k[3]}: {m:.4f} +- {s:.4f}   {(m - C) * k[1]**.5:.3f} +- {s * k[1]**.5:.3f}")
print("critical point q = cost - C_m * length - 2e")
for k in sorted(loc):
    if k[0] == "Q":
        m, s = pool(loc[k], 1); print(f"  m={k[1]} U={k[2]:g}: {m - 2 * k[2] * CW[k[1]] - e2:.3f} +- {s:.3f}")
print("pilots in the local model: excess, se, share of the length with other bins")
for p, r in pil.items():
    a = np.array(r); print(f"  {p:10s} {a[:,0].mean():.5f} {math.sqrt((a[:,1]**2).sum())/len(a):.5f} {a[:,2].mean():.3f}")
cP, q = 0.06, -0.05
x = (np.arange(10**6) + .5) / 10**6
def dens(d):
    if d == 0: return .5 + x, 1 + 0 * x, 2.0, 1.0, 0.0
    if d == 1: return 3 * x * x, 6 * x, 3.0, 3.0, 0.0
    return 1 + .5 * np.sin(2 * np.pi * x), np.pi * np.cos(2 * np.pi * x), 2.0, 2.0, 2.0
print("density n  scaled loss  D from samples, se  (error from C not included: half width 0.0024 J n^(1/3))  paired Poisson - fixed n, times n^(1/3), se")
for d in range(3):
    f, df, ends, tv, crit = dens(d); J = ((f * abs(df)) ** (2 / 3)).mean(); f2 = (f * f).mean()
    print(f"density {d}: J = {J:.4f}, e ends {e2/2*ends:.3f}, mass {-f2:.3f}, discreteness {cP*tv:.3f}, critical {q*crit:.3f}, sum D = {e2/2*ends - f2 + cP*tv + q*crit:.3f}")
    keep = {}
    for n in (100, 300, 1000, 3000):
        v = fin.get((n, d, "oracle")); 
        if not v: continue
        v = [r for r in v]; p = fin[n, d, "poisson"]; v = v[:len(p)]
        R = sum(r[0] for r in v); m = sum(r[0] * r[1] for r in v) / R; sd = math.sqrt(sum(r[2] ** 2 for r in v) / len(v) / R)
        D = sum(r[0] * r[3] for r in p) / R; sD = math.sqrt(sum(r[4] ** 2 for r in p) / len(p) / R); z = n ** (1 / 3)
        print(f"  {n} {m:.4f} {(m - C*J)*z:.3f} {sd*z:.3f}   {D*z:.3f} {sD*z:.3f}"); keep[n] = m, sd
    if 300 in keep and 3000 in keep:
        a, b = keep[300], keep[3000]; u = 300 ** (-1 / 3) - 3000 ** (-1 / 3)
        print(f"  slope in n^(-1/3) from 300 to 3000, without C: {(a[0] - b[0]) / u:.3f} +- {math.hypot(a[1], b[1]) / u:.3f}")
print("rules: (loss - oracle) / oracle in percent, se")
names = ["spline", "spline*1.25", "poly", "poly*1.25", "kernel", "kernel*1.25", "line", "line*1.25", "equal cv"]
for d in range(4):
    for n in (500, 2000, 10000, 100000):
        v = fin.get((n, d, "oracle"))
        if not v or (n, d, "spline") not in fin: continue
        o = np.mean([r[1] for r in v]); print(f"  density {d} n={n} oracle {o:.3f}:", end="")
        for a in names:
            r = fin.get((n, d, a))
            if r: R = sum(y[0] for y in r); print(f" {a} {100*np.mean([y[3] for y in r])/o:.0f}({100*math.sqrt(np.mean([y[4]**2 for y in r])/R)/o:.0f})", end="")
        print()
