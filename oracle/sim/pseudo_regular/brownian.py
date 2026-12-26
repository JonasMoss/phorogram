"""Paired finite Brownian experiments. Costs are per unit length."""
import numpy as np
from runs import block_table

rng = np.random.default_rng(62301)
print("length mesh reps cap risk se mean_bins")
for length, mesh, reps in [(16, .25, 500), (32, .25, 300), (32, .125, 100)]:
    m = round(length/mesh)
    i,j = np.indices((m+1,m+1))
    width = mesh*np.maximum(j-i,1)
    caps = [1, 2, 4, 8, 16, 32, m]
    out = []
    for _ in range(reps):
        w = np.r_[0., np.cumsum(rng.normal(size=m))]*np.sqrt(mesh)
        table = block_table(width**3/12+(w[j]-w[i])**2/width)
        row = []
        for k in caps:
            cost, path = min(table[1:k+1], key=lambda c:c[0])
            row.append((cost/length, len(path)-1))
        out.append(row)
    for k, a in zip(caps,np.array(out).transpose(1,0,2)):
        avg, bins = a.mean(axis=0)
        print(length, mesh, reps, k, f"{avg:.6f}", f"{a[:,0].std(ddof=1)/np.sqrt(reps):.6f}",
              f"{bins:.2f}", flush=True)
