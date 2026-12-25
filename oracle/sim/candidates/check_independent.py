"""M=1 by another route: the noise terms of the nodes are independent chi-squares given the tree.
Compare with rows M=1, length 32 of check.csv. Takes a few seconds."""
import numpy as np
rng = np.random.default_rng(1)
L, R = 32., 200_000
base = L**3/12+1
gain = np.zeros(R)
ids, l = np.arange(R), np.full(R, L)
while len(l):
    p = rng.random(len(l)); g = l**3*p*(1-p)/4-rng.standard_normal(len(l))**2
    k = g > 0
    np.add.at(gain, ids[k], g[k])
    ids, l = np.r_[ids[k], ids[k]], np.r_[l[k]*p[k], l[k]*(1-p[k])]
y = (base-gain)/L
print(f"greedy {y.mean():.4f} ({y.std()/R**.5:.4f})")
def best(l):
    if l < .02: return 0.
    p = rng.random(); return max(0., l**3*p*(1-p)/4-rng.standard_normal()**2+best(l*p)+best(l*(1-p)))
y = np.array([(base-best(L))/L for _ in range(6000)])
print(f"best {y.mean():.4f} ({y.std()/len(y)**.5:.4f})")
