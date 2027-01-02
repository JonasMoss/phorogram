"""The table for open problem 8: the least loss for f = 1/2 + x, free bins after the data and equal bins before."""
import math
from collections import defaultdict
J = 0.6 * (1.5 ** (5 / 3) - 0.5 ** (5 / 3))  # int f^(2/3)
LIM = 0.2197 * J
b = defaultdict(list)
for line in open("batches.txt"):
    n, g, r, m, sd, k = line.split()
    b[int(n)].append((int(r), float(m), float(sd), float(k)))
F = lambda x: x / 2 + x * x / 2
def equal(n):
    def loss(k):
        return 1 / (12 * k * k) + (k - k * sum((F((j + 1) / k) - F(j / k)) ** 2 for j in range(k))) / n
    return min(loss(k) for k in range(1, 60))
print(f"J = {J:.4f}, C J = {LIM:.4f}, limit for equal bins 0.8255")
print("n  free*n^(2/3)  se  (free-CJ)*n^(1/3)  se  sd/mean  sd/mean*n^(1/6)  bins  equal*n^(2/3)")
for n in sorted(b):
    R = sum(x[0] for x in b[n]); m = sum(x[0] * x[1] for x in b[n]) / R
    sd = math.sqrt(sum(x[0] * (x[2] ** 2 + x[1] ** 2) for x in b[n]) / R - m * m)
    k = sum(x[0] * x[3] for x in b[n]) / R; z = n ** (2 / 3); se = z * sd / math.sqrt(R)
    print(f"{n} {z*m:.4f} {se:.4f} {(z*m-LIM)*n**(1/3):.3f} {se*n**(1/3):.3f} {sd/m:.2f} {sd/m*n**(1/6):.2f} {k:.1f} {z*equal(n):.3f}")
