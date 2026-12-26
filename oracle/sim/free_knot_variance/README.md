# Variance of the bin count, with free knots

The table in section 9 of [tame-variance-soft.md](../../notes/tame-variance-soft.md). By an AI agent.

* `exact.cpp`: best histograms of Poisson samples by dynamic programming. The places for free knots are refined in rounds, there is no fixed grid. `g++ -O2 -o exact exact.cpp`, then `./exact lin 300 100 4 0.3 12 1 1`: density, n, samples, places per unit at the start, tolerance, rounds, 1 for the greatest count or 0 for the least, seed. A ninth argument compares with a finer run.
* `unif.py`: the uniform density, by its exact formula. The rows `unif` in `runs.txt` are from `exact.cpp`, which does not find all exact ties. They are not used.
* `runs.txt`: the output for the table. The columns `0`, `3`, `7` are the largest variance over the 1, 8, 128 intervals of equal probability, divided by n times the probability.

## The gap between the greatest and the least count

`gap.cpp` is the same program for fixed n. It solves each sample for the greatest and for the least count: `EPS=1e-8 LIM=80 ./gap two 100 40 4 0.3 20 1 7`, with the arguments of `exact.cpp`. `LIM` is the time limit in seconds, `EPS` the tolerance for ties. For flat pieces it needs 18 to 20 rounds and `EPS=1e-8`. With 8 to 12 rounds and `1e-10` it misses most of the ties, as `exact.cpp` does. `unif_gap.py` has the exact formula for the uniform density.

| density | n | samples | mean gap / √n | limit | mean gap² / n | limit |
|---|---:|---:|---:|---:|---:|---:|
| uniform | 100 | 20000 | 1.121 | 1.253 | 1.65 | 2 |
| uniform | 1000 | 5000 | 1.205 | 1.253 | 1.85 | 2 |
| uniform | 10000 | 600 | 1.261 | 1.253 | 2.01 | 2 |
| `two`: two steps with probability 1/2 | 100 | 60 | 1.435 | 1.772 | 2.40 | 3.571 |
| `two` | 400 | 32 | 1.573 | 1.772 | 2.86 | 3.571 |
| `mix`: 1/2 on (0,1), then 1/(2x log² x) for x > e | 100 | 92 | 0.701 | 0.886 | 0.64 | 1 |
| `mix` | 400 | 23 | 0.820 | 0.886 | 0.79 | 1 |

For the tail 1/(x log² x) (`log2tail`) the gap was 0 in all samples: 40 with n = 30, 92 with n = 100, 30 with n = 300 and 9 with n = 1000. Observations in the outer 0.00001 of the probability are left out there. The limits are those of the gap law.
