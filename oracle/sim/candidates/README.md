# Trees with random candidate cuts

For [the note](../../notes/random-candidates.md), section 9. Run from this directory.

```
g++ -O2 -std=c++17 check.cpp -o check
./check M length replicates seed
python check_independent.py
python exact_one.py
```

`check.csv` has $M=1,2,4,16,64,256$ at lengths $2^{k+h}$, $k=5,8$, $h=0,\frac14,\frac12,\frac34$, with $3\cdot10^6/(\text{length}\,(1+M/12))$ replicates (rounded down) and seed $100k+M$. The greedy standard errors for $M=1$ are too small, because the cost has a heavy tail. Use `exact_one.py` instead, which solves the integral equation. Everything takes a few minutes on four cores. Keep the compiled program out of Git.

`memory.py` computes the cycle of the tested middle rule exactly, for [the note on memory](../../notes/random-candidates-memory.md). Output `memory.csv`, for $M$ in 8, 16, 32, 64 and the midpoint (0).

`samples.cpp` splits real samples, for [the note on samples](../../notes/random-candidates-samples.md), section 6. `samples.csv` has seed 1 for the linear density, 2 for one bin and 3 for equal bins. Density 2 (exponential, seed 4) is for [the note on monotone densities](../../notes/random-candidates-monotone.md). Density 3 (a cosine, seeds 5 to 7) is for [the note on bumps](../../notes/random-candidates-bumps.md).

```
g++ -O2 -std=c++17 samples.cpp -o samples
./samples density M n cells replicates seed
```
