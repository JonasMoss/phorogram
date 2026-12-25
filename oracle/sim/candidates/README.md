# Trees with random candidate cuts

For [the note](../../notes/random-candidates.md), section 9. Run from this directory.

```
g++ -O2 -std=c++17 check.cpp -o check
./check M length replicates seed
python check_independent.py
```

`check.csv` has $M=1,2,4,16,64,256$ at lengths $2^{k+h}$, $k=5,8$, $h=0,\frac14,\frac12,\frac34$, with $3\cdot10^6/(\text{length}\,(1+M/12))$ replicates (rounded down) and seed $100k+M$. Everything takes a few minutes on four cores. Keep the compiled program out of Git.
