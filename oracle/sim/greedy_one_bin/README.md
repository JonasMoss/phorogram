# Plain greedy splitting from one bin

For [the note](../../notes/greedy-one-bin.md). $f$ is known, all observations are possible cuts, heights are empirical.

```
g++ -O3 -march=native samples.cpp -o samples
./samples density n samples seed     # one line of samples.csv, seed 1
python tree.py > tree.txt            # the noiseless tree of f
```

Densities: 0 is $\frac12+x$, 1 is $3e^{3x}/(e^3-1)$, 2 is $6x(1-x)$, 3 is $1+0.7\cos(2\pi x+1)$, 4 is $1$ on $[\frac14,\frac34]$ with a sine wave of height $0.9$ on each outer quarter, 5 has $F(x)-x=4(x-\frac12)^3x(1-x)$. Runs: 2000, 250 and 100 samples for $n=10^3$, $3\cdot10^4$, $3\cdot10^5$, about four minutes in total.
