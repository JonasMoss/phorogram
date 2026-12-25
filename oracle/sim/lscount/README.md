# Least squares partitions with an oracle for the number of bins

By an AI agent. For [the note](../../notes/least-squares-count.md).

```
g++ -O3 -march=native -ffast-math -std=c++17 samples.cpp -o samples
./samples 10000 16 60 1 .125 .25 .5 1 2     # n, knots per n^(-1/3), samples, seed, least widths in n^(-1/3)
g++ -O3 -march=native -ffast-math -std=c++17 local.cpp -o local
./local 64 16 40 2 7 8 9 10 11 12           # L, 1/d, paths, seed, prices per bin
```

`samples.txt`: for each number of bins the exact least squares partition, then the number with the least true loss, for $f(x)=\frac12+x$, divided by $n^{-2/3}\int(f|f'|)^{2/3}$. `local.csv`: the local model with a price per bin. Columns are at the top of `local.cpp`. The rows with $1/d=256$ are one path, and those with 64 are six.

For [the note on penalties](../../notes/price-per-bin.md):

```
g++ -O3 -march=native -ffast-math -std=c++17 penalty.cpp -o penalty
./penalty 10000 40 12 0 1      # n, samples, seed, density (0: 1/2+x, 1: .9+10exp(-100x)), least width times n
```

`penalty.csv`: n, density, least width times n, rule, loss, standard error, mean number of bins, samples. `check.R` compares with the R package `histogram` 0.0-25.
