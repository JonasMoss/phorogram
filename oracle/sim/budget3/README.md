# A cosine slope in place of the spline pilot: it passes on 16 new densities

*By an AI agent. The rule, laws and cutoffs were [frozen](SPEC.md) before the samples were drawn. All numbers are in
[results.md](results.md), the losses of every draw in `draws.csv.gz`.*

## Decision

**The candidate passes.** It is the slope of the least squares fit with $1,x,x^2$ and at most $4n^{1/3}$ cosines, their number by cross-validation. $R$ is the mean
loss over that of the spline histogram with the same budget, $B=\lfloor n^{1/3}\rfloor$, 500 draws.

| | Median $R$ (at most 1.10) | Laws with $R\le1.25$ (at least 14 of 16) | Largest $R$ (at most 1.50) | |
|---|---|---|---|---|
| $n=500$ | 1.01 | 14 | 1.42, inverse gamma(2,1) | met |
| $n=2000$ | 1.01 | 16 | 1.12, inverse gamma(2,1) | met |
| $n=100$, stress test | 1.02 | 14 | 1.33, narrow and wide | met |

All bootstrap intervals are on the right side of the cutoffs.

* **At $n=500$ it is a narrow pass.** Two laws are above 1.25, the outlier (1.33) and inverse gamma(2,1) (1.42). A third would have failed the rule.
* **It is as good as the spline, not better.** The median is 1.01 at both sizes. On the laws of the [two](../budget/README.md) [earlier](../budget2/README.md) benchmarks it was 0.91 to 0.98.
  The set here leans towards narrow peaks on purpose.
* **The number of cosines matters.** With at most $n^{1/3}$ the largest $R$ is 13.8, with $2n^{1/3}$ it is 3.8. With $6n^{1/3}$ the results are like those with $4n^{1/3}$ (largest 1.36 and 1.12),
  so the limit is no longer what decides.
* **Do not average with the string slope.** The mean fails, largest $R$ 1.69 and 1.63. The string slope alone reaches 5.0.
* **Inverse gamma(2,1)** has a peak near zero and a long tail. There cross-validation used all its cosines in 56% of the draws at both sizes.

## What this covers

$H^1[0,1]$ with a known interval, $n$ from 100 to 2000, $\lambda=1$, 128 cells, empirical heights. Not tested: poles and jumps, larger $n$, other budgets, an interval taken from the sample.
The candidate is [proved](../../notes/slope-series.md) to attain the budget curve in the limit for every density in $H^1[0,1]$.

## Run

`OUT=/path/to/scratch ./run.sh`, about a minute on 4 cores.
