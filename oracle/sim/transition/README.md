# Testing the second transition

Simulation for the [grid count conjecture](../../notes/grid-count-conjecture.md).
We test the oracle only. We take $f(x)=1+s(x-1/2)$ for $s=0.6,1,1.6$.
Count an occupied bin in $[A,B)$ if its midpoint has density in that range.
With $a=f(x)$ and $r=Gs/n^2$, the local conjecture predicts that the
mean count divided by $(n/s)^{2/3}\int_A^B a^{1/3}da$ approaches
$$
\frac{\int_A^B a^{1/3}F(r/a^3)\,da}{\int_A^B a^{1/3}\,da}.
$$
This comparison assumes convergence of the normalized means as well as
the local law. It eliminates the unknown curve from comparisons at matching
arguments. The slope enters both axes.

![Normalized counts for three slopes](transition.png)

## First run

Each sample is reused across grids. Samples are independent across slopes
and sample sizes. The chart shows Monte Carlo means and pointwise normal
95% intervals for $[0.8,1.2)$, with slight horizontal offsets for visibility.
The grid is rounded to the nearest integer for nominal $r=2^{\mathrm{power}}$.

| n | powers in steps of two | samples per slope | extra power and samples per slope |
|---|---|---|---|
|128|−10 through 0|400|2 with 160|
|256|−10 through −2|180|0 with 100|
|512|−10 through −4|80| |

The curves are close but some differences exceed Monte Carlo noise.
For example at $n=128$, $r=1/1024$, the mean is 0.205 for slope 0.6 and
0.182 for slope 1.6. At this resolution the latter has only ten grid cells.
At $n=512$ the slope-averaged means go from 0.2184 to 0.4956 over a
64-fold increase in resolution. The endpoint log-log slope is 0.1971
(paired delta-method SE 0.0039). This is a finite-range summary. The
intermediate points need not follow an exact power law. Only $n=128$
reaches $r=4$, so the high-resolution level cannot identify $\kappa$.

For $n=256,512$ at powers −10 through −4 we also compared $[0.8,1)$
with $[1,1.2)$ on the same grid, then with $[1,1.25)$ on a grid
multiplied by $(5/4)^3$. Substituting $a\mapsto 5a/4$ in the integral
predicts zero difference in the second comparison. Both the interval
and grid change in this initial check. See [paired.csv](paired.csv).
The residual at $n=512$, power −8, was 0.0365 (SE 0.0123), prompting
an independent repeat.

## Independent repeat at n = 512 and r = 1/256

We used 600 new samples per slope. We held the regions fixed at
$[0.8,1)$ and $[1,1.25)$ throughout and changed only the second grid.
Differences are lower minus upper normalized counts. Parentheses give
paired Monte Carlo standard errors.

| slope | same grid | second grid multiplied by 125/64 |
|---|---|---|
|0.6|0.0363 (0.0071)|−0.0027 (0.0079)|
|1.0|0.0434 (0.0066)|0.0019 (0.0071)|
|1.6|0.0621 (0.0068)|0.0143 (0.0076)|
|equal-weight average|0.0473 (0.0040)|0.0045 (0.0044)|

The original large residual did not recur in the average. A slope-specific
effect remains possible. This checks one density ratio at one resolution.
It does not establish that the exponent 3 is unique or that the same
curve works near saturation. A useful next test would repeat the paired
comparison near $r=1$ with larger samples.

## Reproduction and checks

Run `python3 analyze.py` here to regenerate the figure and summaries from
[counts.csv](counts.csv) and [repeat.csv](repeat.csv). Run `bash run.sh`
for a fresh deterministic run with g++, OpenMP, NumPy, pandas and Matplotlib.
The CSV key is (n, s, rep, power, matched). G is the actual grid size.
Matched rows use the larger grid. The high column ends at 1.25 on matched
rows and both repeat arms, otherwise 1.2. Total is the global occupied count.

The dynamic program in [transition.cpp](transition.cpp) adapts
[finegrid.cpp](../finegrid/finegrid.cpp) without a bin size cap. With k
observations between grid indices i and j, the objective contribution
up to scaling and partition-independent terms is
$k^2/(j-i)-(ns/G^2)k(i+j)$. Empty extensions cost zero. Within a pair
of gaps k is fixed and convexity permits divide and conquer. Ties within
$10^{-14}n^2/G$ favor fewer occupied bins. Local counts use one reconstructed
path. Floating point and tie selection are potential sources of error.
The objective and occupied count agreed with exhaustive predecessor search
on 270 small fits. Repeating 180 fits at n = 128 in long double reproduced
all reported counts. Neither check certifies every fit.
