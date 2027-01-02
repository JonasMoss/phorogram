# A Brownian experiment at the critical price

We study two separate questions. How much risk does the **optimised**
partition incur near price $L$? How big is the best **single** noise
interval near a proposed knot? Both depend markedly on grid resolution.

![Risk and local maxima by mesh](critical.png)

## Experiment

Take $Y(x)=x^2/2+W(x)$ for standard Brownian motion $W$. In these local
units put $w=\exp(-L/2)$, $h=(6L)^{1/3}$, and $T=w\,\mathrm{round}(12h/w)$.
Compare grids of step $w/m$ with exactly the same Brownian path and the
same endpoints for each $(L,\text{rep})$. Fit by maximising

$$
\sum_{[a,b]} \left\{\frac{(Y(b)-Y(a))^2}{b-a}-(L+\delta)\right\},
\qquad b-a\ge w.
$$

The price ratio in the [iid theorem](../../lean/Penalised/FastSubMean.lean)
would be $p=1+\delta/L$. For a bin of width $z$, integrated squared
error against the affine signal $x$ is $z^3/12+(\Delta W)^2/z$.
We sum both terms separately and divide by $Th^2/12$. The reference
risk per unit length $h^2/12=L^{2/3}/(2\sqrt[3]6)$ makes the asymptotic
iid floor correspond to 1 and the iterated subcritical limit to 3.
Neither supplies a prediction at $p=1$. This experiment has a finite
horizon, a Brownian signal and modest $L$. Some of the negative offsets
even put the smallest $L$ below half price.

In the second experiment take an independent path over length $h/L$
rounded to the nearest multiple of $w$. Record

$$
M=\max_{w\le b-a\le4w}\frac{(W(b)-W(a))^2}{b-a}
$$

over all mesh endpoint pairs. The scale $h/L$ is motivated by moving
a long-bin boundary through distance $r$, which gives stochastic score
variation of order $h\sqrt r$ and hence order one at $r\asymp h/L$.
This isolates a scan statistic. It ignores the cost of moving the
surrounding knots and their dependence on the same noise.

## Why compare logarithmic shifts?

There are order $e^{L/2}L^{-2/3}$ disjoint minimum widths in the local
window. A squared standard normal exceeds $L+a\log L$ with probability
of order $e^{-L/2} L^{-(1+a)/2}$. Counting disjoint trials suggests
$a=-7/3$. For fixed $m$ there are only a constant multiple more trials
in the bounded width range. A heuristic for continuous scanning uses
resolution $w/L$ in *each* endpoint, giving an extra factor $L^2$
and $a=5/3$. Scanning a whole $h$ instead gives a further factor $L$
and $a=11/3$. The continuous counts require control of clusters of high
excursions. They are hypotheses here. Even the finest fixed mesh will
eventually be coarse compared with $w/L$.

## Computation and checks

In grid units let $Y_j=Y(j\,dt)/\sqrt{dt}$, $dt=w/m$. The recursion is
$F_0=0$ and
$F_j=\max_{i\le j-m}\{F_i+(Y_j-Y_i)^2/(j-i)\}-(L+\delta)$,
using $-\infty$ for infeasible prefixes. Backtracking gives the bins.
To prune, write each squared increment as a maximum over slopes $r$.
After removing terms common to all candidates, candidate $i$ has value
$F_i+i r^2-2Y_i r$. When $k>i$ becomes eligible, $i$ can win against $k$
only where

$$
(r-\mu)^2\le \mu^2+(F_i-F_k)/(k-i),\qquad
\mu=(Y_k-Y_i)/(k-i).
$$

Intersect these intervals for each old candidate. For the new candidate
save one connected interval around the signal slope covered by strict
defeats against older candidates. An empty surviving set permits permanent
deletion because every competitor remains feasible. Tracking only one
such exclusion interval can miss pruning opportunities and retains the
optimum in exact arithmetic. The code pads comparisons conservatively in
double precision. It checks score and both risk terms against exhaustive
recursion for 1,440 small fits before running. The report also checks
monotone fitted counts in price and monotone maxima under grid refinement.

## Reproduction

Run here with GCC, NumPy, pandas and Matplotlib. The random seeds are
fixed in both C++ files. Use the same standard library for identical
normal draws.

```sh
g++ -std=c++17 -O3 -fopenmp scan.cpp -o /tmp/scan
OMP_NUM_THREADS=2 /tmp/scan > paths.csv
g++ -std=c++17 -O3 maxima.cpp -o /tmp/maxima
/tmp/maxima > maxima.csv
MPLCONFIGDIR=/tmp/mpl python3 report.py
```

The raw files contain one row per fit or scan. In `risk.csv`, `short`
counts fitted widths at most $4w$. In `scan.csv`, `excess` is $M-L$.
All `_se` fields use independent path replicates as sampling units.
`paired.csv` uses within-path differences. Meshes and offsets share paths,
while different $L$ use independent seeds. Error bars are pointwise normal
approximations and exclude discretisation and finite-horizon error.

## What the paths say

In `slopes.csv` we regress $M-L$ on $\log L$ with an intercept, averaging
replicate slopes. Over $6\le L\le18$ the fitted slope changes from
$-1.14\pm0.17$ at $m=1$ to $+0.60\pm0.20$ at $m=64$ (one standard
error). Even $m=16$ to $64$ raises mean excess by about one unit at
$L=18$. The file also reports root mean squared deviations of the
sample means from lines of slopes $-7/3,0,5/3$ with fitted intercepts.
The short range of $\log L$ and sensitivity to discarding the two
smallest $L$ preclude estimating a limiting slope with confidence.

For the fitted histogram, `translations.csv` compares mean risk at
$\delta=x+a\log(L/10)$ by linear interpolation on the offset grid.
We take the root mean square deviation from each $x$-specific mean over
the five $L$ and 25 equally spaced $x$ in $[0,6]$. This descriptive
comparison favours $a=-7/3$ on these grids. Changing $L$ also changes
the bias and noise amplitudes, and the fixed meshes miss narrow peaks.
Curve alignment alone cannot identify a continuum centring.

At $L=14$ and price 14 the risk rises from 1.88 to 2.67 to 3.40
as $m$ goes from 1 to 4 to 16. The final paired increase is
$0.729\pm0.057$ (one standard error). Its source is fitted noise,
which increases from 1.59 to 2.40 while bias decreases from 1.08 to
1.00. At price 20 on the finest fitted grid the risk falls to 1.86,
with noise 0.32 and bias 1.54. The effect of mesh resolution at the
nominal price is large enough to move the estimate across the reference
value 3. A continuum argument must account for the additional choices of
short-bin endpoints.
