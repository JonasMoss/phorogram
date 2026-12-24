# Paired histogram comparison on the unit interval

The first 100 draws per setting from the spline study, using its 12 targets
(1–4, 6–9, 11–14) and three sample sizes. We used the corrected Jones–Henderson
generator in JonasMoss/research, Git blob cf5e29cab510039f8e89d24c2dab8ba5f249a105,
at nonparametrics/semigroup-kde/code/r-package/R/jones_henderson.R.
The subset follows splines/sim/jh_laws.R. It omits the two non-square-integrable
laws and also 15 and 16. Both raw spline ISEs match splines/sim/jh/spline_runs.csv
within 1e-7 on every draw.

Run from the phorogram root with RESEARCH_DIR pointing at the research checkout
and base R (tested with 4.5.0 on Linux).

~~~sh
g++ -O3 -std=c++17 -shared -fPIC oracle/sim/jh/paired.cpp -o /tmp/paired.so
(cd splines && Rscript ../oracle/sim/jh/paired.R /tmp/paired.so)
(cd oracle/sim/jh && Rscript summary.R)
~~~

All histograms report full empirical masses. Grid size is 128 for n=100 and
500 and 256 for n=2000. No pilot sees the truth. Fixed oracle boundaries are
0 and 1. Interior knots of the grid oracle minimize true ISE over all grid
partitions. Pilot projections use the same search with integrated pilot
masses. The first draw in every setting is cross-checked against the R
shortest path. ISE uses the spline study's checked numerical primitives.

- equal, warped and selected use the original block rule with validation
  over equal blocks, over count-weighted blocks and jointly, respectively.
  Only these methods hold out observations for partition selection.
- cv uses the regular linear spline with leave-one-out selection of dimension
  from methods.R. adapt uses spline_fit with linear pieces and aligned adaptive
  knots from spline_knots.R. Both pilot integrals use exact trapezoids.
- sj uses bw.SJ on the original sample and the compact reflected FFT smoother
  from note_pilot.R on 4096 cells. This is a compact analogue of the line rule.
- raw_cv and raw_adapt in runs.csv score the curves before histogram projection.
  bw records the SJ bandwidth.

In summary.csv each ratio divides mean ISE by mean grid oracle ISE within
a setting. se_ratio is the paired delta-method Monte Carlo standard error.
delta_selected and delta_sj are mean paired ISE differences (method minus
named reference), with paired standard errors. Comparisons are exploratory.

## Block estimator audit

Run from the phorogram root with the same R setup as above.

~~~sh
g++ -std=c++17 -O3 -shared -fPIC oracle/sim/jh/audit.cpp -o /tmp/audit.so
(cd splines && Rscript ../oracle/sim/jh/audit.R /tmp/audit.so)
(cd oracle/sim/jh && g++ -std=c++17 -O3 -fopenmp large.cpp -o /tmp/large && OMP_NUM_THREADS=4 /tmp/large > large.csv)
~~~

audit.csv records mean losses from replaying the same Jones–Henderson draws.
Divide by oracle within a setting before taking medians over densities.
The audit checks each original block path against a second recurrence using
the integrated squared distance to a line (including the empirical block
mean). An interval of width h has cost h times squared height discrepancy
at the midpoint plus slope squared times h cubed divided by 12. Longer
intervals can be skipped once this last term exceeds the best cost so far.
The comparison uses objective values because tied partitions may differ.
The two implementations share the block boundaries. err averages the
per-draw maximum absolute objective discrepancy over the candidates.

Holding the selected coarse boundaries fixed, pinned optimizes with the
true CDF, population substitutes the true half-block mass contrasts for
observed ones, and refit estimates the contrasts on all observations.
All three optimize with full-sample counts. The original selected method
only recounts the training path. Hindsight takes the smallest realized loss
among the original recounted candidates. These are diagnostic comparisons,
not additive, independent effects. Only refit among the three boundary
controls is implementable without the truth.

large.csv uses f(x)=1/2+x only. Exact conditional binomial sampling for the
training and validation grid counts suffices because all boundaries and
half-block edges are grid points. The grid follows block_counts.cpp. The
second recurrence evaluates the block method, pinned oracle and unrestricted
grid oracle. Columns pinned through one_block are ratios of mean losses to
the grid oracle except se_selected, the paired delta-method standard error
of the selected ratio. two_blocks and one_block use prespecified equal
blocks and the same training split and recount. One block is a diagnostic
especially favorable to a linear density. scaled_oracle is mean grid oracle
loss times n^(2/3). No extrapolation to general densities is warranted.

## Full-sample count variants

From the phorogram root, same research checkout and R setup as above.

~~~sh
g++ -std=c++17 -O3 -fPIC -shared oracle/sim/jh/variants.cpp -o /tmp/variants.so
(cd splines && Rscript ../oracle/sim/jh/variants.R /tmp/variants.so)
~~~

[Working proof](../../notes/full-sample-counts.md). The script checks the
leave-one-out shortcut against explicit deletion on a small sample, then
replays the 3,600 draws and checks every oracle loss. Both variants choose
among the constant and dyadic resolutions through G/2, using equal blocks.
The half method uses right minus left counts. The ls method uses the
first moment of cell counts. Both project the signed pilot as is.
Columns with suffix _pinned require every selected pilot boundary to remain
a histogram boundary. These are diagnostics outside the new proof. Columns
ending in _k report mean block counts (one for the constant). Other columns
give mean integrated squared losses, paired differences and standard errors.
The previous selected and cv columns denote the split-sample winner and
simple regular spline histogram. Effects of changing the split, scoring
rule, and resolution list are confounded. No whole-line experiment here.

Median within-setting ratio to grid oracle MISE over the 12 densities:

| n | Old selected | Half pinned | Half free | LS pinned | LS free | Simple spline |
|---:|---:|---:|---:|---:|---:|---:|
| 100 | 5.551 | 3.331 | 3.270 | 3.548 | 3.518 | 3.386 |
| 500 | 3.938 | 2.489 | 2.473 | 2.380 | 2.356 | 2.146 |
| 2000 | 3.682 | 2.323 | 2.332 | 2.228 | 2.219 | 1.780 |

## Histogram scored by its own local variation

See [the construction and working proof](../../notes/intrinsic-histogram.md).
From the phorogram root, with RESEARCH_DIR as above:

~~~sh
g++ -std=c++17 -O3 -fPIC -shared oracle/sim/jh/intrinsic.cpp -o /tmp/intrinsic.so
g++ -std=c++17 -O3 oracle/sim/jh/intrinsic_check.cpp -o /tmp/intrinsic_check
/tmp/intrinsic_check
(cd splines && Rscript ../oracle/sim/jh/intrinsic.R /tmp/intrinsic.so)
~~~

intrinsic.csv uses the same 3,600 draws. The true grid minimum is
checked against the original run on each draw. The score uses no truth.
The intrinsic column keeps subblock cuts. The unprotected diagnostic
drops those cuts, so a single bin per block achieves zero residual.
k, s and bins are mean numbers of blocks, subdivisions per block and
final bins, respectively. The selected and cv columns are the original
split-sample rule and the histogram projected against the simple spline.
The remaining columns give paired differences and their standard errors.
Only the compact interval was simulated.

| n | Original | Unprotected | Intrinsic | Simple spline |
|---:|---:|---:|---:|---:|
| 100 | 5.551 | 12.619 | 3.164 | 3.386 |
| 500 | 3.938 | 21.875 | 2.300 | 2.146 |
| 2000 | 3.682 | 20.880 | 2.475 | 1.780 |

The entries are medians over densities of mean loss divided by mean
oracle loss. The intrinsic rule improved on the original in 33 of 36
settings and on the spline histogram in 13 of 36 by observed mean.

## The grid of the theorem

The [Lean theorem](../../INTRINSIC-LEAN.md#the-rule-without-a-budget) is about
the grid with $G=2^{m+\lfloor m/4\rfloor+1}$ cells, $m=\lceil\log_8n\rceil$. The
study above uses the same $K$, the same candidates for $k$ and the same $s$, but
finer grids:

| n | G in the theorem | G in the study |
|---:|---:|---:|
| 100 | 16 | 128 |
| 500 | 16 | 128 |
| 2000 | 64 | 256 |

The program also searches slopes in floating point and takes the first best
path found. The theorem is about any exact minimizer.

    oracle/sim/jh/grid_check.sh

runs the rule on $G$, $4G$ and $16G$ cells (two and a half minutes on 4 cores).
Mean loss divided by the mean loss of the best histogram on $16G$ cells:

| f | n | G | best on G | with forced cuts | rule on G | on 4G | on 16G |
|---|---:|---:|---:|---:|---:|---:|---:|
| $\frac12+x$ | 100 | 16 | 1.80 | 4.37 | 4.82 | 4.45 | 4.34 |
| $\frac12+x$ | 500 | 16 | 1.87 | 2.71 | 2.91 | 2.40 | 2.23 |
| $\frac12+x$ | 2000 | 64 | 1.47 | 2.32 | 2.42 | 2.15 | 2.03 |
| $1+0.8\cos2\pi x$ | 100 | 16 | 1.79 | 2.42 | 2.60 | 2.25 | 2.10 |
| $1+0.8\cos2\pi x$ | 500 | 16 | 2.14 | 2.36 | 2.57 | 2.01 | 1.77 |
| $1+0.8\cos2\pi x$ | 2000 | 64 | 1.64 | 2.19 | 2.68 | 2.37 | 2.23 |
| $1+0.8\cos2\pi x$ | 16000 | 128 | 1.66 | 2.27 | 2.57 | 2.23 | 2.05 |
| $1+0.8\cos2\pi x$ | 131072 | 256 | 1.66 | 2.16 | 2.45 | 2.05 | 1.88 |
| $1+0.8\cos2\pi x$ | 1048576 | 512 | 1.64 | 1.94 | 2.08 | 1.66 | 1.49 |
| $1+0.8\cos4\pi x$ | 100 | 16 | 1.96 | 2.63 | 2.73 | 2.43 | 2.22 |
| $1+0.8\cos4\pi x$ | 500 | 16 | 2.45 | 2.71 | 2.78 | 2.00 | 1.69 |
| $1+0.8\cos4\pi x$ | 2000 | 64 | 1.83 | 2.23 | 2.59 | 2.11 | 1.91 |
| $1+0.8\cos4\pi x$ | 16000 | 128 | 1.84 | 2.47 | 2.74 | 2.29 | 2.11 |
| $1+0.8\cos4\pi x$ | 131072 | 256 | 1.85 | 2.20 | 2.55 | 2.04 | 1.83 |
| $1+0.8\cos4\pi x$ | 1048576 | 512 | 1.86 | 2.14 | 2.26 | 1.73 | 1.51 |
| exponential, rate 4 | 100 | 16 | 2.17 | 2.77 | 3.36 | 2.87 | 2.62 |
| exponential, rate 4 | 500 | 16 | 2.50 | 2.70 | 3.12 | 2.30 | 1.96 |
| exponential, rate 4 | 2000 | 64 | 1.87 | 2.33 | 2.70 | 2.18 | 1.97 |
| exponential, rate 4 | 16000 | 128 | 1.79 | 2.16 | 2.31 | 1.84 | 1.64 |
| exponential, rate 4 | 131072 | 256 | 1.81 | 2.10 | 2.20 | 1.67 | 1.47 |
| exponential, rate 4 | 1048576 | 512 | 1.81 | 1.99 | 2.03 | 1.46 | 1.26 |

Paired standard errors are at most 0.08, except 0.2 for the line at $n=100$.
There are 1000 samples for $n\le500$, then 400, 200, 100 and 24.

* **The grid of the theorem is too coarse in practice.** The best histogram on it
  has 1.6 to 1.9 times the best loss at $n=10^6$, much as at $n=2000$. The reason
  is that $G/n^{1/3}$ is about 5 at both. The price of an evenly spaced grid is
  of order $(G/n^{1/3})^{-1/2}$, here $n^{-1/24}$.
* **On $16G$ cells** the rule has 1.3 to 1.5 times the best loss at $n=10^6$.
  This grid is not covered by the theorem.
