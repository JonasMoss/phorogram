# Whole-line honest KDE projection

Run from the oracle project root. [Risk figure](risks.png) and [summary](summary.csv)
show ratios of mean integrated squared errors, with paired delta-method Monte
Carlo standard errors in the CSV. Values closer to one are better.

## Use

    source("sim/whole/hist.R")
    set.seed(123)
    fit <- whole_hist(rcauchy(1000))
    fit$bandwidth
    head(fit$core)
    head(fit$tail)
    sum(fit$core$count) + sum(fit$tail$count)

Core cells and exterior cells are left closed, right open. The tail data
frame omits empty cells. All widths are finite. Exterior cells extend from
the core endpoints in steps of fit$tail_width. Use method="sj" (default),
"log", "fixed", "sj1000" or "sj_core", or set bandwidth explicitly. The optional unit
and origin specify the physical scale and location of the search. The
simulation uses 1 and 0 throughout. The default unit is not scale equivariant.
Choose sensible units before using the implementation on very different scales.
The default passes the full sample to stats::bw.SJ(x) with no overrides,
clipping or fallback. Any error from the R selector propagates to the caller.

The R implementation works without a compiler. Loading the shared library
from paths.cpp accelerates the same dynamic program. Its within-interval
squared error for target cell means is a lower bound on the cost of every
extension to the left. This justifies stopping the backward search early.
Ties can be resolved differently in floating point. No penalty per bin.

## Implementation choices

Use M=ceil(2 n^(1/12)), k=ceil(4 n^(5/12)). The central interval [-M,M)
has 2Mk candidate cells and a single shortest path over all of them.
The tails use width n^(-1/3). Compared with the [proof](../../notes/whole-line-pilot.md)
this removes the mandatory integer knots. The search includes the proof's
unit-block construction on this mesh, and still costs O((Mk)^2)=O(n).
The Gaussian pilot is a zero-padded convolution of the empirical cell
masses with Gaussian probabilities rounded to the mesh. Its buffer spans
at least one unit and at least eight bandwidths. All observations enter
the histogram and the KDE is normalized by the full sample size.

Let r=log(e n) n^(-1/3). The fixed width is 0.34 r, and log-adjusted
reference uses 0.34 r min(sd, IQR/1.349). The historical "sj1000" and
"sj_core" options use only core observations for bandwidth selection.
All historical options bound the bandwidth to [0.005 r, 2 r] in grid
units. Only these two historical SJ choices can trigger fit$fallback.
The fixed choice matches the deterministic bandwidth proof.

## Historical study and sensitivity

The first ten Marron-Wand definitions were copied from the local research
checkout, nonparametrics/semigroup-kde/code/studies/multiplicative-line/densities.R.
Cauchy is an extra tail check. Each of the 33 combinations uses 200 paired
iid samples. Seeds are in runs.csv. The true CDF supplies the optimal
grid target on each realization. ISE is evaluated with analytic probabilities
and squared norms over the full line, including regions with no observations.
The ideal continuous, unrestricted oracle is not computed.

The paper's full-sample experiment is in ../bd. In the historical runs.csv,
sj is the original core-only 1000-bin bandwidth search. After seeing
sensitivity on the outlier law, follow.csv uses max(1000,ceil(16 sqrt(n)))
for all laws (4096 bandwidth bins at n=65536). This is an exploratory
change using the same data. Summary columns sj_res and sj_res_ratio and
the right panel of risks.png use this revised choice. The original SJ
results remain under sj. Normalized oracle is n^(2/3) MISE / integral
|ff'|^(2/3), with numerical integration for the denominator only.

The first 30 replicates per case also use twice the knot resolution
(finer), twice the core radius (wider), or forced knots at every integer
(blocked). The revised SJ bandwidth stays fixed for these sensitivity
comparisons. fine_sj_ratio refits both procedures on the finer grid.
base_vs_finer compares the original grid fit to the finer oracle.
Doubling the outer radius changes the tail alignment, so it is not nested.

| n | SJ / matched oracle | SJ / finer oracle | Both refitted finer |
|---:|---:|---:|---:|
| 256 | 2.09 | 2.36 | 2.20 |
| 4096 | 1.45 | 1.62 | 1.52 |
| 65536 | 1.19 | 1.36 | 1.20 |

Entries are medians of the ten mixture-specific MISE ratios. The Cauchy
case is separate. At n=65536 the wider core lowers Cauchy oracle MISE by
27% on the subset. Shared exterior bins mask some of the remaining gap.
The finer grid lowers the median mixture-specific oracle risk ratio to
0.923 of baseline at that sample size. These experiments measure finite
grid performance, not convergence to the Brownian constant.

## Reproduce on Windows with Rtools45 and R 4.5.2

With g++ and Rscript on PATH in PowerShell, use the following commands in
one session. Parallel workers use R's local PSOCK cluster.

    g++ -O3 -static -shared sim/whole/paths.cpp -o "$env:TEMP/whole_paths.dll"
    Rscript sim/whole/check.R "$env:TEMP/whole_paths.dll"
    Rscript sim/whole/study.R "$env:TEMP/whole_paths.dll" 8 200
    Rscript sim/whole/follow.R "$env:TEMP/whole_paths.dll"
    Rscript sim/whole/report.R

The checks cover cell probabilities by direct convolution, raw counts,
total area, integrated error, agreement with the R recurrence, and
exhaustive comparison over all 128 partitions on 30 eight-cell examples.

## Paired comparison against other histograms

Run Rscript sim/whole/compare.R then Rscript sim/whole/compare_report.R.
These require the earlier runs and follow-up, KernSmooth, and histogram
0.0-25 or the eight extracted R files under ../.lake/histogram/R used in
[the prior audit](../../../splines/notes/histogram-audit.md). For catalog.R supply the
path of the R sources in the local semigroup-kde research checkout when
the default path is unavailable. The resulting benchmarks.csv includes
the local regularity labels, which are project metadata.

This comparison uses the first 100 seeds of each existing cell. It is
exploratory: the improved SJ numerical resolution was selected after
inspecting the earlier results. No bandwidth hit the safeguards or used
a fallback. SJ here always denotes the honest projection, not KDE loss.
[Paired observations](hist_runs.csv) and [summary](hist_summary.csv)
include the same-grid oracle for reference. Ratios are competitor MISE
over SJ projection MISE. Use paired differences or their delta-method
ratio SEs rather than treating methods as independent.

* Scott and Freedman-Diaconis use width 3.5 sd or 2 IQR times n^(-1/3).
  These and KernSmooth::dpih use origin zero and sparse cells. Wand's
  default grid warned on 19, 100 and 100 Cauchy samples respectively and
  on none of the mixtures. Treat Cauchy Wand scores as diagnostics only.
* BR and leave-one-out L2 CV use regular partitions of the sample range
  with 1 through min(1000,floor(n/log(n))) bins. We count by sorted
  empirical CDF. These sample-range conventions can perform poorly on
  extreme tails. RMG uses the histogram package's default combined rule.
  At 65536 use its irregular fit and compare against the fast regular
  BR score, including the range normalization. Checked against the full
  package for the first normal, claw and Cauchy samples to within 1e-12
  in ISE. Differences are possible at rounding ties.
* Quarter is quarter_hist(x,"real") with the local false-split budget.
  No comparator uses the true law for fitting. The criterion here is
  full-line ISE, even for selectors developed around other losses.

Medians over the ten Marron-Wand ratios, excluding the Cauchy diagnostic:

| Competitor / projected SJ | 256 | 4096 | 65536 |
|---|---:|---:|---:|
| Scott | 2.35 | 4.51 | 5.27 |
| Freedman-Diaconis | 2.20 | 2.95 | 3.27 |
| Wand | 1.94 | 2.52 | 2.95 |
| BR | 2.61 | 3.23 | 3.61 |
| CV | 2.49 | 2.89 | 3.29 |
| RMG | 2.93 | 3.23 | 3.61 |
| Quarter | 1.89 | 2.51 | 2.62 |

The projection had lowest observed MISE among feasible fits in 29/30
mixture cells. On the claw at 256, CV scored 0.04198 versus 0.04873 for
SJ (paired difference -0.00675, SE 0.00105). BR and RMG were close to
SJ there. No method ranking beyond the tested designs is implied.
