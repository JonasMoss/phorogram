# Adaptive histograms and spline density estimates

## Ordinary Sobolev reference selector

For [the same-sample oracle theorem](../notes/ordinary-sobolev.md) use

~~~r
source("sim/spline_knots.R")
source("sim/sobolev_select.R")
fit <- sobolev_select(x, "linear")
spline_density(fit, points)
~~~

Other families are "histogram", "exponential" and "quadratic".
The optional smoothness argument specifies a known Sobolev order.
The spline search enumerates grids with dense matrices and is intended
for modest examples. The histogram search separates by block.
Run Rscript --vanilla sim/sobolev_check.R to check the implementation.

### Unknown smoothness

The [adaptation note](../notes/sobolev-adaptation.md) gives two alternatives.
After sourcing the two files above, use

~~~r
source("sim/sobolev_adapt.R")
source("sim/sobolev_orders.R")
fixed <- sobolev_adapt(x, "linear")
auto <- sobolev_orders(x)
sobolev_density(auto, points)
~~~

The first keeps the generator and adds dyadic regular grids to the
original block search. The second searches regular dyadic grids over
polynomial orders. Order one means histogram, order two means linear
and order three means quadratic. See `auto$selection`. Both use the
original penalized score. Run `sim/sobolev_adapt_check.R` and
`sim/sobolev_adapt_run.R` with Rscript from the splines project root.

For endpoint powers see the [joint and local fit study](../notes/joint-endpoint-fits.md)
and `sim/edge_joint.R`. Its global log spline uses a separate likelihood
model. The original count estimators are unchanged.

## Recommended histogram

The [definition and theorems](../notes/fancy-histogram.md) specify the
full-sample, locally adaptive histogram. The default in quarter_hist
uses the [false-split budget](../notes/quarter-budget.md) on all three domains.
Run from the project root with base R and at least three observations.

~~~r
source("sim/boundary.R")
source("sim/fancy_unbounded.R")
source("sim/quarter_hist.R")
fit <- quarter_hist(x, "real")  # "unit" for [0,1], "positive" for [0,infinity)
fancy_density(fit, points)     # evaluator for real or positive support
~~~

For unit support use fit$t and fit$y as right-closed bin edges and
heights, including zero. For real and positive support the IQR must be
positive. The breaks field covers the core, with occupied tails stored
separately. The [earlier scan](../notes/quarter-pilot.md) is available with
`rule="binomial"`. The old studies specify their original rules explicitly.
## Shared count rule on the unit interval

The [construction and proof](../notes/spline-knots.md) cover four families.
See [the paired study](../notes/spline-study.md) for replication and limitations.
After sourcing quarter_hist.R, source `sim/spline_knots.R` and use
`fit <- spline_fit(x, "quadratic", pilot_mode="sliding")`.
Other families are `"linear"`, `"exponential"` and `"histogram"`.
The last is an experimental common-rule baseline. The default pilot
mode is `"aligned"`. Evaluate with `spline_density(fit, points)`.

## Historical unbounded baselines

See the [histogram audit](../notes/histogram-audit.md) for fresh paired results,
timings and known failure cases. For unbounded data the historical default
clips location and scale in raw units. To avoid that behavior also source
`sim/fancy_affine.R` and use `fancy_affine(x, "real")` or
`fancy_affine(x, "positive")` on continuous data with a positive IQR.
This [experimental alternative](../notes/affine-unbounded.md) has separate results.

For the [unbounded quantile rule](../notes/fancy-unbounded.md), source
`sim/boundary.R` and `sim/fancy_unbounded.R`. Fit with
`fit <- fancy_unbounded(x, "real")` or use `"positive"` for the half-line.
Use `fancy_density(fit, points)` for the entire support. The breaks field
only describes the adaptive core. Run `Rscript --vanilla sim/fancy_check.R`
for mass checks and 100-replicate comparisons to asymptotic oracle risk.

## Historical C = 1 baseline on the unit interval

Use **C = 1** throughout the main comparisons. Keep the sensitivity
check at 0.5, 1 and 2 separate and repeat it on the expanded catalogue.
From the splines project root, for observations x in [0,1], use

~~~r
source("sim/methods.R")
source("sim/balanced.R")
source("sim/boundary.R")
fit <- bin_scale_hist(x)
~~~

The returned t and y are the boundaries and bin heights. The full
sample determines both the pilot and the final counts. The estimator
uses one stabilization weight min(1, C n^(-1/6)), with the linear
boundary correction, no uniformity test and no extra mixing.

Run `Rscript --vanilla sim/default.R` for the original [paired results](jh/default_summary.csv)
and [aggregate results](jh/default_sizes.csv), then run
`Rscript --vanilla sim/default_plot.R` for the [figure](jh/default.png).
The seed is 309827 + 100000 times the target ID + sample size.
BR uses the shared shortlist and Dense uses the same BR criterion over
all integers 1 through 128. Matched uses C1's count on a regular grid.
Delta is C1 minus comparator ISE averaged over paired samples.
Ratio is the ratio of arithmetic means across the 12 targets, median
is the median target-specific ratio and clear counts reductions larger
than twice the paired Monte Carlo SE. These are descriptive summaries.
The remaining experiments document earlier stages and alternatives.

Run from the splines project root with base R (tested on 4.5.2). These commands overwrite the corresponding results.

~~~sh
Rscript --vanilla sim/check.R
Rscript --vanilla sim/run.R
Rscript --vanilla sim/sensitivity.R
Rscript --vanilla sim/plots.R
~~~

For a quick run use `Rscript --vanilla sim/run.R 20 4096`. Restore the defaults before generating all plots.

## Design

Each method sees the same draw within each of 200 repetitions per target and sample size (1024, 4096, 16384). The main seed is 240631 plus a million times the target index plus sample size. The six smooth targets are uniform, 2x, 3x², Beta(2,6), an equal mixture of Beta(6,20) and Beta(20,6), and a mixture of 75% uniform and 25% Beta(120,45).

The four discontinuous stress tests are f13–f16 from [Rozenholc, Mildenberger and Gather](https://www.econstor.eu/bitstream/10419/41047/1/60804363X.pdf#page=12). The regular grids can align exactly with f13 and f15. The larger [benchden collection](https://cran.r-project.org/web/packages/benchden/benchden.pdf) covers other supports too. This experiment keeps the domain fixed.

## Estimators

* **Theorem** uses L = floor(√n) pilot observations, k = floor(L^0.2) equal pilot bins and δ = L^−0.1. For pilot heights F, take D as k times the forward difference, repeating the last slope. Split each pilot bin equally into ceil((n−L)^(1/3) q/k) children where q = max(δ, (D²/(6(F+δ)))^(1/3)). Estimate their heights on the remaining observations. Here k stays at two until n reaches 59049.
* **Practical** changes L to floor(n^0.75), k to max(2, round(2 L^0.2)) and δ to 0.1 L^−0.1. **Matched** uses its final bin count and remaining sample on an equal grid. This isolates placement for Practical only.
* **Pooled** changes Practical by averaging squared adjacent slopes at interior bins. Endpoints use the available slope. This can also change the final bin count. Both variants are heuristics. Pooling was chosen after exploratory runs and evaluated on fresh draws of the same targets.
* **BR** maximizes histogram log likelihood minus m−1+(log m)^2.5 using the [Birgé and Rozenholc penalty](https://www.numdam.org/article/PS_2006__10__24_0.pdf#page=3). **HistCV** minimizes leave-one-out least-squares CV. Both use the same equal-grid candidates as **Spline**, listed in methods.R.
* **Spline** fits continuous piecewise linear functions by least squares on m equal intervals, also allowing the uniform density. For hat vector φ, inverse Gram matrix H, b = mean φ(X), z = bᵀHb and T = mean φ(X)ᵀHφ(X), minimize (2T−(n+1)z)/(n−1). This equals integrated squared fit minus twice the mean held-out prediction. Only after selection do we project onto densities by shifting and taking the positive part, inserting knots at zero crossings. The score concerns the unconstrained fits.
* **KDEcv** uses reflected Gaussian smoothing with 1400 cosine modes, 4096 midpoint cells for approximate CV and 41 log-spaced bandwidths from 0.002 to 0.5. The returned density interpolates 2048 values linearly after clipping and normalization.

## Reading the results

ISE uses exact piecewise integration against target probabilities and truncated first moments up to floating point error. See [individual fits](results/runs.csv), [mean ISE and Monte Carlo errors](results/summary.csv) and [paired differences](results/paired.csv). The [pilot resolution sweep](results/sensitivity.png) uses 100 repetitions at n = 16384 with common draws across k. See [all values](results/sensitivity.csv) for the coarse extremes.

At n = 16384 the change from Practical to Pooled in mean ISE × 1000 was −13.23 for Twins, −3.58 for Spike and +0.20 for Skew (paired Monte Carlo standard errors 0.74, 0.11 and 0.05). The [example](results/example.png) illustrates why a forward difference can miss a peak. These simulations measure finite-sample performance and do not establish an asymptotic oracle ratio.

## Follow-up experiment with balanced knot placement

Run `Rscript --vanilla sim/compare.R` for [split counts](results/balanced.csv) or `Rscript --vanilla sim/reuse.R` for [the fresh paired comparison](results/reuse.csv). Each uses 200 repetitions per cell. In reuse.csv, balanced uses all observations for final counts, split uses the remaining 80%, pooled is the original Pooled method, and regular matches balanced in sample and bin count. Delta and se compare balanced with pooled, placement and placement_se compare balanced with regular, and reuse_se applies to balanced minus split. Values are unscaled.

[balanced.R](balanced.R) uses the first fifth of the sample to build one histogram and aggregates adjacent cells for a coarser view. A Pearson uniformity screen at nominal 1% returns one bin unless rejected. At each resolution m, square-root heights stabilize the noise in adjacent differences. Subtract the approximate noise contribution 2m³/L from the pooled squared slopes of twice the square root, clipping at zero. Average the resulting cube-root intensities across resolutions and mix in 15% constant intensity with a floor on the constant. Round the total bin budget once and place knots at equal increments of integrated intensity.

These are exploratory tuning decisions. The fixed pilot fraction and regularization change the asymptotics. Reuse also removes independence and adjusts the bin budget from the remaining sample size to the full size. The original Lean theorem does not cover either variant.

## Scope of the main comparison

The default suite contains only the six smooth densities on [0,1]. We chose this scope after inspecting the initial results. The four step densities remain in stress_laws and their original results are archived in [stress](stress). BR beat the balanced reuse estimator on all 12 step-density settings. To reproduce the wider experiment in a separate copy, append `laws <- c(laws, stress_laws)` to methods.R before running the simulations.

## Jones-Henderson smooth benchmarks

Run `Rscript --vanilla sim/jh_run.R` from the project root. Set RESEARCH_DIR if the research checkout is outside ../../../research. The run used commit 9bd03ba0b7e4d4f72a858bf4f45ad1f731a08839 and the original jh_sample and jh_density functions. IDs 1–4, 6–9 and 11–14 were chosen before running this comparison. JH3 duplicates the earlier quadratic target.

[Summary](jh/summary.csv) reports mean integrated squared error, Monte Carlo standard error, and the paired difference Ours minus each comparator with its standard error. [Raw data](jh/runs.csv) have one row per sample. Ours uses balanced_hist with reuse. Regular uses its bin count and the full sample. Split holds out the pilot. The remaining methods follow the previous definitions. The JH scoring uses Simpson integration over 12,288 cells with cubic interpolation of cumulative mass and first moments. Checks compare with adaptive quadrature at four endpoints per target. Rebuild the [BR comparison](jh/br.png) with sim/jh_report.R.

## Knot intensity and bin counts

After jh_run.R, run sim/intensity.R then sim/intensity_plot.R with Rscript from the splines project root. The replay verifies the saved adaptive and BR ISEs. The pilot returns its final intensity before rounding. For a uniform-screen fallback we represent one bin by the constant n^(-1/3). Bands are pointwise empirical 10th and 90th percentiles across 200 samples.

The oracle uses q = (f'^2/(6f))^(1/3), m = round(n^(1/3) integral q), and quantiles of normalized q. This is the asymptotic allocation for adaptive histograms. BR optimizes a different criterion on regular grids. JH13 has integrable endpoint singularities. A cosine change of grid concentrates integration points near them. The display cap does not enter integration. On the flat tails of JH12 the inverse cumulative intensity is anchored to 0 and 1.

In jh/counts.csv, ours and br are medians. The final five columns are unscaled mean ISE for the adaptive fit, BR, oracle count with pilot spacing, pilot count with oracle spacing, and both oracle choices. All heights still use empirical counts. See jh/count_runs.csv for the paired data and jh/bands.csv for the pointwise summaries.

## Boundary experiment

Run sim/edge_run.R with Rscript to replay the original draws, then with --fresh to use seed 738294 + 100000 times target ID + sample size. Run sim/edge_plot.R for the first fresh JH13 example. See jh/edge_fresh.csv for mean ISEs, percentage changes from old to edge, paired standard errors of unscaled differences, median corrected counts, fraction activated and median first widths. Fixed uses the old count with new spacing.

In each outermost fine pilot cell, let u measure fractional distance inward and r count pilot points. Estimate the local line F(1+c(2u-1)) from the empirical mean of u, clipping c = 6(mean(u)-1/2) to [-1,1] for positivity. Keep the old intensity unless r >= 2, the mean differs from 1/2 by at least two uniform-reference standard errors and the integrated linear-fit intensity exceeds the previous cell allocation. These are exploratory safeguards. Integrate and invert the intensity exactly inside each endpoint cell. Returned q entries are cell averages. The interior intensity stays unchanged, though renormalizing moves knots globally. This experiment reuses pilot data and is outside the Lean result.

## Standard Jones–Henderson grid

Run `Rscript --vanilla sim/grid.R` to regenerate the eight-size comparison and figure. The earlier studies retain their original grids. Each of 12 targets and eight sample sizes uses 200 new paired draws with seed 416218 + 100000 times target ID + n. The full pilot reuses every observation for pilot heights, boundary slopes and final counts. Its pilot resolution follows the existing rule with L = n. The old 15% stabilization remains in every pilot variant.

* original uses a fifth of the sample for the pilot and the uniformity screen.
* off disables the screen.
* full also takes L = n.
* shrink mixes the normalized full intensity with uniform weight 200/(200+n), chosen before this run. Boundary cell mixtures are inverted by bisection.
* regular uses the same full-pilot count on an equal grid.

[Aggregate results](jh/grid.csv) give equal weight to targets. The median ratio is the median of the 12 individual MISE ratios to BR. Wins count lower point estimates. [Target summaries](jh/grid_summary.csv) include paired standard errors against BR and full. [Individual errors](jh/grid_runs.csv) include the full-pilot bin count. [Figure](jh/grid.png) compares the four pilot variants. These exploratory estimators are outside the Lean proof.

## Kogure Rule 5

Run from the project root after default.R.

~~~sh
Rscript --vanilla sim/kogure_run.R
Rscript --vanilla sim/kogure_report.R
~~~

For a single fit source methods.R and kogure.R in sim and call
kogure_hist(x). The [1989 exposition, p. 244](https://www.jstage.jst.go.jp/article/sugaku1947/41/3/41_3_237/_pdf#page=8)
leaves finite-sample tuning open. We set d = 4/45 to match the pilot
resolution exponent. Anchor at zero, tile the unit interval with
B = max(1, round(n^(1/5)/cw)) blocks, and allow each block to select
k from 1 through ceiling(cu n^(8/45)). K11 uses cw = cu = 1. The two
digits in Kij give cw and cu respectively. Sensitivity crosses cw in
{1,2} with cu in {1,3,6}. The cap is per block. Smaller k wins ties.

With block count N and child counts N_j, minimize
k [2 n N - (n+1) sum_j N_j^2]. Multiplication by B/(n^2 (n-1))
and summation give exactly the leave-one-out least squares score.
The printed Rule 5 line appears to omit k on the squared term.
Taken literally it always favors k=1 since subdivision can only
decrease the sum of squares. We follow the unbiased display above it.
The run script checks that identity by direct refitting and the report
checks every saved Matched ISE after replaying the draws.

[Paired runs](jh/kogure_runs.csv) | [Summary](jh/kogure_summary.csv) | [Figure](jh/kogure.png)

Here gap is Kogure minus C1, se is its paired Monte Carlo standard
error and ratio is mean C1 ISE divided by mean Kogure ISE.

## Regular plug-in and oracle gains

See the [sharp H1 oracle proof](../notes/regular-oracle.md). Run
`Rscript --vanilla sim/regular_check.R` to check the count formula
and enumerate small uniform samples for the exact pilot variance.

Source sim/methods.R and sim/regular_plugin.R for regular_plugin(x).
Run sim/gain_run.R after kogure_run.R and then sim/gain_report.R.
The replay checks every Matched ISE. Wand uses KernSmooth::dpih with
defaults, rounding reciprocal width to a positive integer on [0,1].
This is a bounded-grid adaptation without boundary correction.

On each of the same two pilot grids, subtract the estimated multinomial
noise from squared height slopes, average over adjacent pairs, multiply
by n/(n-1), truncate at zero and take the cube root after division by 6.
The correction before truncation is unbiased for mean squared population
height slopes. Average the two cube roots and apply the C=1 scalar floor
mixture. No special endpoint fit. This is an exploratory regular rule.

Write A = integral q, B = (integral f'^2 / 6)^(1/3), H = integral f q,
where q is oracle intensity. Asymptotic risk constants for irregular,
regular and equal-width with irregular oracle count are 1.5 H, 1.5 B
and A + B^3/(2 A^2). Thus eff = H/B and matchedEff uses the third
denominator. Midpoint quadrature uses a sine-squared substitution and
checks agreement on doubling. Reported gain is one minus the geometric
mean of ratios of mean ISE across settings. The fixed regular benchmark
minimizes norm2 - (1+1/n) m sum p_j^2 + m/n, using numerical cell
probabilities and excluding m > 512 by the variance lower bound.
Paired gap is comparator v minus method u. See [figure](jh/gain.png),
[summary](jh/gain_summary.csv) and [paired comparisons](jh/gain_pairs.csv).

## Local count benchmark

After gain_run.R run local_run.R, local_report.R and local_alignment.R
from the project root. The [runs](jh/local_runs.csv) replay all 19,200
draws, check Matched ISE and reconstruct every sparse estimate on a
dense grid with exhaustive integer score minimization. The pilot uses
max(2, round(n^0.2)). [Summary](jh/local_summary.csv) and [heatmap](jh/local.png)
use Local divided by competitor MISE, with paired gap Local minus
competitor. K11 is the unit-multiplier Kogure comparator. The unsplit
column includes empty pilot cells in the nominal subdivision count.
The [alignment check](jh/local_alignment.csv) is a post-hoc experiment
on four settings. Spread is the range of true pilot probabilities.
No alternative resolution enters the main benchmark.

## Local pilot sensitivity on [0,1]

Run sim/variant_run.R after local_run.R from the project root, then
sim/variant_report.R. The run uses four R workers and checks all
19,200 baseline errors against Local. Source sim/local_variants.R and
use local_grids(x,max(2,round(2*length(x)^.2)))$Blend for the leading
exploratory grid. Fit using hist_fit from methods.R.
The 40 settings use b=max(2,round(multiplier*n^.2)), multiplier in
{1,1.5,2,3,4}. Contrasts give continuous subdivision intensities in
common units. Average before integer cost minimization.

* Count uses b regular blocks. Two averages Count with the mean
  intensity of its two children on the 2b grid.
* Shift moves edges by half a block, retaining half blocks at the ends.
  It uses differences of heights divided by center spacing and scales
  the desired counts by block length. Blend averages Count and the
  overlap-weighted shifted intensity on each original block.
* Moment uses 12 times the sum of centered within-block coordinates
  on [0,1], squared and divided by block count (zero when empty).
  Corrected subtracts 12, its conditional expectation under local
  uniformity, with positive part taken before the cube root.
* Hybrid averages Count and Corrected. All averages Count, fine,
  shifted and Corrected. Only Shift changes the underlying block edges.

[Figure](jh/variants.png), [summary](jh/variant_summary.csv),
[paired settings](jh/variant_pairs.csv), [runs](jh/variant_runs.csv).
Gap is variant minus reference, se is paired Monte Carlo SE. The original
C1 and K11 comparators are unchanged. Selection used the development
catalogue. Only Count is directly covered by the local-count theorem.
