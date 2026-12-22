# One count rule across four spaces on the unit interval

[Construction and proof](spline-knots.md) · [R implementation](../sim/spline_knots.R) ·
[aligned results](../sim/jh/spline_means.csv) · [overlapping results](../sim/jh/sliding_means.csv)

**Working choice for further study.** Use overlapping pilot windows and
ordinary linear splines. Keep the banked histogram available as before.
The shared histogram deserves an independent test too. All four shared
estimators use exactly the same recipe for a given pilot mode. The family
is an input. No procedure here chooses among the families using the data.

~~~r
source("sim/quarter_hist.R")
source("sim/spline_knots.R")
fit <- spline_fit(x, "linear", pilot_mode="sliding")
spline_density(fit, seq(0,1,length.out=501))
fit$raw_t                          # physical edges before projection
fit$pilot$multiplier               # pilot refinement by base cell
~~~

Other options are "exponential", "quadratic" and "histogram".
Use "aligned" to reproduce the first experiment, also the default for
backward compatibility. Only the pilot needs counts alone. Spline fits
use local basis sums and a banded solve, followed by projection.

## What changed between the two experiments?

In the first run a single signed derivative contrast over each pilot
window determined the local intensity. For example, the third derivative
of a symmetric peak is odd around its center. The eight signs for that
derivative are antisymmetric too, so a symmetric density gives **zero
expected contrast** on a centered window. On JH 2 at $n=1000$ the two
base windows each cover a whole peak. A refined scale can help, but
the quadratic scan refined only 2.75% of base cells there on average.
The mean number of spans was 3.11. This is a deterministic cancellation
mechanism even with perfect knowledge of the counts' expectations.

After examining these failures we changed one step. Slide the pilot by
one count cell at a time. For each cell average the squared contrasts of
all covering windows at the selected level. Average the corresponding
heights too. The old scan already slid its test windows. The change here
is in the derivative and height estimates used for the knots. All scales,
weights, clipping, roundings and budget stayed fixed. This is an
exploratory comparison on reused draws. The squared contrasts still
contain sampling noise.

![Example fits and geometric mean MISE by target](../sim/jh/spline_comparison.png)

## Paired results

The 12 Jones–Henderson laws were 1–4, 6–9 and 11–14. Each had 200 draws
at each of 50, 100, 200, 500, 1,000, 2,000, 5,000 and 10,000 observations.
Each estimated MISE is a mean of 200 integrated squared errors. All
ratio columns below use geometric means of the 96 setting-specific MISE
ratios. Counts of wins are strict comparisons of estimated MISE.
[CV linear and reflected CV KDE](../sim/README.md) use the existing
candidate grids. Neither enters any count fit.

| Family | Aligned / CV linear | Sliding / CV linear | Wins vs CV linear | Sliding / CV KDE | Wins vs CV KDE | Sliding / banked histogram |
|---|---:|---:|---:|---:|---:|---:|
| Histogram | 2.008 | 1.795 | 11 | 2.101 | 3 | 0.953 |
| Linear | 1.067 | 0.768 | 75 | 0.899 | 66 | 0.408 |
| Exponential linear | 1.097 | 0.837 | 73 | 0.979 | 57 | 0.444 |
| Quadratic | 1.167 | 0.872 | 72 | 1.021 | 59 | 0.463 |

The sliding histogram beat the banked histogram in 74/96 settings.
For the sliding linear spline the approximate 95% paired Monte Carlo
intervals are 0.757–0.780 against CV linear and 0.887–0.911 against
CV KDE. The report uses the delta method for the log of each ratio,
estimating the variance of the paired difference of ISEs divided by
their respective cell means. These intervals cover simulation noise
on a fixed catalogue. They omit the effect of choosing the variant
after seeing the first results and uncertainty about other targets.

**The ranking depends on the loss summary.** Across all draws the
arithmetic mean ISEs are 0.03477 for CV KDE, 0.04225 for CV linear,
0.04703 for sliding linear, 0.05071 for sliding exponential linear,
0.05722 for sliding quadratic and 0.06113 for the sliding histogram.
Averaging absolute losses gives high-error cases much more influence
than taking geometric means of ratios. For JH 14 at $n=100$, sliding
linear had MISE 0.467 vs 0.104 for CV linear. At $n=1000$ on JH 14
the quadratic ratio was 7.27. The three narrow peaks are a serious
failure case. The results do not establish general superiority.

### Count versus placement

For every fitted model refit the same space with exactly the selected
number of spans and an equal grid in its own coordinate. For exponential
linear splines this is equal spacing in $1-e^{-x}$. The reference uses the
same observations and density projection. The last column is a
sensitivity diagnostic omitting the single law most favorable to adaptive
placement, JH 13, a mixture concentrated near the boundaries.

| Sliding pilot | Equal grid / CV linear | Adaptive / equal grid | Placement wins out of 96 | Median ratio | Adaptive / equal without JH 13 |
|---|---:|---:|---:|---:|---:|
| Histogram | 1.960 | 0.916 | 65 | 0.972 | 0.959 |
| Linear | 0.804 | 0.956 | 22 | 1.065 | 1.044 |
| Exponential linear | 0.926 | 0.904 | 53 | 0.967 | 0.941 |
| Quadratic | 0.925 | 0.943 | 28 | 1.018 | 1.022 |

For ordinary linear splines the equal-grid comparison isolates the
benefit of using the count selector in place of the existing CV search,
including differences in available counts. The geometric placement
gain is concentrated on JH 13. For the exponential linear spline, the
placement advantage persists after omitting any one density. Its equal
grid is already warped. The evidence supports a shared way to choose
the count more strongly than universal benefits from moving the knots.

## Cost and reproduction

One run of [the timing script](../sim/spline_time.R) gave the following
milliseconds per fit on this machine, median of three batches of 120
pre-generated samples. The old selection routine computes two histogram
scores alongside spline CV, so its time is for that whole routine.
These timings are indicative and depend on hardware and implementation.

| Sample size | Banked histogram | Sliding linear | Sliding exponential | Sliding quadratic | Joint CV and BR routine |
|---:|---:|---:|---:|---:|---:|
| 100 | 0.25 | 0.75 | 0.83 | 0.67 | 0.92 |
| 1,000 | 0.33 | 0.75 | 0.92 | 0.83 | 1.08 |
| 10,000 | 0.92 | 1.17 | 1.50 | 1.17 | 2.00 |

Run from the project root. The fits themselves use base R. The study
uses the existing gain_runs.csv file and the Jones–Henderson generator
in the research checkout, located via RESEARCH_DIR in [jh_laws.R](../sim/jh_laws.R).

~~~powershell
Rscript --vanilla sim/quarter_budget_check.R
Rscript --vanilla sim/spline_knots_check.R
Rscript --vanilla sim/quadratic_check.R
Rscript --vanilla sim/sliding_check.R
$env:PILOT_MODE = "aligned"
Rscript --vanilla sim/spline_run.R
Rscript --vanilla sim/spline_report.R
$env:PILOT_MODE = "sliding"
Rscript --vanilla sim/spline_run.R
Rscript --vanilla sim/spline_report.R
Rscript --vanilla sim/spline_plot.R
Rscript --vanilla sim/spline_time.R
~~~

Each draw replays the archived seed and must reproduce the saved matched
histogram loss to within $10^{-9}$. Each new spline loss uses 16-point
Gauss–Legendre integration separately on projected pieces split also
at the target breakpoints. On the first draw of every setting the
script repeats the integration with 32 nodes and checks linear loss
against the existing moment formula. Detailed paired files are
[spline_runs.csv](../sim/jh/spline_runs.csv) and [sliding_runs.csv](../sim/jh/sliding_runs.csv).

The [sharp asymptotic theorem](spline-knots.md) assumes a fixed
$H^{s+1}$ density. The simulation includes joins with lower smoothness
and exact low-degree polynomials. It is a practical comparison across
targets, with no claim that all satisfy the sharp theorem's assumptions.
For quadratics the oracle comparison is within the specified class
of designs. A useful next test would vary peak spacing and phase on
fresh targets while freezing the selector.
