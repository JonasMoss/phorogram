# Detecting curvature with four counts

The [complexity correction](quarter-budget.md) replaces the nominal
significance level with a budget for the cost of false refinements.
It is now the [recommended default](fancy-histogram.md). The original
binomial implementation described below is available with `rule="binomial"`.

See [Why four counts?](quarter-theory.md) for a characterization by
affine balance and power, and an alternative split rule derived from
integrated squared derivative error.

[Experimental R rule](../sim/quarter_hist.R) · [paired replay](../sim/quarter/summary.csv) ·
[oscillations](../sim/quarter/waves.csv) · [fresh mixture checks](../sim/quarter/check.csv)

## A contrast that removes the unknown slope

Divide a fixed window of length $H$ centered at $x$ into four equal
quarters. Let $M=N_2+N_3$, $O=N_1+N_4$, $T=M+O$. For any affine
density on this window the two groups have equal length and first moment.
Hence, conditional on $T$, $M$ is exactly binomial with parameters
$T,1/2$. This includes a steep ramp and requires no nuisance estimates.
For $f$ twice differentiable at $x$ the middle and outer centered second
moments of Lebesgue measure are $H^3/96$ and $7H^3/96$. Taylor expansion
therefore gives
$$
\mathbb E(M-O)=-nf''(x)H^3/32+o(nH^3).
$$
If $f(x)>0$, the signal divided by $\sqrt{\mathbb ET}$ has magnitude
asymptotic to $\sqrt{nH^5}|f''(x)|/(32\sqrt{f(x)})$ when $f''(x)\ne0$.
At fixed signal strength the implied window length varies as
$(f(x)/(n f''(x)^2))^{1/5}$. A multiplicity penalty changes the threshold.
This is a detection scale. It does not optimize histogram MISE.

## Implementation

Start at the [bounded](knot-regularization.md) or [affine](affine-unbounded.md)
resolution $K$ per standardized unit. Tabulate once at $8K$ and aggregate
adjacent counts. At each $b=2K,4K,8K$ scan every four consecutive cells,
moving one cell at a time. Do this even when the coarser scan is quiet.
For length $L$ in standardized coordinates the total number of windows
is $A=\sum_b (Lb-3)$. Flag a window if
$$
2\Pr\{\operatorname{Bin}(T,1/2)\le\min(M,O)\}\le .05/A.
$$
For fixed grids, the union bound controls the chance of flagging any
locally affine window by .05, regardless of overlap. The affine version
uses sample quartiles and a sample median, so its physical windows are
random and this calibration is heuristic there. The constant .05 and
maximum multiplier 8 are prototype choices. No normal approximation is
needed. The selector itself uses counts only. The existing location,
scale and endpoint corrections still use the underlying observations.

For each base cell use the finest flagged resolution touching it in
positive length, or $K$ in the absence of flags. Compute the usual
two-grid intensity at $(b,b/2)$ on the entire domain and use its
restriction on that base cell. This avoids one-sided differences at
artificial interfaces. Mix once with the same $n^{-1/6}$ weight.
Apply the old edge correction at physical endpoints using the local
width. Cut global quantiles and refill with all observations. The
global comparator uses the maximum flagged resolution everywhere.

~~~r
source("sim/boundary.R")
source("sim/fancy_unbounded.R")  # fancy_density for unbounded fits
source("sim/quarter_hist.R")
fit <- quarter_hist(x,"real",rule="binomial")    # historical comparison
fit$multiplier                   # one per base pilot cell
~~~

## Why arbitrary local choices still work asymptotically

**Extension of the first-order proof.** Assume the same fixed $H^2$
density, exact arithmetic and sampling conditions as in the linked
proofs. Allow an arbitrary measurable choice of multiplier from
$\{1,2,4,8\}$ separately on every base cell, with the rest of the rule
above unchanged. Then $n^{2/3}\|\hat f-f\|_2^2$ converges in $L^1$ to
$3\int f a/2$, with $a=(f'^2/(6f))^{1/3}$ and zero on $\{f=0\}$.
No test power or type I guarantee is needed for this claim.

This statement concerns many possible composite grids. Taking a maximum
over just four final losses would only justify global selection. Instead
intersect the good events in the [bounded proof](full-sample.md) and
[unbounded proof](fancy-unbounded.md) for all four pilot pairs. For the
uncorrected selected field $U$ and the four fields $U_j$,
$$
 |U-a|\le\sum_j |U_j-a|,\qquad U\le\sum_j U_j
$$
on the core. Thus the local $L^1$ limit, weighted tightness of $fU$,
$O(L)$ integral and sup bounds persist. Use the selected incident
slope at each point. The pointwise slope bound of the unbounded proof
holds with the same $f+C/K$ envelope and the sum of four nonnegative
error fields, whose squared integral remains
$O_f(K^{-2}+LK^3\log n/n)$. Uniform lower bounds in neighborhoods
of nonzero derivative hold for all four candidates simultaneously.

Each corrected endpoint cell lies within one base cell, has width
between $1/(8K)$ and $1/K$, and satisfies exactly the old mass and
pointwise lower bounds up to constants. The common floor is unchanged.
Hence the final averaging argument, including the borderline oscillation
estimate in the [single-weight proof](knot-regularization.md), applies
without differentiating the selected field across seams. The interior
field is constant on the common $8K$ grid outside the corrected cells.
Consequently there are $O(8KL+1+n^{1/3}K^{-1/3})$ equal-width runs,
and minimum width is still at least a constant times $n^{-7/10}$.
The [uniform sampling bound](uniform-sampling.md) covers all these
partitions simultaneously. The moving-coordinate and tail estimates
of the [affine proof](affine-unbounded.md) are uniform over coordinates,
and the exterior rule is unchanged. The polynomial bound on exceptional
events changes only by a constant. This proves the extension subject to
the earlier written arguments. It is not a Lean verification and gives
no finite-sample optimality claim.

## Experiments

At $n=2000$ local/base MISE was 0.680 for separated normals and 0.482
for the narrow spike. It was 1.008 for logistic and 0.999 for half-normal.
The base uses continuous affine scaling on unbounded domains. In the
72-setting replay the geometric mean ratio was 0.952 locally and 0.958
globally. Excluding the two motivating mixtures the local ratio was
0.998. With a numerical tie tolerance of $10^{-7}$ on the ratios the
local rule has 27 wins, 27 losses and 18 ties. The gains are concentrated.

At 20 cosine cycles and $n=3125$ the risk fell from 0.320 to 0.103
locally and 0.069 globally. Aligned halves can each have exactly uniform
mass. The four-quarter contrast is nonzero on a full cosine period
starting at a maximum. Other phases can cancel this contrast, motivating
the overlapping windows. This scan has its own blind spots at frequencies
beyond resolution.

A further six normal examples use 200 new draws each at 200, 1000 and
5000 observations, with no change in settings. Local/base geometric
mean ratios are 0.427 for three separated modes, 0.629 for unequal modes,
0.723 for an off-center spike, 0.776 for a satellite, 1.000 for mild
bimodality and 1.006 for a single normal. Local/Wand is 1.207 on the
three-mode family. These checks deliberately emphasize scale separation.
They do not estimate average performance over smooth densities.

![Realized placement](../sim/quarter/knots.png)

Run from the project root with R and KernSmooth. The replay compares
to the [audit outputs](histogram-audit.md) and checks the unrefined
fit and mass. It uses 120 samples per audit setting and 200 per wave.
The plot uses the same $n=2000$ samples. Its curves average realized
bin intensity in physical units.

~~~sh
Rscript --vanilla sim/quarter_run.R
Rscript --vanilla sim/quarter_check.R
Rscript --vanilla sim/quarter_plot.R
~~~

## Paired comparison with the derivative-risk threshold

This experiment preceded the budget rule. The [risk calculation](quarter-theory.md)
compares two fixed slope estimators on one window. Applying its threshold
to every overlapping window and taking the finest hit leads to widespread
refinement. In [quarter_hist.R](../sim/quarter_hist.R) use `rule="risk"`
for $4D^2>11T$, or `rule="risk_finite"` for $4(n+1)D^2>(11n-3)T$.
Both use strict inequalities, including for empty windows. The original
`rule="binomial"` is the reference for these results.

The [replay](../sim/quarter_risk_run.R) checked the original local and global
losses for each audit and wave draw, and the saved means and detection
fractions for the six extra laws. Each comparison changes only the flag
criterion. Ratios are geometric means of setting-specific mean ISE ratios
against the previous local binomial scan, using identical draws.

| Setting | Local 11/4 ratio | Wins |
|---|---:|---:|
| Unit interval | 1.382 | 1/24 |
| Half-line | 1.324 | 0/24 |
| Real line | 1.207 | 5/24 |
| Main catalogue | 1.302 | 6/72 |
| Six extra laws | 1.118 | 4/18 |
| Nonconstant cosine cases | 0.988 | 4/8 |
| Uniform | 3.871 | 0/1 |

The finite correction changes the main ratio from 1.30238 to 1.30241.
For global refinement against the old global rule the ratio is 1.507.
On the main suite the old and new mean fractions of base cells refined
are 4.14% and 51.95%. With 3,125 uniform observations, the new rule
flagged 26.045 windows per draw on average. At each resolution $b=40,80,160$,
$T$ is binomial with parameters $n,4/b$ and the middle count conditional on
$T$ is binomial with parameters $T,1/2$. Summing the exact marginal
probabilities over the 271 windows gives 26.347 expected flags. No
independence of windows is assumed. The proposed score remains useful for
understanding the local comparison, but unbiasedness for a single split
does not control the risk of this selection procedure.

[Figure](../sim/quarter/risk.png) · [Summary](../sim/quarter/risk_summary.csv) ·
[Paired differences](../sim/quarter/risk_pairs.csv) · [All draws](../sim/quarter/risk_runs.csv)

Run after the preceding scripts. The summary's low and high columns use a
paired delta-method Monte Carlo interval for the geometric mean ratio
conditional on the listed settings. Plus and minus count wins and losses
exceeding two paired standard errors of the ISE difference.

~~~sh
Rscript --vanilla sim/quarter_risk_run.R
Rscript --vanilla sim/quarter_risk_report.R
Rscript --vanilla sim/quarter_risk_plot.R
~~~
