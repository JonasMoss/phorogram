# Audit of the full-sample quantile histogram

This audit predates the [recommended local budget rule](fancy-histogram.md).
Its numerical results concern the versions named below.

**Keep the rule as a serious candidate for smooth densities.** Its target
is well motivated, the fits are cheap, and the half-line results stand out.
The evidence does not establish a general state-of-the-art histogram.
The strongest reason is the loss on ordinary smooth mixtures. The simplest
regular plug-in also matches the fancy rule on much of the unit interval
catalogue. All comparisons here use integrated squared error of ordinary
count histograms. For general density estimation the [earlier reflected
KDE](../sim/jh/gain_pairs.csv) beat the fancy rule in 95 of 96 development
settings.

## What the rule estimates

A local bin of width $w$ incurs roughly $f'^2 w^2/12$ in approximation
loss per unit length and $f/(nw)$ in sampling loss per unit length.
Writing $r=n^{1/3}$ and $q=1/(rw)$, the leading scaled loss is
$$
J(q)=\int \left(\frac{f'^2}{12q^2}+fq\right),\qquad
a(x)=\left(\frac{f'(x)^2}{6 f(x)}\right)^{1/3}.
$$
The minimizing intensity $a$ vanishes on flat regions, taking $0/0=0$.
Use more bins on slopes that are steep relative to the root density.
Estimate these slopes with two nested pilot histograms, soften the
result toward a constant, then cut at equal increments of cumulative
intensity and count all observations again. No partition search is needed.

Three quantities have different meanings.

* $a$ is an intensity. Its integral sets the asymptotic bin budget on a
  compact interval. $a/\int a$ is a knot probability density only when
  $0<\int a<\infty$. For $f=2x$, $a=(3x)^{-1/3}$ is integrable even at
  zero. The uniform target has no preferred normalized knot density.
* On the line $f\propto(2+\sin x)/(1+x^2)$ is smooth and in $H^2$.
  On a fixed fraction of each sufficiently distant period $|\cos x|\ge1/2$,
  so $a\gtrsim |x|^{-2/3}$ there and $\int a=\infty$. Yet $\int fa$ is
  finite by Hölder. The unbounded construction uses equal mass in a
  growing core and regular tails. A global probability distribution over
  its infinitely many bins would be misleading.
* $Q=1/(r w)$ on the **final** bins is what the fit realizes. The stored
  bounded pilot field q contains cell averages, before quantile rounding
  and within-edge inversion. Some older [plots](../sim/intensity.R) use a
  different pilot altogether. Measure $Q$ directly for the current rule.

[![Realized knot intensity compared to the oracle](../sim/audit/knots.png)](../sim/audit/knots.png)

At $n=2,000$ the [diagnostic](../sim/audit/knots.csv) measures relative
weighted error $\int f|Q-a|/\int fa$, allocation $\int fQ/\int fa$,
and MISE divided by the **asymptotic** benchmark $1.5 n^{-2/3}\int fa$.
These values use the original unbounded method. Knot integrals use
40,000 midpoint evaluations over wide target-specific ranges. Loss uses
CDF differences over the whole domain.

| Target | Weighted error | Allocation | MISE / benchmark |
|---|---:|---:|---:|
| Gamma shape 2 | 0.213 | 0.971 | 0.996 |
| Lognormal | 0.374 | 0.976 | 1.179 |
| Logistic | 0.204 | 0.914 | 1.027 |
| Separated normals | 0.616 | 0.424 | 2.820 |
| Narrow central spike | 0.541 | 0.609 | 2.560 |

A value near one in the last column does not imply accurate placement.
Near the optimum the leading loss is locally quadratic in intensity
error. Severely underallocating on a slope is expensive because the bias
term grows as $1/q^2$.

## Proof and implementation audit

I checked the deterministic rescaling and lower bound, root-slope pilot,
edge envelope, minimum widths, run entropy, sample reuse and tail transfer.
I found no blocking error in the first-order argument for fixed $H^2$
densities in exact arithmetic. The second-order work was checked for its
scope as tuning justification, without rederiving every remainder.

| Claim | Scope |
|---|---|
| [Oracle](optimal-placement.md) and [transfer](unbounded-support.md) | Infimum over deterministic interval partitions at a fixed $H^1$ density. No claim of a lower bound on all data-dependent rules. |
| [Full sample](full-sample.md) with [single weight](knot-regularization.md) | On the unit interval the $H^2$ rule with $C=1$ attains $n^{2/3}\mathrm{MISE}\to 1.5\int fa$. A ratio requires a positive constant. |
| [Sampling lemma](uniform-sampling.md) | Controls the same observations used to fit knots and heights. The finer minimum width requires the general entropy bound after Corollary 2. The runs number $O(K+1+rK^{-1/3})$ on the unit interval, giving log cover size $o(r)$. Unrestricted adaptive grids can change the first-order term. |
| [Unbounded proof](fancy-unbounded.md) | Weighted convergence, a growing adaptive core and regular tails. The historical random coordinates use a finite-set argument. [New argument](affine-unbounded.md) handles continuous coordinates. |
| [Lean](../LEAN.md) | The earlier split-sample theorem and foundational identities are formalized. The fancy estimator and its extensions have written proofs. |

The $K\asymp n^{1/5}$ scale balances derivative squared bias of order
$K^{-2}$ with variance of order $K^3/n$. The two multipliers, averaging
after positive-part cube roots, $3/8$ pseudocount, endpoint threshold,
$4\,\mathrm{IQR}$ scale and core growth constant are choices. Subtracting
$2K^3/n$ is a local noise approximation. Clipping and taking a cube root
still yield positive intensity under noise. The $n^{-1/6}$ weight has
a first-order proof and an order calibration. The [discrete analysis](discrete-shrinkage.md)
does not prove $C=1$ optimal and excludes the within-cell edge fit.
The [regular rule](regular-oracle.md) has a weaker $H^1$ requirement.

## Independent draws with frozen estimators

The [new catalogue](../sim/audit_lib.R) comprises six targets per support,
120 paired draws per target at $n=100,500,2000,10000$, or 8,640 samples.
It includes near-uniform and oscillating densities, beta mixtures,
gamma laws, a half-normal, a lognormal, a Lomax, a logistic, a Student
law and normal mixtures. All lie in $H^2$ on their domains. The sample
sizes and examples are an audit design, not a random sample of densities.
The later stress checks and affine variant are exploratory.

Entries give the geometric mean of setting-specific ratios of arithmetic
mean ISE, fancy divided by comparator, and settings won. Values below one
favor fancy. [Runs](../sim/audit/runs.csv) · [paired gaps and Monte Carlo
errors](../sim/audit/pairs.csv) · [summary](../sim/audit/summary.csv).

| Domain | Regular plug-in | Wand | RMG combined |
|---|---:|---:|---:|
| Unit | 1.010 (12/24) | 0.847 (17/24) | 0.494 (18/18) |
| Half-line | 0.765 (18/24) | 0.775 (19/24) | 0.346 (18/18) |
| Line | 0.970 (16/24) | 1.169 (12/24) | 0.733 (13/18) |
| All | 0.908 (46/72) | 0.916 (48/72) | 0.501 (49/54) |

* Each loss is $\|f\|_2^2+\sum y_j(w_j y_j-2p_j)$ with true CDF
  increments. Empty bins contribute zero to the sum. The summary's
  delta-method intervals describe Monte Carlo error conditional on these
  targets only. Heavy outliers can make these intervals unreliable.
* [Wand](https://matt-p-wand.net/publicns/Wand97.pdf) uses KernSmooth
  dpih defaults. We anchor the width at zero on unbounded domains and
  round its reciprocal on the unit interval. Boundary effects and
  sensitivity to long sample ranges matter. Without the separated target
  the real-line ratio to Wand is 0.989. Without the lognormal the
  half-line ratio to the regular plug-in is 0.858. Replaying all 8,640
  Wand fits identified 50 warnings about a coarse binning grid.
  [Doubling grid resolution on warnings](../sim/audit/wand.csv) resolved
  all of them and changed the half-line ratio from 0.775 to 0.787.
  The other two ratios stayed the same to three decimal places.
* [RMG](https://www.sciencedirect.com/science/article/pii/S0167947310001660)
  uses the authors' [R package](https://cran.r-project.org/web/packages/histogram/histogram.pdf)
  0.0-25 defaults, combined, greedy, data grid, penB, through $n=2000$
  for cost. It fits the sample range with no information on known support.
  This is an off-the-shelf comparison. Only 19.7% of its fits were marked
  irregular. In nine settings a single draw supplied over 25% of total
  RMG loss. For sensitivity, the geometric mean of ratios of **medians**
  is 0.714 and 49/54 favor fancy by medians. Avoid advertising a 50%
  MISE reduction.
* On the unit interval fancy vs BR over all integers up to
  $\min(1000,\lfloor n/\log n\rfloor)$ gives 0.852 (18/24).
  Against the [Kogure reconstruction](literature-histograms.md) with
  unit multipliers the result is 0.733 (20/24). Against regular bins
  with the exact same sample-dependent count it is 0.973 (14/24).
  The count-matched comparison isolates moving the knots, conditional
  on using that count rule.
* On the [old 96 settings](../sim/jh/gain_pairs.csv) the ratio against our
  regular plug-in is 0.963 (53/96). Omitting JH13 gives 1.002.
  Against the same count it changes from 0.943 to 0.994. This leave-one-
  target check explains why BR results alone overstate evidence for
  irregular placement. The earlier methods were developed on that suite.
* At $n=100$ across domains the ratios are 1.015 vs regular and 1.099
  vs Wand. At $n=10000$ they are 0.850 and 0.763. Small samples merit
  separate reporting.

## What breaks and what to keep

1. **Raw units.** In the historical automatic rule the scale is clipped
   to $[1/n,n]$ before dyadic rounding and the center is capped. At
   $n=500$ the [same 300 normal samples](../sim/audit/units.csv) rescaled
   by $10^{-6}$ or $10^6$ give 40.5 and 4,697 times the original mean
   ISE after mapping back. The latter puts 99.86% of observations in
   exterior bins on average. This affects the shared scaling convention
   of both unbounded plug-ins. The [experimental fancy fix](../sim/fancy_affine.R)
   passed 800 scale and shift checks and replayed all 5,760 unbounded
   draws. Its [risk relative to the old rule](../sim/audit/affine.csv) is
   0.947 on the line and 1.003 on the half-line. It still loses to Wand
   on every separated-mixture setting. The half-line has a fixed physical
   origin and can still put a remote cluster entirely in the regular tail.
   A positive IQR and representable coordinates are required. Historical
   functions remain unchanged.
2. **Resolution.** In an equal mixture of normals with means $\pm3$
   and standard deviations 0.6 the IQR measures separation. At $n=2000$
   the typical unit 32 and $K=18$ give pilot widths about 1.78 and 3.56.
   The peaks disappear into one or two cells each. Observed MISE is
   0.00902 vs Wand's 0.00353, paired gap 0.00548 (SE 0.000056).
   With fixed core and scale, [four times the resolution](../sim/audit/pilot.csv)
   multiplies the original risk by 0.417 on this mixture, 0.524 on the
   narrow spike, 1.612 on logistic and 1.634 on half-normal.
3. **Aliasing.** For $1+0.8\cos(2\pi kx)$ at $n=3125$ the pilot has
   20 and 10 cells. With $k=20$ every cell contains an integer number of
   periods, so both count vectors jointly have exactly the uniform law.
   The endpoint first moments also have uniform means, although their
   distributions can differ. Across [200 draws](../sim/audit/waves.csv)
   the mean bin count is 6.89 vs BR's 126.5. MISE is 0.3200 vs 0.0709,
   of which 0.3174 for fancy is projection error. Losses persist at 19
   and 21 cycles. For 4 cycles fancy wins. This finite-sample stress
   example is compatible with pointwise asymptotics. Shifting an exactly
   full-period cell leaves its integral unchanged.
4. **Boundaries.** Removing the edge fit on the new bounded suite gives
   fancy/no-edge 1.018. Yet the [paired edge check](../sim/audit/edge.csv)
   on JH13 at $n=2000$ gives 0.0396 vs 0.1193. On uniform data it adds
   about 6.5% there, and the rule already averages 5.87 bins when one has
   zero risk. Keep the correction for now. It solves a particular steep
   boundary problem. Improving pilot resolution could change its value.

## Cost, priority and next experiment

[Timings](../sim/audit/time.csv) are median milliseconds per fit over five
warmed batches on this machine, excluding scoring and plotting. At 10,000
observations the bounded and real rules took 1.0 and 1.1 ms. At 100,000
they took 7.3 and 8.7 ms. The affine version took 8.7 ms on the same
100,000 normal draws. The current R implementation uses interval lookup
for counts and sorts occupied tail observations. A conservative count of
work allows logarithmic factors. These timings establish low practical
cost on these examples, without claiming worst-case linear time.

Credit the optimal partition benchmark to [Kogure](https://doi.org/10.1214/aos/1176350490).
See the [source audit](literature-histograms.md) for the author's later
exposition and the limits of our access to the original. The contribution
worth investigating is the practical plug-in with same-sample risk control.
[Devroye and Lugosi](https://luc.devroye.org/TEST-histogram.pdf) also study
variable widths under a different loss. A stronger contemporary comparison
should include [G-Enum](https://www.sciencedirect.com/science/article/abs/pii/S0167947322002481)
and its [heavy-tail extension](https://arxiv.org/abs/2306.05786).
These MDL methods have broader aims. Their ranking by smooth-density MISE
remains unmeasured here. No priority or general SOTA claim follows.

**Next experiment.** Freeze the affine version, $C=1$ and the edge rule.
Compare the existing pilot with a small fixed list of resolution multipliers
using a within-cell lack-of-fit diagnostic on finer counts. Include
subdivisions capable of detecting full-period oscillations, since even
splitting a cosine period into halves gives equal probabilities.
A same-sample selector over finitely many such fancy candidates retains
the sharp limit by the [finite maximum argument](affine-unbounded.md).
That fact gives no guarantee of finite-sample improvement. Choose a selector
on development targets, then lock it and measure paired MISE, worst losses,
timing and resolution choices on new targets, including ordinary unimodal
controls, separated peaks, near-flat densities and changes of units.
Keep the regular plug-in as a comparator. Unrestricted fallback to it
would need an additional argument to preserve the irregular constant.

## Reproduction

Use Rscript --vanilla from the project root with KernSmooth and the
histogram package 0.0-25. For this run I sourced its eight unmodified R
files from the [CRAN archive](https://cran.r-project.org/src/contrib/histogram_0.0-25.tar.gz)
extracted under ../.lake/histogram/R. SHA-256 of the downloaded archive was
23c57a963d2efcbb866d57987fe39c11f0ece5b7824789f28b6b62c2dd61d57b.
The scripts also accept that installed version. The run uses four local
workers and a writable .lake cache directory.

~~~sh
Rscript --vanilla sim/audit_run.R
Rscript --vanilla sim/audit_report.R
Rscript --vanilla sim/audit_wand.R
Rscript --vanilla sim/audit_affine.R
Rscript --vanilla sim/audit_knots.R
Rscript --vanilla sim/audit_stress.R
Rscript --vanilla sim/audit_edge.R
Rscript --vanilla sim/audit_time.R
~~~

The [catalogue and scores](../sim/audit_lib.R) specify all parameters and
seeds. The stress script modifies a local copy of the R function body
to vary only the pilot resolution, checking the base copy against the
original on each sample. The other scripts leave estimator definitions
unchanged. The [affine wrapper](../sim/fancy_affine.R) is opt-in.
