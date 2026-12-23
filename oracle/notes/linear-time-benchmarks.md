# What twelve extra observations appeared to do

We compared the [linear-time histogram](linear-time-sharp.md) on six densities on
$[0,1]$ and its [whole-line extension](linear-time-line.md) on ten Berlinet–Devroye
densities. The most striking result came from changing the available splines while
holding the observations fixed.

## A change of resolution at 512

For $n=500$ the largest power of two below the cube root is 4. The original rule
offers 1, 2 or 4 spline intervals and 12 candidate histogram cells. At $n=512$
it adds an eight-interval spline and switches to 32 histogram cells. In particular
the original grids are identical at $n=100$ and $n=500$.

After inspecting the six-density study, we generated 200 fresh samples of size
512 per density. Each comparison uses the same first 500 observations. These
are **mean integrated squared errors**, computed using the true CDF and squared
density norm. Lower is better.

| Density | Original 500 | Only change grid to 32 | Also allow 8 spline intervals | Add last 12 observations |
|---|---:|---:|---:|---:|
| Modes | 0.82351 | 0.79805 | 0.12181 | 0.12085 |
| Waves | 0.24818 | 0.24920 | 0.05016 | 0.04952 |
| Peak | 0.10959 | 0.10992 | 0.03822 | 0.03668 |
| Bowl | 0.05311 | 0.03533 | 0.03503 | 0.03512 |
| Ramp | 0.03651 | 0.02474 | 0.02655 | 0.02666 |
| Gentle | 0.00747 | 0.00703 | 0.00802 | 0.00820 |

![Paired changes in risk at the 512 threshold](../sim/linear_time/threshold.png)

For Modes, the risk ratio after changing both grids was 0.148 (paired Monte
Carlo SE 0.0022). With those grids fixed, the ratio from adding 12 observations
was 0.992 (SE 0.0058). For Ramp and Bowl, the histogram grid accounts for
most of the improvement. Gentle illustrates that the change can also hurt.
[Fresh-sample results](../sim/linear_time/holdout.csv) include the unrounded
numbers and the paired uncertainties. The decomposition uses one order of
changes, so it does not identify two additive effects.

### An exact explanation for Waves

The benchmark density is $1+0.7\cos(8\pi x)$. On each quarter of the interval
the cosine completes one period. Its integral against both 1 and $x$ vanishes.
Thus **every spline available at 500 has population projection equal to the
uniform density**, even though the true density ranges from 0.3 to 1.7.
The statement concerns the population projection at each fixed resolution.
The empirical spline and its CV selection are random.

On each eighth, in local coordinates $u\in[0,1]$, the cosine is
$\pm\cos(\pi u)$. The continuous zigzag with alternating nodal values $1,-1$
has corresponding pieces $\pm(1-2u)$. Their inner product is $4/\pi^2$.
Their squared norms are $1/2$ and $1/3$ respectively. The zigzag alone therefore
explains $96/\pi^4\simeq98.55\%$ of the squared oscillation. In fact this is
the full projection since the residual is orthogonal to both the constant
and the linear term on each eighth. [Waves.lean](../lean/LinearStudy/Waves.lean)
checks orthogonality on quarters and the half-wave integral. The calculation
of the fraction is on paper.

## A larger menu on the unit interval

The [original bounded audit](../../splines/sim/audit_lib.R) supplies the six
densities, four sizes, seeds and comparator losses. We regenerated 120 samples
per setting, 2,880 in total. For each combination of the original and fourfold
pilot caps and the original and fourfold histogram resolutions, we scored the
same observations. The two grid oracles use the true density to place knots on
their respective grids. Neither is the unrestricted free-knot oracle.

In this table the numerator is always the version with **both** resolutions
multiplied by four. Within each density we divided the means of the two
losses, then took the median across densities. All numbers are ratios, so
values below one favor the enlarged rule.

| $n$ | Original rule | Finer grid oracle | Bin-scale histogram (Fancy) | BR | Wand |
|---:|---:|---:|---:|---:|---:|
| 100 | 0.839 | 1.725 | 0.660 | 0.613 | 0.687 |
| 500 | 0.473 | 1.352 | 0.665 | 0.545 | 0.584 |
| 2,000 | 0.637 | 1.298 | 0.573 | 0.475 | 0.541 |
| 10,000 | 0.689 | 1.299 | 0.527 | 0.419 | 0.443 |

The [cross-language check](../sim/linear_time/crosscheck.py) scores Python
histograms using the R benchmark CDFs. Across 480 shared cases the maximum
absolute discrepancy from the R and C++ study losses was below $2.3\times10^{-15}$.

The combined change at $n=500$ also gave risk ratios of 0.083 for Modes
and 0.180 for Waves on the fresh samples. For Gentle the estimate was
1.085 (SE 0.053). This is a useful option for the bounded problem. The
experiment does not establish that four is an optimal multiplier.

The enlarged rule includes the original candidate splines and adds two dyadic
levels. The [projection argument](linear-time-line.md) applies verbatim on the
unit interval, dropping the exterior cells. Multiplying both resolutions by a
fixed factor preserves the rate of work and the sharp limit. The original
Lean theorem and its particular work constant refer to the original rule.
[Cell results](../sim/linear_time/unit-summary.csv) include paired SEs.
[Median ratios](../sim/linear_time/unit-medians.csv) summarize the six laws.

## The whole line

We replayed all 53,000 trials of the [paper benchmark](../sim/bd/README.md)
using the same seeds and grid, including all exterior losses. The recomputed
grid-oracle losses agreed within $1.1\times10^{-16}$. Here the numerator is
the **original spline cap per unit of length**, applied on the expanding
core. The paper's grid is already fine. Gaussian CV is the projected histogram
with the paper's cross-validated Gaussian pilot. The other columns use
Freedman–Diaconis, Wand and Birgé–Rozenholc. Again we report the median across
densities of the within-density MISE ratios. A ratio of medians would answer
a different question.

| $n$ | Trials per density | Grid oracle | Gaussian CV | FD | Wand | BR |
|---:|---:|---:|---:|---:|---:|---:|
| 20 | 1,000 | 2.646 | 1.088 | 1.014 | 1.042 | 0.931 |
| 50 | 1,000 | 2.411 | 1.039 | 0.945 | 0.909 | 0.707 |
| 100 | 1,000 | 2.250 | 1.043 | 0.821 | 0.887 | 0.531 |
| 250 | 1,000 | 1.985 | 1.016 | 0.606 | 0.658 | 0.427 |
| 256 | 100 | 2.073 | 1.006 | 0.629 | 0.632 | 0.429 |
| 1,000 | 1,000 | 1.559 | 1.025 | 0.491 | 0.512 | 0.377 |
| 4,096 | 100 | 1.372 | 1.053 | 0.448 | 0.462 | 0.356 |
| 65,536 | 100 | 1.264 | 1.098 | 0.353 | 0.368 | 0.304 |

At $n=1{,}000$ the spline had lower estimated mean loss than each of FD,
Wand, BR and RMG on all ten laws, and lower loss than Gaussian CV on four.
For example the spline/Gaussian CV ratio was 0.798 (SE 0.005) on Claw and
1.255 (SE 0.019) on Gumbel. At this size the wider spline menu seldom changed
the fit. At size 20 it increased the median within-density ratio to the base
spline to 1.10. There is little here to recommend automatically replacing the
Gaussian pilot on the line. These comparisons keep the paper's origin and
scale fixed. Their sensitivity to shifts and scale is a separate issue.

See [all laws and paired SEs](../sim/linear_time/line-summary.csv),
[median ratios](../sim/linear_time/line-medians.csv) and the
[reproduction guide](../sim/linear_time/README.md).

## Numerical certification

[The checker](../sim/linear_time/certificate.py) treats each binary64 input as
its exact rational value. It rebuilds the empirical hat matrices, evaluates
the scores using integer tridiagonal cofactors, and runs an integer shortest
path. Multiplying all edge costs by a common denominator including
$\mathrm{lcm}(1,\ldots,G)$ preserves the minimizers. It also integrates the
squared difference between the actual returned histogram and the exact one
over their combined breakpoints, using rational arithmetic.

A boundary issue was real. If the nearest binary64 version of $i/G$ lies just
below that rational cut, an observation equal to the rounded number belongs
on the left. Rounding the cut upward to the least representable number at or
above $i/G$ preserves membership for every binary64 observation. The
[Lean lemma](../lean/LinearStudy/Core.lean) checks that implication given the
least-upper-representable property. The Python implementation tests the exact
integer inequality and advances one floating-point step when needed.

We took the first ten samples in every bounded setting. Each was checked at
both resolutions. In the 240 original fits, 23 paths differed from the
canonical tie break. In the 240 enlarged fits, 124 differed. All 480 had
exactly zero CV and path regret. The largest $L^2$ difference in the returned
histograms was $2.60\times10^{-8}$ or less. On 25 boundary and repeated-value
stress tests, three earlier paths had strictly positive regret. After the
change all 25 had zero regret. [Per-case results](../sim/linear_time/numeric-audit.csv)
record exact sign tests before conversion to floats.

This is a per-input certificate for the compact Python rule. It supplies an
exact alternative path and heights as well. It gives no general floating-point
error guarantee for future samples, the whole-line code, or the Lean cost
model. Exact integer bit lengths grow with grid size.
