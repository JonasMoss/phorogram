# What does a run buy in practice?

[Estimator and reproduction](README.md) · [Frozen design](SPEC.md) ·
[All means](by_law.csv) · [Summary and intervals](overall.csv) ·
[Paired losses](draws.csv.gz)

For the later experiment with an expanded pilot, see the [Legendre follow-up](FOLLOWUP.md).

**At 500 observations, about 17 width runs bought 40 empirical bins.**
Against a histogram allowed as many individual bins as we used runs,
that saved about 10% of total integrated squared error. Allowing every
edge to move independently saved another 2% but required about 48 runs.
The width charge gives a simpler partition, while the choice of pilot
drives much of the accuracy.

These are simulations, with 500 common samples on each of 16 difficult
smooth densities at each size, plus four separate controls. Within a
density we divide mean integrated squared error (MISE) of the default
pseudo-regular fit by the comparator's MISE. The table gives geometric
means over the 16 densities and paired 95% Monte Carlo intervals.
**Below one favors the pseudo-regular fit.**

| Comparator | 100 | 500 | 2,000 |
|---|---:|---:|---:|
| Same pilot, matched cap on individual bins | .930 [.927, .933] | .902 [.899, .905] | .872 [.869, .874] |
| Same pilot, free edges | 1.022 [1.020, 1.023] | 1.021 [1.020, 1.023] | 1.028 [1.027, 1.029] |
| CV linear spline guiding an unrestricted histogram | .816 [.806, .826] | .885 [.879, .892] | .916 [.911, .920] |
| Four-family pooled CV histogram | 1.044 [1.036, 1.052] | 1.062 [1.054, 1.069] | .871 [.866, .876] |
| Smooth CV linear spline | .868 [.855, .881] | 1.001 [.991, 1.012] | 1.086 [1.078, 1.094] |
| Smooth sliding linear spline | .663 [.654, .672] | .671 [.663, .679] | 1.050 [1.040, 1.061] |

## Interpreting the budget

If the candidate used r runs on a particular sample, we reoptimized
with **at most r bins**, holding pilot, grid and sample fixed. The
pseudo-regular fit can choose multiple heights within a run. It uses
more counts, and describing a run requires both width and length. The
comparison equates the budget units of the mathematical problem.
It does not equate file sizes, or the number of heights to interpret.

![First spike-on-a-hill draw, with 22 runs and with 22 bins](example.png)

On this draw the two fits nearly tie. Across all 500 draws on this
law, the individual-bin fit actually wins (.06797 vs .06912). Across
the 16 laws the run fit wins 15, 14 and 14 comparisons respectively.
The benefit is largest on smoother shapes such as the lognormal and
the off-center triangle. It can disappear when isolating a narrow
feature dominates. The [Brownian coefficient](../../../notes/pseudo-ratio.md)
concerns **asymptotic excess** over a free oracle. These are total
errors with estimated pilots, random realized budgets and finite grids.

| Mean runs / bins | 100 | 500 | 2,000 |
|---|---:|---:|---:|
| Default, price 0.1/n | 9.5 / 22.8 | 16.9 / 39.7 | 26.8 / 63.4 |
| Compact, price 0.3/n | 5.9 / 21.3 | 10.1 / 36.7 | 15.7 / 57.8 |
| Same pilot, free edges | 25.2 / 26.0 | 48.1 / 51.1 | 83.7 / 89.1 |
| Pooled CV | 32.2 / 32.4 | 55.3 / 56.2 | 75.6 / 78.1 |

For a display with fewer width changes, `fit(x, penalty=.3)` costs about
4% more error at 500. The number of visible bars falls much less than
the number of runs. For the lowest error with the default pilot on
this catalogue, use `penalty=0`.

## Which part beats the spline?

At 500, using the CV spline alone and adding the width charge increased
error by 1.4% relative to its free histogram. The averaged pilot with
the same charge beat that charged spline fit by 12.7%. So the gain over
the spline-guided histogram cannot be credited to restricting widths.
Against the **smooth** CV spline the default is essentially tied at 500
and loses on 12 of 16 laws at 2,000. Smooth curves remain useful when
empirical bars are optional.

![Per-density MISE ratios at three sample sizes](comparison.png)

The four-family rule wins clearly on beta prime. At 500 its MISE is
.05015 vs .11106 for runs and .11109 for our free histogram. At 2,000
the pooled rule struggles on the discrete comb, inverse gamma and narrow
peaks. The geometric mean favors runs there, with only 8 wins in 16.
The rules use different pilots and grid sizes. The headline ratio
against this rule measures the whole procedure.

Absolute MISE, averaged arithmetically over the same 16 laws, gives
harder densities more influence. For example, the ranking against the
sliding spline at 2,000 changes.

| Estimator | 100 | 500 | 2,000 |
|---|---:|---:|---:|
| Pseudo-regular | .1917 | .0626 | .0227 |
| Matched bin cap | .2028 | .0679 | .0252 |
| Same pilot, free | .1889 | .0617 | .0223 |
| Spline histogram | .2346 | .0702 | .0251 |
| Pooled CV | .1796 | .0624 | .0349 |
| CV linear spline | .2186 | .0612 | .0210 |
| Sliding linear spline | .3935 | .1043 | .0247 |

## Controls and limitations

At n = 500, absolute MISE on the four controls was

| Law | Runs | Matched bins | Spline histogram | Pooled CV | Smooth CV | Sliding | Regular BR |
|---|---:|---:|---:|---:|---:|---:|---:|
| Uniform | .00358 | .00301 | .00528 | .00602 | .00540 | .00589 | .00149 |
| 2x | .01023 | .01669 | .01101 | .01037 | .00904 | .00558 | .02227 |
| 3x² | .01488 | .02174 | .01759 | .01428 | .01544 | .00612 | .03672 |
| RMG16 step | .16157 | .15838 | .18765 | .20428 | .17389 | .26387 | .24521 |

Allowing extra bins can hurt on a flat density. The sliding spline
is particularly effective on the two simple polynomials. The step
lies outside the smooth-density setting of the run theory.

[Timings](times.csv) use the median of three batches of 100 Beta(2,6)
fits on a single CPU thread after warmup. The default took 2.1, 2.5 and
4.0 ms per sample with the C search, 7.2, 9.2 and 16.3 ms with NumPy.
The pooled C rule took 2.5, 3.3 and 3.1 ms. R's select_models returns
several fits and excludes the subsequent grid search. Timing comparisons
depend on implementation, load and machine.

For intervals, take the paired differences of the two ISEs divided
by their own sample means, separately in each law. Sum the 16 sample
variances and divide by $500\cdot16^2$ to estimate the variance of the
mean log ratio. Exponentiate the endpoints at ±1.96 standard errors.
These intervals capture sampling variability on this particular catalogue
and omit uncertainty from the choice of densities or tuning.
