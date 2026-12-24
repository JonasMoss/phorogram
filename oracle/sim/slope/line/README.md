# The slope rule on the whole line

What [line_rule](../../../notes/knot-density-slope.md) does at real sample sizes. The slope is the derivative of a normal kernel estimate $\hat f_b$. Then $K_{\hat s}(H)=\int(H-\hat f_b)^2$ up to a constant, so the rule is the projection of [sim/whole](../../whole/README.md) with a bound $an^{-1/3}$ on the bins. The choices are $b$ and $a$. The bound from the data has $\hat\beta=1$ until $n\ge2^{48}$, so it is this constant bound in all runs.

Ten Marron-Wand mixtures and the Cauchy law. 200, 40 and 8 samples for $n=10^3,10^4,10^5$, the same for all rules. The knots are at observations, or at distance $an^{-1/3}$ from one in a long gap. The oracle has the same knots and no bound on the bins.

* `theory`: $b=(n+1)^{-1/6}$, the example for `line_rule`. Data are not rescaled.
* `slope-ref`: $b=(4/5n)^{1/7}s$, best for the slope of a normal density, $s=\min(\text{sd},\text{IQR}/1.349)$.
* `slope-CV`: unbiased estimate of the error of the slope, over $b=1.5s2^{-i/4}$ with $nb^3\ge s^3\log n$. The bound was added after pilot runs in which the choice without it was far too small on some samples.
* `SJ`: Sheather-Jones. `SJ-slope`: the same times the ratio of the best bandwidths for the slope and for the density of a normal law.
* `density-CV`: least squares cross-validation for the density.
* `slope-best`: the $b$ with the least error of the slope. It uses $f$.

Mean loss over mean loss of the oracle with $a=12$, geometric mean (worst case) over the ten mixtures. All numbers with standard errors, and the Cauchy law, are in [result.txt](result.txt).

| | $10^3$ | $10^4$ | $10^5$ |
|---|---:|---:|---:|
| theory | 8.55 (206) | 11.94 (603) | 15.09 (1715) |
| theory, $a=1$ | 4.12 (13) | 3.46 (9.7) | 3.20 (8.5) |
| slope-ref | 7.57 (59) | 8.95 (206) | 7.73 (514) |
| slope-CV | 4.01 (37) | 2.88 (53) | 1.61 (14.6) |
| SJ-slope | 2.48 (6.0) | 1.67 (3.8) | 1.24 (1.8) |
| density-CV | 2.25 (3.2) | 1.59 (2.3) | 1.32 (1.8) |
| SJ | 2.09 (3.5) | 1.51 (2.2) | 1.27 (1.6) |
| slope-best | 1.95 (2.9) | 1.45 (2.2) | 1.19 (1.5) |

* A bandwidth without a scale fails on densities with narrow parts, and the ratio still grows at $n=10^5$: the error of the slope falls more slowly than the oracle's loss. On the smooth unit-scale mixtures (Gaussian, skewed, bimodal, separated) the same rule is within 6 to 14% of the oracle at $n=10^5$.
* The bound limits the damage of a bad slope, as in the theorem. With $a=1$ the worst case falls from 1715 to 8.5. But $a=1$ is too short for a good slope: a factor of 2 to 3 for the Gaussian law, at all three sizes.
* With SJ, $a=3$, $12$ and no bound are nearly the same at $n\le10^4$ (geometric means 2.09, 2.09, 2.09 and 1.52, 1.51, 1.51).
* The best bandwidth for the slope gains 4 to 7% on SJ. `SJ-slope` gets part of it only for large $n$: 0.98 (0.01) times SJ at $n=10^5$, better on six mixtures and worse on the strongly skewed and the trimodal one, and it is worse than SJ for smaller $n$.

**Theorems.** `line_rule` covers `theory` with any $a\ge1$. `line_cv_rule` covers density cross-validation with widths $1,\frac12,\frac14,\dots$ and no bound on the bins, which is not the menu here. `any_rule` covers a bandwidth chosen from the data, such as SJ or cross-validation, after two changes: the sample is divided by its median distance, rounded to a power of 2, and the bandwidth is moved into a window, for example $[(n+1)^{-3/10}/10,(n+1)^{-1/10}]$. For SJ the window changed nothing in 1364 samples from the eleven laws, $n=10^3,10^4,10^5$ ([clip.R](clip.R), [clip.txt](clip.txt)). There the bound on the bins is $a2^kn^{-1/3}$, not $an^{-1/3}$ as in the runs above, which were not repeated. That SJ is a measurable function of the sample is a hypothesis.

**Checks.** The path stops early by a bound that is not proved. It agreed with the full search on all fits in 220 samples with $n=10^3$ and 4 with $n=10^4$ (argument `test`). Criterion, counts and loss of ten fits were recomputed in R. The SJ bandwidth is within 1 to 4% of `bw.SJ`, if that is given a fine grid for the Cauchy law.

Run: `g++ -O3 -march=native -ffast-math -fno-finite-math-only -o line line.cpp; ./line claw 1000 100 1 > out/claw_1000_1; python3 tab.py out`. Seeds 1 and 2 with 100 samples, 1 to 4 with 10, 1 to 4 with 2. About 50 minutes on 4 cores.
