# Rules against each other on eight densities

All rules get the same samples and empirical heights. Entries in [result.txt](result.txt) are mean loss divided by mean loss of the oracle, with standard errors in parentheses, then the geometric mean and the worst case over the densities. 200, 100 and 40 samples for $n=10^3,10^4,10^5$. Bins of at most $12n^{-1/3}$ unless the rule has its own bound.

* `cosine pilot (level)`: cosine series, number of terms by cross-validation. `(slope)`: number of terms by an unbiased estimate of the error of the slope (benchmark, [no theorem](#which-rule-has-which-theorem)).
* `spline`: continuous linear spline, equal pieces, number by cross-validation (benchmark, no theorem). `slope x1.15`: the same with all slopes 15% steeper. The 15% and both variants were fixed before the runs.
* `penalized`: Theorem 3 of `penalized-sharp.md` on `claude/optimistic-brown-l8xkws`, by an alternating algorithm that may miss the minimum.
* `Theorem 2 literally`: the earlier version of the rule of Theorem 2 in [knot-density-slope.md](../../../notes/knot-density-slope.md), described after its proof.
* `residual (main)`: [relaxed.py](../../penalized/relaxed.py) with bin budget $\lambda n^{1/3}$. Its target is the best loss with that budget, not the oracle here. **Some runs timed out:** 62 of 100 for cosine, $n=10^4$, $\lambda=4$. At $n=10^5$ it has 10 samples at most, 3 for cosine and 2 for exponential. Its ratio uses the oracle on the samples that finished.

[menu.txt](menu.txt): $n=10^4$, $\lambda=2$, mean loss for the best histogram in the menu of the rule on `main`, its own choice, and the spline target on the same menu. 60 samples, 20 for linear and cosine.

Run: `mkdir dat; ./duel wave 10000 4096 100 dat; python3 main_rule.py wave 10000 100 2 > dat/wave_10000.main; python3 tab.py` (all settings are needed for the table). The Python scripts need `sim/penalized` on the path and its `width` executable.

## Which rule has which theorem

[string_rule.cpp](string_rule.cpp) does what the theorems are about: the exact taut string of the sample, cosine sums at the observations, bin ends $i/G$ with $G$ the least power of two $\ge32\sqrt n$, no guard. Each string is checked against the conditions in the Lean definition. [string_rule.py](string_rule.py) runs it, results in [string_rule.txt](string_rule.txt). Bins of at most $c\,n^{-1/3}$, $c=1$ and $c=12$.

| Rule | Theorem in Lean, for every density in $H^1[0,1]$ |
|---|---|
| String slope, $r=\frac12$, $z=1$, $k=\operatorname{round}(n^{1/6})$ | `string_program` |
| Cosine pilot, number of terms by cross-validation | `level_program` |
| The mean of the two slopes, or a choice between them | `mix_program` |
| `Theorem 2 literally` | none for that version. `adaptive_sharp` is about the present version, which was not simulated |
| Cosine pilot, number of terms by the error of the slope | none, benchmark only |
| Linear spline, equal pieces, number by cross-validation | none, benchmark only. `spline_data_cap` needs a number of pieces that is fixed in advance |
| `slope x1.15` | none, benchmark only. The slope is wrong by 15% on purpose |

*Benchmark only* means that the rule is here for comparison and is not proposed. The rules to use are the first three.

`string_program`, `level_program` and `mix_program` say that $n^{2/3}$ times the loss of the rule minus the loss of the best histogram for the same sample tends to zero in probability. They do not cover:

* *The mean loss.* That needs the guard, or a bound for rare bad samples.
* *The bound on the bins for $n\ge2^{48}$.* The theorems have the bound `dataWidth`, which is $c\,n^{-1/3}$ for $n<2^{48}$.
* *Rounding errors, and the code itself.* That the dynamic program finds a minimizer is not proved in Lean.
* *The other programs here.* `duel.cpp` and `string_slope.cpp` round the sample to a grid.

### The two slopes combined

A slope that lies between two consistent slopes at each point is consistent, however it is chosen from the sample: $(s-f')^2\le(s_1-f')^2+(s_2-f')^2$. So the theorem holds for every such combination (`mix_program`). Three were fixed before the runs:

* `mean`: $(\hat s_1+\hat s_2)/2$ for the string slope $\hat s_1$ and the cosine slope $\hat s_2$.
* `choice`: one of the two for the whole interval, by five-fold cross-validation of the final histogram.
* `steeper`: at each point the one that is larger in absolute value, since a slope that is too flat costs more.

Geometric mean and maximum of loss / oracle over the eight densities, bins of at most $n^{-1/3}$, 400, 200 and 20 fresh samples:

| $n$ | String | Cosine | `mean` | `choice` | `steeper` |
|---|---|---|---|---|---|
| $10^3$ | 1.85, 2.51 | 1.83, 2.78 | 1.61, 2.00 | 1.74, 2.28 | 1.82, 2.08 |
| $10^4$ | 1.45, 1.77 | 1.45, 2.21 | 1.34, 1.55 | 1.33, 1.55 | 1.48, 1.60 |
| $10^5$ | 1.25, 1.42 | 1.26, 1.58 | 1.20, 1.27 | 1.16, 1.26 | 1.28, 1.36 |

$n^{2/3}$ times the mean loss at $n=10^4$ for the densities with flat stretches:

| | uniform | steps | plateau | bump |
|---|---|---|---|---|
| oracle | 0.01 | 0.25 | 0.27 | 0.45 |
| string | 0.31 | 2.09 | 0.77 | 2.06 |
| cosine | 0.30 | 0.90 | 0.86 | 1.13 |
| `mean` | 0.30 | 1.30 | 0.74 | 1.23 |
| `choice` | 0.30 | 0.95 | 0.78 | 1.30 |

* The mean is better than both on average, and it has nothing to tune. It is between the two for most densities. At $n=10^3$ it beats both for `laplace`, `bimodal` and `kinks`.
* The choice is worse than the mean at $n=10^3$, equal at $10^4$, and maybe better at $10^5$, where there are only 20 samples. It costs five more fits, and it is better for `steps`.
* The steeper slope does not help.
* With bins of at most $12n^{-1/3}$ the string rule alone fails for `steps`: 5.2, 16.0 and 12.4 for the three $n$, where the oracle has 0.3. The mean has 1.5, 1.3 and 1.4.

### Extra terms for the ends

A cosine series has slope zero at $0$ and $1$. [ends.cpp](ends.cpp) adds $x$ and $x^2$ to the cosines (least squares in the span, number of cosines by the same cross-validation), results in [ends.txt](ends.txt). `auto`: cross-validation also chooses between no extra term, $x$, and both. Fresh samples, geometric mean and maximum of loss / oracle over the eight densities, bins of at most $n^{-1/3}$:

| $n$ | Cosine | $+x+x^2$ | `auto` | Mean with string: cosine | $+x+x^2$ | `auto` |
|---|---|---|---|---|---|---|
| $10^3$ | 1.82, 2.73 | 1.82, 2.66 | 1.77, 2.70 | 1.61, 1.97 | 1.61, 1.94 | 1.59, 1.96 |
| $10^4$ | 1.47, 2.20 | 1.37, 2.18 | 1.36, 2.20 | 1.34, 1.53 | 1.31, 1.53 | 1.31, 1.53 |
| $10^5$ | 1.27, 1.62 | 1.18, 1.60 | 1.19, 1.59 | 1.21, 1.29 | 1.18, 1.27 | 1.18, 1.28 |

Alone the extra terms reduce the loss by 7% on average from $n=10^4$ on, in the mean with the string slope by 2.5% (standard errors below 1%). The gain is for densities that are steep at the ends: for `exponential` at $n=10^4$ from 1.56 to 1.09. Waves lose at small $n$, and `laplace` and `kinks` do not change. There is no Lean theorem for the extra terms. Consistency for a fixed number of cosines has a short argument on paper.

### Variants of the string slope

[mods.cpp](mods.cpp), results in [mods.txt](mods.txt). Fixed before the runs, $k=\operatorname{round}(n^{1/6})$:

* `local K`: for each piece the widest of the windows $k/2$, $k$, $2k$ whose slope is within $K$ standard errors of the slopes of the shorter ones.
* `radii`: mean of the slopes for the string radii $r=\frac14,\frac12,1$.
* `fill`: the cosine slope on pieces where the least squares slope has the wrong sign.

Mean of each with the cosine slope, geometric mean and maximum of loss / oracle over the eight densities, and $n^{2/3}$ times the loss for `steps` and `bump`, bins of at most $n^{-1/3}$, 400, 200 and 20 fresh samples:

| | $10^3$ | $10^4$ | $10^5$ | `steps`, $10^4$ | `bump`, $10^4$ |
|---|---|---|---|---|---|
| present rule | 1.62, 2.01 | 1.34, 1.53 | 1.22, 1.28 | 1.30 | 1.30 |
| `local 1` | 1.71, 2.30 | 1.41, 1.64 | 1.24, 1.39 | 1.15 | 1.00 |
| `local 2` | 1.70, 2.51 | 1.38, 1.70 | 1.22, 1.35 | 1.22 | 1.04 |
| `radii` | 1.75, 2.24 | 1.34, 1.48 | 1.21, 1.26 | 1.24 | 1.25 |
| `fill` | 1.62, 2.00 | 1.34, 1.53 | 1.22, 1.28 | 1.30 | 1.30 |

None is better overall, so the rule stays as it is. A local window helps where flat and steep parts meet, and costs more on the eight densities. The reason for the loss for `steps` is the window: a straight ramp is a few pieces of the string only, so $2k+1$ pieces reach into the flat parts. At $n=10^4$ (40 samples) 97% of the slopes on the first fifth of the rising ramp are below half of the true slope, and 36% on its middle.

## A taut string with a finite slope

[string_slope.cpp](string_slope.cpp), results in [string_slope.txt](string_slope.txt). The string of radius $r\,n^{-1/2}$ cuts $[0,1]$ into monotone stretches at the middles of its extreme pieces. On each piece the size of the slope is a least squares slope over $2k+1$ neighbouring pieces, moved inside the stretch at its ends. It is taken from the string (`string`) or from the sample (`data`). A wrong sign gives zero, then $z$ standard errors $(12\hat q/n)^{1/2}/w^2$ are added ($w$ the length of the window, $\hat q$ its mass). Then $K_{\hat s}$ is minimized, bins of at most $12n^{-1/3}$. Entry names are `source+z`.

The exploration tried $k\in\{3,5,8,12,20\}$, $z\in\{0,1\}$ and $k$ by cross-validation of the final histogram. After it $k=\operatorname{round}(n^{1/6})$ was fixed and run on fresh samples, also for $n=10^5$. `data+1`, $r=\frac12$, against the cosine pilot on the same samples (geometric mean, worst case):

| $n$ | String slope | Cosine pilot | Taut string alone |
|---|---|---|---|
| $10^3$ | 2.07, 3.76 | 1.90, 2.92 | 4.03, 4.79 |
| $10^4$ | 1.50, 1.79 | 1.46, 2.21 | 3.29, 4.06 |
| $10^5$ | 1.27, 1.48 | 1.25, 1.59 | 3.00, 3.36 |

* One standard error helps in the mean over the densities for both sources, both radii and all three $n$. At $n=10^3$ the mean goes from 5.31 to 2.07, at $n=10^5$ from 1.38 to 1.27.
* Short windows without the standard error fail badly ($k=3$, $n=10^4$: loss up to 25 times the oracle's): some slopes come out near zero and long bins follow.
* Cross-validation of $k$ did not beat the best fixed $k$.
* For smooth and wavy densities the cosine pilot is better, for linear, exponential, Laplace and kinks the string slope (from $n=10^4$ on).

The slope is [consistent](../../../notes/string-slope.md) for every $f\in H^1[0,1]$ (verified in [Lean](../../../lean/StringSlope.lean)).

### The bound on the bins, and the guard

[flat.py](flat.py), results in [flat.txt](flat.txt): bins of at most $c\,n^{-1/3}$, for `data+1`, $r=\frac12$, and for the same slope with the guard of the theorem. Five densities with flat stretches: `uniform`, `gentle` ($1+0.1(x-\frac12)$), `steps` (three levels joined by ramps), `plateau` (flat, then a ramp on $[0.8,1]$), `bump` (flat with a narrow bump), and five of the old ones. Entries are $n^{2/3}$ times the mean loss, since the oracle's loss is zero for `uniform`. 200 and 60 samples.

| $n=10^4$ | uniform | gentle | steps | plateau | bump |
|---|---|---|---|---|---|
| oracle | 0.00 | 0.02 | 0.25 | 0.32 | 0.50 |
| oracle, $c=1$ | 0.29 | 0.29 | 0.43 | 0.48 | 0.66 |
| string slope, $c=1$ | 0.33 | 0.30 | 2.03 | 0.83 | 2.73 |
| string slope, $c=2$ | 0.23 | 0.17 | 4.77 | 1.72 | 8.97 |
| string slope, $c=12$ | 0.25 | 0.12 | 15.44 | 5.12 | 29.85 |
| cosine pilot, no bound | 0.19 | 0.19 | 0.92 | 0.90 | 1.18 |

* **Flat stretches next to steep ones are bad for the string slope,** and a loose bound makes it much worse. $c=1$ is the best of the values tried for these three densities, and for the other seven it is at most 0.18 worse than the best of them. The oracle loses up to 0.29 by it, for uniform and almost uniform densities.
* **The guard is bad for real $n$.** The threshold 1 for $\|\hat s-\hat s_c\|^2$ is small against $\|f'\|^2$, so the guard was active in every sample at $n=10^4$ for seven of the ten densities. The rule then uses a cosine slope with four frequencies. For `laplace` this gives 15 to 109, against 2.1 without the guard. Only for `wave` at $n=10^4$ does the guard help clearly.

Run: `./string_slope wave 10000 4096 100 dat 1` for all settings, then `tab.py` without `main` files.
