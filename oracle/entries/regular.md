# Equal bins, chosen after seeing the sample

*Written by an AI agent. No human has read this. A [literature check](../../literature/bins-and-penalties.md#hindsight-over-the-width-and-the-origin) of 31 December 2026 covers AIC, cross-validation, the gain of hindsight and the origin, but not densities with heavy tails. Some close papers could not be opened, so nothing here is claimed to be new.*

## The answer

Let all bins have the same width. Someone who knows the density *and* the sample picks the best width, and perhaps the best origin of the grid. How much does this hindsight gain, and can a rule computed from the sample do the same?

* **It gains only at second order.** The loss itself is of order $n^{-2/3}$. Hindsight saves about $n^{-5/6}\sqrt{\log n}$. The share saved tends to zero, but slowly.
* **There is one formula for the saving**, $\gamma_n$ below, if the slope of $f$ is smooth enough to have kinks but no worse. For rougher slopes the saving can be anything from nothing to $1.15\,\gamma_n$ (Lean).
* **All of it can be had from the sample.** Fit a coarse linear spline to the same data and take the histogram closest to it. With probability tending to one this is *exactly* the grid that hindsight picks (Lean).
* **The usual rules do not get it.** Cross-validation does worse than the best number of bins fixed beforehand, and so does AIC for likelihood loss (Lean).

**Why so little?** With free edges hindsight cuts the loss by a factor of nearly four. That takes choices at every place: a fixed amount of freedom per [natural length](oracle-loss.md#natural-lengths) ([how much freedom hindsight needs](freedom.md)). A regular grid has one or two numbers to choose, for the whole axis.

## Setting

$X_1,\dots,X_n$ are independent with density $f$ on $[0,1]$. $H_m$ is the histogram with $m$ equal bins, and $L_m=\int_0^1(H_m-f)^2$. Put
$$
R^*=\inf_{m\ge1}\mathbb E L_m,\qquad \Gamma_n=R^*-\mathbb E\inf_{m\ge1}L_m .
$$
$R^*$ is the loss of the best number of bins fixed beforehand and $\Gamma_n$ is the **hindsight gain**. The [common table](../README.md#symbols) has the symbols shared by all entries. The conditions are

* **(A)** $f\in H^1[0,1]$ is not constant.
* **(S)** For some $a$ and all $0<t\le1$, $\int_0^{1-t}(f'(x+t)-f'(x))^2dx\le at$. Kinks are allowed. A bounded second derivative on $[0,1]$ is enough (Lean, [`unit_of_second`](../lean/SmallClaims/TwoDerivs.lean)).

With $m_0=(\frac n6\int f'^2)^{1/3}$, the scale of the gain is
$$
\gamma_n=\Bigl(\int f^2\Bigr)^{1/2}\frac{\sqrt{m_0\log m_0}}n .
$$

The best number of bins is about $m_0$, and $n^{2/3}R^*\to C_{\rm fix}\bigl(\int f'^2\bigr)^{1/3}$ under (A) (Lean, [`equal_limit`](../lean/FixedPlaces/Main.lean)). Hindsight has the same limit (Lean, [`subcritical_oracle`](../lean/PseudoRegular/StageB.lean) with one run).
So the relative saving is about $\frac23(\int f^2)^{1/2}\sqrt{\log m_0/m_0}$ when $\Gamma_n\approx\gamma_n$. For $f=6x(1-x)$ and $n=5\cdot10^5$, where $m_0=100$, this is 16 percent.

## Results

### What hindsight gains

**Theorem 1 (one formula)** (Lean, [`formula_unit`](../lean/RegularSecond/Formula/Main.lean)). *Assume (A). Let $N_n(t)$ be the number of $m$ with $\mathbb E L_m\le R^*+t\gamma_n$. Then*
$$
\frac{\Gamma_n}{\gamma_n}-\sup_{t\ge0}\Bigl[\sqrt{\frac43\,\frac{\log N_n(t)}{\log m_0}}-t\Bigr]\to0 .
$$

In words: hindsight draws the best of $N$ nearly independent noises, and pays $t$ for admitting that many grids. For large $n$ the supremum lies between $0$ and $2/\sqrt3\approx1.15$, up to $o(1)$.

**Theorem 2 (the value)** *Assume (A).*

* *Under (S), $\Gamma_n/\gamma_n\to1$* (Lean, [`hindsight_unit`](../lean/RegularSecond/Noise/Main.lean)).
* *In general, all limit points of $\Gamma_n/\gamma_n$ lie in $[0,2/\sqrt3]$. For some $f$ they fill this interval* (Lean, [`limit_points_unit`](../lean/RegularSecond/Values/Main.lean)).

The value under (S) and the range $[0,2/\sqrt3]$ also follow from Theorem 1 (Paper, checked by a second AI agent, [derivation](../simplify/few-theorems.md#the-hindsight-gain-of-equal-bins)). That some $f$ fill the range does not.

(S) is close to necessary. There is an $f\ge\frac12$ that misses (S) by a hair, whose slope has every smoothness exponent below $\frac12$, and with $\Gamma_n/\gamma_n\to0$ along a subsequence (Lean, [`sharp_unit`](../lean/RegularSecond/Counter/Unit.lean)).

### Rules computed from the sample

Let $g$ be the least squares linear spline with $\lceil cn^{1/4}\rceil$ equal cells, fitted to the same sample, for any fixed $c>0$. The **spline rule** minimizes $\int(H_m-g)^2$ over $n^{1/3}/\log n\le m\le n^{1/3}\log n$.

**Theorem 3 (hindsight can be found)** (Lean, [`exact_choice_unit_rate`](../lean/RegularSecond/Other/Recovery.lean)). *Assume (A) and (S). There is $p>0$ such that for all large $n$, except with probability at most $n^{-p}$, the spline rule has one minimizer, and this is the only $m\ge1$ with the least loss for the sample.*

How do other rules compare? Give a rule the **share** $\rho$ if its loss is $R^*-\rho\,\gamma_n$ to first order in $\gamma_n$. Hindsight has share $1$, and a rule with a negative share does worse than the best fixed number.
Write $u=\int f f'^2/(\int f'^2\int f^2)$. All rows assume (A) and (S).

| Rule | Share | In which sense | Status |
|:--|--:|:--|:--|
| A [weighted average of several splines](../sim/regular/aggregate/regular.py) as $g$ | $1$ | expected loss | Lean, [`gain_empirical_unit`](../lean/RegularSecond/Aggregate/Gain.lean) |
| Biased cross-validation | $3/\sqrt{10}\approx0.95$ | in probability | Lean, [`ranking_unit`](../lean/RegularSecond/Noise/Main.lean) |
| Leave-one-out cross-validation | $-(1+3u)^{-1/2}$ | expected loss | Lean, [`squared_costs`](../lean/RegularSecond/AIC/Squared.lean) |
| AIC, with likelihood loss and its own $\gamma_n$ | $-\frac12$ | expected loss, $f\ge c>0$ | Lean, [`classical_cost`](../lean/RegularSecond/AIC/LogCosts.lean) |

The [survey](../survey.md#equal-bins-aic-and-hindsight) treats the last two rows in full, with numbers for real sample sizes. The [table of selectors](../notes/regular-results.md) has all rules, on all domains, with what each needs.
A share below one also means that the hindsight grid is almost never found (Lean for squared error, if the share holds in probability, [`exact_failure_of_share_lt_one`](../lean/RegularSecond/Noise/Share.lean)).

**The spline rule needs (S) too.** For each $c$ there is an $f\ge\frac12$ just outside (S) for which its regret divided by $\gamma_n$ tends to infinity in probability along a subsequence (Lean, [`spline_sharp`](../lean/RegularSecond/Counter/Failure.lean)).

**The limits come slowly.** In simulations hindsight gains $0.65\,\gamma_n$ at $n=4000$ and $0.70\,\gamma_n$ at $n=1.1\cdot10^5$ for $f=6x(1-x)$. The spline rule gains $0.60\,\gamma_n$ and $0.69\,\gamma_n$ there with the best of three multipliers $c$ (Simulation, [table](../notes/regular-without-pilot.md#6-simulation)).
But $c$ matters at these sizes, and no single one is best for all densities.

### The origin, and densities on the line

On the line, or the half-line, a grid has a width $h>0$, and on the line also an origin. Here $f$ and $f'$ are square integrable, and $\int$ in (S) and $\gamma_n$ runs over the whole domain.

* **A free origin adds nothing to first order in $\gamma_n$.** Under (S), $\Gamma_n/\gamma_n\to1$ for the widths $h=1/m$ alone, with $m$ a positive integer and origin zero. The same holds for all widths, and for all widths and origins, if also $\mathbb E(\log^+|X|)^{1/4}<\infty$ (Lean, [`hindsight_line`](../lean/RegularSecond/LineFormula/Hindsight.lean)).
* **Under (S) the integer grids are enough.** The best expected loss over $h=1/m$ and over all grids differ by $o(\gamma_n)$ (Lean, [`integer_menu_cost`](../lean/RegularSecond/LineFormula/Menus.lean)). Without (S) this can fail (Lean, [`separation`](../lean/RegularSecond/Split/Main.lean)).
* **The moment condition is about far away data.** With all widths allowed, a tiny change of width moves the edges far out a lot. If $f\in H^1$ has $\mathbb E(\log^+|X|)^{1/4}<\infty$ the gain is $O(\gamma_n)$ (Lean, [`threshold_upper`](../lean/RegularSecond/Upper/Threshold.lean)). For each smaller power there is an $f$ with a gain of at least $n^{-5/6+c}$, $c>0$ (Lean, [`threshold_sharp`](../lean/RegularSecond/Sharp/Moment.lean)).
* **Rules.** A spline rule finds the hindsight grid among $h=1/m$ here too (Lean, [`exact_choice_line`](../lean/RegularSecond/LineSpline/Main.lean), for the plain version if $\int|f'|<\infty$ or $\mathbb E(\log^+|X|)^{1/2}<\infty$. The version that leaves out the pairs $i=j$ needs neither). A rule that also picks one of eight origins matches hindsight on that family to first order in $\gamma_n$ (Lean, [`eight_phase_discrete`](../lean/RegularSecond/Aggregate/PhaseNoMoment.lean)). The same holds for any fixed finite number of origins if zero is one of them. The other origins may be any functions of $m$ (Lean, [`finite_origins`](../lean/RegularSecond/Origins/Main.lean), [note](../notes/regular-finite-phase.md)).

## Why

**The size of the gain.** The loss with $m$ bins is its mean plus noise. The noise has standard deviation of order $\sqrt m/n$, since it adds up $m$ nearly independent terms of order $1/n$. Near $m_0$ the mean is flat: under (S) about $m_0^{3/4}$ values of $m$ have a mean within $\gamma_n$ of the best.
Grids with different $m$ soon fall out of step, so their noises are nearly independent, apart from a part that all share. The best of $N$ such noises is lower than the mean by $\sqrt{2\log N}$ standard deviations. That gives $\sqrt{m_0\log m_0}/n$.

**Why the training score fails.** Cross-validation and AIC use the same counts as the histogram. The noise that lowers the loss of a grid raises its score, so these rules pick against hindsight. A smooth pilot does not know the grid. What it gets wrong is nearly the same for all grids.

**Exact recovery.** The best and the second best loss differ by an amount of order $\sqrt{m_0}/(n\sqrt{\log n})$, that is $\gamma_n/\log n$. The chance that they differ by less than $\varepsilon$ times this is at most $C\varepsilon$ for large $n$ (Lean, [`second_rare`](../lean/RegularSecond/Gap/Final.lean)). The error of the spline score is smaller than that, except on few grids, too few to contain the winner.

### Where the steps are

| Step | Lean | Text |
|:--|:--|:--|
| The formula | [Formula](../lean/RegularSecond/Formula/Main.lean) | [unit interval](../notes/regular-formula.md), [line](../notes/regular-formula-line.md) |
| The value under (S), shares | [Noise](../lean/RegularSecond/Noise/Main.lean) | [second order](../notes/regular-second-order.md), [ranking](../notes/regular-ranking.md) |
| Exact recovery | [Recovery](../lean/RegularSecond/Other/Recovery.lean) | [unit interval](../notes/regular-exact.md), [line](../notes/regular-exact-line.md), [eight origins](../notes/regular-eight-exact.md) |
| Tails | [Threshold](../lean/RegularSecond/Upper/Threshold.lean) | [tails](../notes/regular-second-order-tails.md) |

The [paper](../note/regular-grid.pdf) has the first results on width and origin.

## Open

* Can a rule match hindsight to first order in $\gamma_n$ for *every* $f\in H^1[0,1]$? Probably not. Outside (S) a small wave in $f$ can move the best $m$, and it may be too weak to be seen in the data.
* Let $0<b\le\frac12$, and let the integral in (S) be at most of order $t^{2b}$. Then $\limsup\Gamma_n/\gamma_n\le\sqrt{\frac43(1-\frac b2)}$ (Lean, [`gain_unit`](../lean/RegularSecond/Modulus/Main.lean)). This is $1$ under (S), and tends to $2/\sqrt3$ as $b\to0$. Is it attained for $b<\frac12$?

## Earlier work

* **AIC and cross-validation.** The [survey](../survey.md#earlier-work) has it. That they match hindsight to first order in the loss is known in close forms.
* **The question is known for kernel estimates, with other answers.** Hall and Marron ([1987](https://doi.org/10.1007/BF00363516)) and Hall and Johnstone ([1992](https://doi.org/10.1111/j.2517-6161.1992.tb01892.x)) find that hindsight gains order $\frac1n$ there, and that no rule gets all of it.
  For equal bins the gain is larger, of order $n^{-5/6}\sqrt{\log n}$, and a rule can get all of it to first order. The reason is that the loss of a kernel estimate is smooth in the width, while histograms with different numbers of bins have nearly independent noise ([comparison](../../literature/bins-and-penalties.md#the-same-question-for-kernels)).
* **Smoothing before scoring** is the idea behind the rules of Hall and Johnstone, and behind the spline rule.
* **The origin.** Stone ([1984](https://digicoll.lib.berkeley.edu/record/85658/files/34.pdf)) lets a rule choose both width and origin from a finite list, and matches the least loss to first order in the loss. That does not show how much hindsight gains.
* **Not found:** the formula for the gain, exact recovery of the hindsight grid, the shares in the table, and the moment condition. The [check](../../literature/bins-and-penalties.md#hindsight-over-the-width-and-the-origin) was a limited search. Three papers on loss against risk for kernels could not be opened.
