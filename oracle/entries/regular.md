# Equal bins, chosen after seeing the sample

*Written by an AI agent. No human has read this. The [literature check](../../literature/bins-and-penalties.md#hindsight-over-the-width-and-the-origin) was limited, and does not cover heavy tails, so nothing here is claimed to be new.*

## The answer

Cut $[0,1]$ into $m$ equal bins. Someone who knows the density *and* the sample can pick the best $m$ for that sample. How much does this hindsight gain over the best number fixed beforehand, and how much of it does a rule like AIC get?

**To first order there is nothing to gain.** One number chosen from the data cannot change the leading term of the loss, of order $n^{-2/3}$. In probability this is [Burman's](#earlier-work) (1985). With free edges hindsight divides the loss by nearly four, but that takes a choice in every [natural length](oracle-loss.md#natural-lengths) ([freedom](freedom.md)).

**At second order one number describes a rule.** Hindsight gains $\Gamma$, of order $n^{-5/6}\sqrt{\log n}$. A rule gets a share $\rho$ of it, and $\rho$ is the correlation between the noise in its score and the noise in the loss. Hindsight has $\rho=1$, and the best fixed number has $\rho=0$.

* **Smoothing first gets everything.** Fit a coarse linear spline to the same data and take the histogram closest to it. With probability tending to one this is the *same* $m$ that hindsight picks.
* **The usual rules do worse than a fixed number.** AIC has $\rho=-\frac12$ for likelihood loss. Cross-validation has a $\rho$ between $-1$ and $0$.

Second order is not small. For $f=\frac12+x$, likelihood loss and $n=10^5$, hindsight still saves 16 percent of the expected loss of the best fixed number, and the expected loss of AIC is 19 percent above it ([Simulation](#aic-at-real-sample-sizes)).

## Setting

$X_1,\dots,X_n$ are independent with density $f$ on $[0,1]$. $H_m$ is the histogram with $m$ equal bins, and $L_m$ is its loss. This is $\int_0^1(H_m-f)^2$, unless we say likelihood. Put
$$
\bar L=\inf_{m\ge1}\mathbb E L_m,\qquad \Gamma=\bar L-\mathbb E\inf_{m\ge1}L_m .
$$
$\bar L$ is the expected loss of the best number fixed beforehand, and $\Gamma$ is the **hindsight gain**. Names after *short:* are readable restatements of the theorems in Lean, collected in [one folder](../lean/Survey/README.md). The conditions are

* **(A)** $f\in H^1[0,1]$, that is, $f$ is the integral of a derivative with $\int f'^2<\infty$. And $f$ is not constant.
* **(S)** For some $a$ and all $0<t\le1$, $\int_0^{1-t}(f'(x+t)-f'(x))^2dx\le at$. Corners are allowed. A bounded second derivative is enough (Lean, [`unit_of_second`](../lean/SmallClaims/TwoDerivs.lean)).

The density $\frac12+x$ satisfies both. The scales are
$$
m_0=\Bigl(\frac n6\int f'^2\Bigr)^{1/3},\qquad \gamma_n=\Bigl(\int f^2\Bigr)^{1/2}\frac{\sqrt{m_0\log m_0}}n .
$$
The best $m$ is about $m_0$. Under (A) $n^{2/3}\bar L\to C_{\rm fix}(\int f'^2)^{1/3}$ with $C_{\rm fix}\approx0.8255$ (Lean, [`equal_limit`](../lean/FixedPlaces/Main.lean); known, [Freedman and Diaconis 1981](https://doi.org/10.1007/BF01025868), Theorem 1.7), and hindsight has the same limit (Lean, [`subcritical_oracle`](../lean/PseudoRegular/StageB.lean) with one run).
Under (S) hindsight gains about $\gamma_n$, by Theorem 1. That is the share $\frac23(\int f^2)^{1/2}\sqrt{\log m_0/m_0}$ of $\bar L$, or 16 percent for $f=6x(1-x)$ and $n=5\cdot10^5$, where $m_0=100$.

## One number describes a rule

**The loss is its mean plus noise.** The noise adds up $m$ nearly independent terms of order $\frac1n$, so its size is $\sqrt m/n$. Under (S) about $N=m_0^{3/4}$ values of $m$, up to logarithms, have a mean loss within $\gamma_n$ of the best ([why](../simplify/few-theorems.md#the-hindsight-gain-of-equal-bins)).
Two grids with different $m$ soon fall out of step. So their noises have a part in common, two thirds of the variance, and the rest is nearly independent. The common part does not affect the choice. The rest has standard deviation about $(\frac{2m_0}3\int f^2)^{1/2}/n$, and the lowest of $N$ such noises is about $\sqrt{2\log N}$ standard deviations below zero. The product is $\gamma_n$.

**A rule sees another noise.** Suppose that its score is a multiple of the mean loss, plus a term common to all $m$, plus noise. It chooses among nearly the same $N$ grids, but takes one where the noise of the *score* is about lowest. Let $\rho$ be the correlation of the two noises, after removing what all grids share. Where the noise of the score is lowest, the noise of the loss is expected to be $\rho$ times its own lowest value. So
$$
\text{loss of the rule}\;=\;\bar L-\rho\,\Gamma+o(\Gamma).
$$
We call $\rho$ the **share** of the rule.

**Why usual scores lean the wrong way.** AIC and cross-validation measure the fit on the same counts that make up the histogram. Noise that lowers the loss of a grid tends to raise its score, so $\rho<0$. A spline does not know the grid. Its errors are nearly the same for all grids, so they do not matter.

### The general theorem

For squared error this is one theorem. Let $p_j$ be the probability of bin $j$, $\xi_j=N_j-np_j$ the noise of its count $N_j$, and $f_m$ the mean of $f$ in each bin. Fix numbers $a_0,\dots,a_K$ and $v$, and put $a_{K+1}=0$ and $s=a_0+2\sum_{l=1}^Ka_l$. The noise of a score is a *local form*
$$
Z(m)=\frac m{n^2}\Bigl[s\sum_{j=1}^m\xi_j^2-\sum_{l=1}^Ka_l\sum_{j=1}^{m-l}(\xi_{j+l}-\xi_j)^2\Bigr]+\frac vn\sum_{i=1}^n(f_m-f)(X_i),\quad\text{minus its mean}.
$$
The noise of the loss itself is exactly the case $K=0$, $a_0=1$, $v=0$. With $u=\int ff'^2/(\int f'^2\int f^2)$, put
$$
\rho=\frac{a_0-a_1}\sigma,\qquad \sigma^2=\sum_{l=0}^K(a_l-a_{l+1})^2+\tfrac34uv^2 .
$$

**Theorem** (Lean, [`share_law`](../lean/RegularSecond/Share/Main.lean)). *Assume (A), (S) and $\sigma>0$. Let $M(m)=\frac mn+\frac1{12m^2}\int f'^2$, the leading part of the mean loss. With probability tending to one, let the score be*
$$
c+\alpha_nM(m)+Z(m)+R(m)\qquad\text{for all } n^{1/3}/\log n\le m\le n^{1/3}\log n .
$$
*Here $c$ may depend on the sample but not on $m$, and $\alpha_n$ is not random, stays above a positive constant and is $n^{o(1)}$. The rest $R$ is small: for every $\theta>0$, with probability tending to one,*

* (R1) *$|R|\le\theta\alpha_nM$ for all these $m$,*
* (R2) *$|R|\le\theta\,[\alpha_n(M-\min M)+\gamma_n]$ if $|m-m_0|\le\frac12m_0$.*

*Then every $\hat m$ with the least score in this range has $(\bar L-L_{\hat m})/\Gamma\to\rho$ in probability.*

Lean divides by $\gamma_n$. The step to $\Gamma$ is [`HasShare.over_gain`](../lean/RegularSecond/Share/Rows.lean). For $f=\frac12+x$ the theorem applies to hindsight, biased cross-validation and cross-validation (Lean, [`ramp_shares`](../lean/RegularSecond/Share/Example.lean)).
In Lean $\rho$ is the formula above. That it is the limit of the correlation is separate (Paper, AI-refereed, [Theorem 1 of the note](../notes/regular-ranking.md#1-results), which also allows other local forms).

*Idea.* Among the good grids the least value of $Z$ is about $-\sigma\gamma_n$. For small $t>0$ the forms $Z\pm tD$, with $D$ the noise of the loss, have their least values near $-(\sigma\pm t\rho)\gamma_n$. So where $Z$ is least, $D$ must be near $-\rho\gamma_n$.

For AIC the same argument gives $\rho=-\frac12$ (Paper, AI-refereed, [section 13.3 there](../notes/regular-ranking.md#133-what-survives-comparison-between-grids)). The general theorem does not cover it, because the loss is another one.

## What hindsight gains

**Theorem 1 (the value)** (Lean, [`hindsight_unit`](../lean/RegularSecond/Noise/Main.lean)). *Under (A) and (S), $\Gamma/\gamma_n\to1$.*

Without (S) the mean loss can have bumps as a function of $m$. Then the number of good grids matters.

**Theorem 2 (every density in $H^1$).** *Assume (A). Let $N_n(t)$ be the number of $m\ge1$ with $\mathbb E L_m\le \bar L+t\gamma_n$.*

* *Hindsight gains what the lowest of $N_n(t)$ noises gives, minus the price $t$ of admitting so many grids* (Lean, [`formula_unit`](../lean/RegularSecond/Formula/Main.lean)):
$$
\frac{\Gamma}{\gamma_n}-\sup_{t\ge0}\Bigl[\sqrt{\frac43\,\frac{\log N_n(t)}{\log m_0}}-t\Bigr]\to0 .
$$
* *All limit points of $\Gamma/\gamma_n$ lie in $[0,2/\sqrt3]$, and for some $f\ge\frac12$ they fill this interval* (Lean, [`limit_points_unit`](../lean/RegularSecond/Values/Main.lean)).

Theorem 1 and the range $[0,2/\sqrt3]$ follow from the formula (Paper, checked by a second AI agent, [derivation](../simplify/few-theorems.md#the-hindsight-gain-of-equal-bins)).
(S) is close to necessary for Theorem 1. Some $f\ge\frac12$, whose slope has every smoothness exponent below $\frac12$, has $\Gamma/\gamma_n\to0$ along a subsequence (Lean, [`sharp_unit`](../lean/RegularSecond/Counter/Unit.lean)).
Between the two cases, let $0<b\le\frac12$, and let the integral in (S) be at most of order $t^{2b}$. Then $\limsup\Gamma/\gamma_n\le\sqrt{\frac43(1-\frac b2)}$ (Lean, [`gain_unit`](../lean/RegularSecond/Modulus/Main.lean)). This is $1$ under (S), and tends to $2/\sqrt3$ as $b\to0$. Whether it is attained for $b<\frac12$ is not known, and [not pursued](../../THREADS.md#drop).

## Rules computed from the sample

**The spline rule.** Let $g$ be the least squares continuous linear spline on $\lceil cn^{1/4}\rceil$ equal cells, fitted to the same sample, with any fixed $c>0$. The rule minimizes $\int(H_m-g)^2$ over $n^{1/3}/\log n\le m\le n^{1/3}\log n$.

**Theorem 3 (hindsight can be found)** (Lean, [`exact_choice_unit_rate`](../lean/RegularSecond/Other/Recovery.lean); short: [`spline_count`](../lean/Survey/SplineCount.lean)). *Assume (A) and (S). There is $p>0$ such that for all large $n$, except with probability at most $n^{-p}$, the spline rule has one minimizer, and this is the only $m\ge1$ with the least loss for the sample.*

*Idea.* The best loss stands out. The chance that the second best is within $\varepsilon\sqrt{m_0}/(n\sqrt{\log n})$ of it is at most $C\varepsilon$ for large $n$, already under (A) (Lean, [`second_rare`](../lean/RegularSecond/Gap/Final.lean)). This distance is of order $\varepsilon\gamma_n/\log n$. The error of the spline score is smaller, except on a few grids, too few to contain the winner.

**Theorem 4 (shares).** *Assume (A) and (S). The rules in the table have the share $\rho$. Let $\hat m$ be the choice. "Mean" says that $(\bar L-\mathbb E L_{\hat m})/\Gamma\to\rho$, and "probability" says that $(\bar L-L_{\hat m})/\Gamma\to\rho$ in probability. As before, $u=\int ff'^2/(\int f'^2\int f^2)$.*

| Rule | Share $\rho$ | Sense | Status |
|:--|--:|:--|:--|
| Hindsight itself | $1$ | probability | Lean, [`hindsight_share`](../lean/RegularSecond/Share/Rows.lean) |
| Spline rule | $1$ | probability | Lean, [`spline_share`](../lean/RegularSecond/Share/Rows.lean) |
| Spline rule | $1$ | mean | Paper, [stability](../sim/regular/aggregate/stability.md) |
| The same with a [weighted mean](../sim/regular/aggregate/regular.py) of splines, the uniform density and some bumps as $g$ | $1$ | mean | Lean, [`gain_empirical_unit`](../lean/RegularSecond/Aggregate/Gain.lean) |
| Differences of counts up to $K\ge1$ bins apart, with the [best weights](../notes/regular-ranking.md#1-results) | $\bigl(1-\frac3{(K+1)(2K+1)(2K+3)}\bigr)^{1/2}$ | probability | Lean, [`best_share`](../lean/RegularSecond/Share/Rows.lean) |
| $K=1$, biased cross-validation: least $\frac m{n^2}\bigl[10n+\sum_j(N_{j+1}-N_j)^2\bigr]$, with counts $N_j$ | $3/\sqrt{10}$ | probability | Lean, [`biased_cv_share`](../lean/RegularSecond/Share/Rows.lean) |
| $m_0$ with an estimate of $\int f'^2$, if its relative error is $o(n^{-1/12}(\log n)^{1/4})$ in probability, rounded to a coarse list | $0$ | probability | Lean, [`plug_in_share`](../lean/RegularSecond/Share/PlugIn.lean) |
| Leave-one-out cross-validation | $-(1+3u)^{-1/2}$ | probability | Lean, [`cv_share`](../lean/RegularSecond/Share/Rows.lean) |
| Leave-one-out cross-validation | $-(1+3u)^{-1/2}$ | mean | Lean, [`squared_costs`](../lean/RegularSecond/AIC/Squared.lean); short: [`cross_cost`](../lean/Survey/EqualBins.lean) |
| AIC, for likelihood loss and if $f\ge\varepsilon>0$ | $-\frac12$ | mean | Lean, [`classical_cost`](../lean/RegularSecond/AIC/LogCosts.lean); short: [`aic_cost`](../lean/Survey/EqualBins.lean) |

The last two rows choose from all $m\ge1$, the estimate of $m_0$ from its list, and the others from the range of $m$ above. The row with a weighted mean takes the smallest $m$ if there are ties. A coarse list has a member within $O(n^{-1/12}m)$ of every $m$ in this range, but only $n^{o(1)}$ members within $n^{-1/12}(\log n)^{1/4}m$. One is $\lceil(1+n^{-1/12})^j\rceil$, $0\le j<n$ (Lean, [`geometric_coarse`](../lean/RegularSecond/Share/List.lean)). The [table of selectors](../notes/regular-results.md) has more rules, on all domains, and says where the proofs are.

* **What follows from the general theorem.** Hindsight, both rules with differences of counts, and cross-validation in probability are cases of it, with a short check each. The spline rule follows from Theorem 3 and the case of hindsight.
  The estimate of $m_0$ is not a case. It chooses among few grids, and there the loss is close to its mean. The rows in the mean need bounds on rare samples, and for AIC the loss is another one. These have their own proofs.
* **Share below one.** For squared error, a rule with such a share in probability almost never picks the $m$ of hindsight (Lean, [`exact_failure_of_share_lt_one`](../lean/RegularSecond/Noise/Share.lean)).
* **The spline rule needs (S) too.** For each $c$ there is an $f\ge\frac12$ just outside (S) for which its loss minus that of hindsight, divided by $\gamma_n$, tends to infinity in probability along a subsequence (Lean, [`spline_sharp`](../lean/RegularSecond/Counter/Failure.lean)).

### AIC and cross-validation

Theorems [6.1 and 6.2 of the survey](../survey.md#equal-bins-aic-and-hindsight) state the last two rows in full. Both rules also match hindsight to first order: $\mathbb E L_{\hat m}/\mathbb E\inf_mL_m\to1$. They hold for every choice among ties with a measurable $L_{\hat m}$, and [such choices exist](../notes/regular-ranking.md#1515-the-expected-likelihood-cost-over-all-counts-in-lean).

**AIC** minimizes $-\frac1n\sum_i\log H_m(X_i)+\frac{m-1}n$, which is the usual AIC divided by $2n$. The loss is $L_m=\int_0^1f\log(f/H_m)$. If a bin is empty, the loss, but not AIC, uses $(1-\frac1n)H_m+\frac1n$ in place of $H_m$.
Without this change the expected loss of AIC is infinite for every $n\ge2$, already if (A) holds and $f>0$ on $(0,1]$ (Lean, [`aic_kl_top`](../lean/SmallClaims/AicEmpty.lean)).

**Cross-validation** minimizes $-\int H_m^2+\frac2{n-1}\bigl(m-\int H_m^2\bigr)$.

* **The sizes for likelihood.** Put $a=\bigl(\frac n6\int f'^2/f\bigr)^{1/3}$ and $\gamma_n'=\sqrt{a\log a}/(2n)$. Under the conditions for AIC, $\Gamma/\gamma_n'\to1$ (Lean, [`gain_limit`](../lean/RegularSecond/AIC/LogCosts.lean)) and $\bar L=\frac{3a}{4n}+o(\Gamma)$ (Lean, [`risk_level`](../lean/RegularSecond/AIC/LogCosts.lean)).
* **A better penalty does not help.** Replace the penalty by the exact expected gap between loss and training score, up to a constant, which only someone who knows $f$ can do. The shares stay the same, for AIC (Lean, [`perfect_cost`](../lean/RegularSecond/AIC/LogCosts.lean)) and for cross-validation (Lean, part of [`squared_costs`](../lean/RegularSecond/AIC/Squared.lean)).
* **Example.** For $\frac12+x$ we have $u=\frac{12}{13}$, so cross-validation has the share $-\sqrt{13}/7\approx-0.52$ (Lean, [`ramp_lscv`](../lean/RegularSecond/AIC/Example.lean)). AIC has $-\frac12$ (Lean, [`ramp_aic`](../lean/RegularSecond/AIC/Example.lean)), with $\int f'^2/f=\log3$ (Lean, [`ramp_fisher`](../lean/RegularSecond/AIC/Example.lean)). These are shares of two different gains.

We have no theorem on the squared error of the number that AIC picks. One should expect a loss already at first order (**Conjecture**). AIC aims at the best number for likelihood, which is $\rho$ times the best number for squared error, with $\rho^3=\int\frac{f'^2}f\big/\int f'^2$. Inserted in $\frac mn+\frac1{12m^2}\int f'^2$, this gives the factor $\frac{2\rho+\rho^{-2}}3\ge1$. For nine densities with $\rho$ from $0.45$ to $1.6$, all of which meet (S), the exact mean squared error at the number that is best in the mean for likelihood, $n=10^5$, is within 2 percent of this (**Computer-assisted**, [card](../benchmark/cards/equal-choice.md)). That says nothing about the number that AIC picks on a sample.
It is $1$ only for $\rho=1$. For $\frac12+x$ it is $1.001$. For a bump with mass $0.3$ and half-width $0.05$ on $\frac12+x$ it is $1.17$, and a small simulation by an AI agent gave $1.16$ and $1.20$ at $n=10^4$ and $10^5$, with standard errors $0.03$ and $0.04$.

### AIC at real sample sizes

Take $f=\frac12+x$ and likelihood loss (Simulation, [code](../sim/regular/aic/ramp.py), [output](../sim/regular/aic/ramp.csv)). Standard errors are at most 0.012 for the gain and 0.03 for the extra loss, in units of $\gamma_n'$.

| $n$ | Best fixed $m$ | Hindsight gain $/\gamma_n'$ (limit 1) | Extra loss of AIC over $\bar L$ $/\gamma_n'$ (limit $\frac12$) | Extra loss / gain (limit $\frac12$) | AIC loss / hindsight loss (limit 1) |
|--:|--:|--:|--:|--:|--:|
| 1,000 | 6 | 0.59 | 1.37 | 2.33 | 2.08 |
| 10,000 | 12 | 0.63 | 0.98 | 1.55 | 1.64 |
| 100,000 | 26 | 0.67 | 0.80 | 1.19 | 1.43 |

**The limits come slowly.** Up to $n=10^5$ AIC lost more than hindsight gained, not half as much. In squared error, for $6x(1-x)$, the three gains in units of $\gamma_n$ were (Simulation, [table](../notes/regular-without-pilot.md#6-simulation))

| $n$ | Hindsight (limit 1) | Spline rule, best of three $c$ (limit 1) | Cross-validation (limit $-0.63$) |
|--:|--:|--:|--:|
| 4,000 | 0.65 | 0.60 | $-1.01$ |
| 110,000 | 0.70 | 0.69 | $-0.85$ |

At these sizes $c$ matters, and no single one is best for all densities.

**What is not covered.** The limits hold for one fixed $f$ on the known interval $[0,1]$, without a bound at a given $n$ or uniformity over $f$. Without (S) some densities bounded away from zero, with (A), have more than one limit point for the share of AIC (Paper, [AI-refereed](../notes/regular-ranking.md#14-how-much-smoothness-does-aic-need)).

## The origin, and densities on the line

On the line or the half-line a grid has a width $h>0$, and on the line also an origin. Let $f$ and $f'$ be square integrable there. The integrals in (S), $m_0$ and $\gamma_n$ run over the whole domain, and the loss is squared error. An *integer grid* has $h=\frac1m$, $m\ge1$, and origin zero.
The [table of selectors](../notes/regular-results.md) has more results and sharper conditions.

* **A free origin adds nothing to first order in $\gamma_n$.** Under (S), $\Gamma/\gamma_n\to1$ for the integer grids. The same holds for all widths, and on the line for all widths and origins, if also $\mathbb E(\log^+|X|)^{1/4}<\infty$ (Lean, [`hindsight_line`](../lean/RegularSecond/LineFormula/Hindsight.lean)).
* **Under (S) the integer grids are enough.** The best expected loss over them and over all grids differ by $o(\gamma_n)$ (Lean, [`integer_menu_cost`](../lean/RegularSecond/LineFormula/Menus.lean)). Without (S) this can fail (Lean, [`separation`](../lean/RegularSecond/Split/Main.lean)).
* **The moment is about data far away,** which a tiny change of width moves across many edges. On the line it is enough for a gain of $O(\gamma_n)$, also without (S) (Lean, [`threshold_upper`](../lean/RegularSecond/Upper/Threshold.lean)). No smaller positive power is (Lean, [`threshold_sharp`](../lean/RegularSecond/Sharp/Moment.lean)).
* **Rules from the sample.** Under (S) a spline rule with knots $cn^{-1/4}$ apart finds the best integer grid (Lean, [`exact_choice_line`](../lean/RegularSecond/LineSpline/Main.lean)). Its score leaves out the pairs $i=j$. With them Lean needs $\int|f'|<\infty$ or $\mathbb E(\log^+|X|)^{1/2}<\infty$.
  Under (S), if the list has $q$ origins for each $m$, fixed beforehand and zero among them, a rule on the line matches hindsight to first order in $\gamma_n$ (Lean, [`finite_origins`](../lean/RegularSecond/Origins/Main.lean)).

## Open

* Can a rule match hindsight to first order in $\gamma_n$ for *every* $f\in H^1[0,1]$? Probably not. Outside (S) a small wave in $f$ can move the best $m$, and it may be too weak to be seen in the data.

## Earlier work

The [literature check](../../literature/bins-and-penalties.md#equal-bins) has the details.

* **Hindsight and cross-validation at first order: Burman** ([1985](https://doi.org/10.1007/BF00532670)). Let $f$ be bounded on $[0,1]$ and not a histogram with equal bins, and let $m\le n^{2-\delta}$ with a small $\delta>0$. Every density with (A) is allowed. Then $L_m/\mathbb EL_m\to1$ in probability, uniformly in $m$ (Lemma 2.1, p. 612). So the least loss is the least expected loss to first order (its Corollary).
  The minimizer of $-\frac{n+2}n\int H_m^2+\frac{2m}n$, nearly our cross-validation, has loss and expected loss within $1+o(1)$ of the least, in probability (Theorem 2.3, p. 613, and section 3a, p. 615). Ours adds expected values, all $m\ge1$ and the second order, which Burman does not treat.
* **AIC and cross-validation match hindsight to first order.** For AIC this is known in close forms (Hall [1990](https://doi.org/10.1007/BF01203164), Saumard and Navarro [2018](https://arxiv.org/abs/1803.02078), by heuristics Taylor [1987](https://doi.org/10.1093/biomet/74.3.636)).
  Rudemo (1982) has the criterion of cross-validation. Besides Burman's, results under various conditions are due to Stone (1985, [report of 1984](https://digicoll.lib.berkeley.edu/record/85658/files/34.pdf)), Celisse ([2014](https://doi.org/10.1214/14-AOS1240)), and Arlot and Lerasle ([2016](https://jmlr.org/papers/volume17/14-296/14-296.pdf)).
* **Upper bounds of our order are known in regression with normal errors.** None has a constant for the gain.
  * *Against hindsight.* Kneip ([1994](https://doi.org/10.1214/aos/1176325498), (1.5), p. 837, and Theorem 2, p. 845) bounds the excess of Mallows' choice for any list of $M$ projections. At our rate the bound has order $n^{-5/6}(\log n)^2$. Bellec ([2018](https://doi.org/10.1214/17-AOS1540), [arXiv](https://arxiv.org/abs/1410.0346), Proposition 3.1, p. 38) bounds the loss of Mallows' choice among $M$ linear estimators by $(1+\epsilon)$ times the least loss plus $C\sigma^2(x+\log M)/\epsilon$, with probability at least $1-2e^{-x}$. For projections $C$ is absolute. At a least loss of order $n^{-2/3}$, with $\sigma^2=\frac1n$ and the best $\epsilon$, the excess is at most of order $n^{-5/6}\sqrt{\log n}$ (this step is ours).
  * *Against the least mean loss.* Hurvich and Tsai ([1995](https://doi.org/10.1093/biomet/82.2.418), Theorem, p. 421) bound the excess of the mean loss at the model that AIC picks. Kneip (Theorem 1) has order $n^{-5/6}$ here without a logarithm, for ordered families, which equal bins are not. For any list of models see also [Tibshirani and Rosset](https://arxiv.org/abs/1612.09415), (45).
  * *Averages do better.* A weighted mean of the $M$ estimators comes within $60\sigma^2\log M$ of hindsight in the mean (Bellec, Theorem 2.1, for projections). A mean of histograms with different $m$ has not equal bins. For a *choice* no such bound holds for all signals (his p. 38, from the thesis of Gerchinovitz). Theorem 3 does not conflict with this, since it has one fixed $f$ with (S).
* **Biased cross-validation** is due to [Scott and Terrell (1987)](https://doi.org/10.1080/01621459.1987.10478550), (1.3), p. 1132. They sum over all integers, for densities on the line. On $[0,1]$ we sum only over neighbouring bins inside. They show that the score is less noisy than cross-validation ((3.20) and (3.24), pp. 1134–1135), but do not compare it with the loss of the histogram.
* **The exact correction.** Arlot and Lerasle (Theorem 6) show that it leaves the variance of differences of the criterion unchanged, up to smaller terms. They link this to the loss by a heuristic.
* **Kernel estimates have other answers.** Hall and Marron ([1987](https://doi.org/10.1007/BF00363516)) and Hall and Johnstone ([1992](https://doi.org/10.1111/j.2517-6161.1992.tb01892.x)) find that hindsight gains order $\frac1n$ there, and that no rule gets all of it. Grund, Hall and Marron ([1994](https://doi.org/10.1080/10485259408832605), Theorem (b), p. 118) have the constant, for expected loss. Mammen ([1990](https://doi.org/10.1016/0167-7152%2890%2990090-t)) shows that a rule can beat the best fixed bandwidth, in the limit law.
  The loss of a kernel estimate is smooth in the width, while histograms with different $m$ have nearly independent noise. Hall and Johnstone also smooth before they score. That the usual scores lean the wrong way is known there too, see Chiu and Marron ([1990](https://doi.org/10.1016/0167-7152%2890%2990014-X)) for regression.
* **The shortest code loses at first order.** It picks fewer bins than AIC by a factor of order $(\log n)^{1/3}$ (Hall and Hannan [1988](https://doi.org/10.1093/biomet/75.4.705), Theorem 2.1, and Yu and Speed [1992](https://doi.org/10.1007/bf01194921), Theorem 2.4). So its loss over the least loss [tends to infinity](../../literature/bins-and-penalties.md#the-shortest-code-picks-too-few-equal-bins), slowly, and it has no share.
* **In $L^1$** a hold-out rule of Devroye and Lugosi ([2004](https://doi.org/10.1007/bf02603004), Theorem 4.2) has mean error within a factor just above 3 of the best fixed width, up to a smaller term, for every density on $[-1,1]$.
* **The origin.** Stone lets a rule choose width and origin from a finite list. This does not show how much hindsight gains.
* **Not found,** also among the [later papers](../../literature/bins-and-penalties.md#later-papers-on-equal-bins) that cite the closest ones: the formula for the gain, exact recovery of the hindsight grid, the shares in Theorem 4, and the moment condition.
