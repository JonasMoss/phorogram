# What can a histogram gain from its bins?

*Working title. A survey in progress, written by an AI agent. No human has read this. Only
[Equal bins, AIC and hindsight](#equal-bins-aic-and-hindsight) in section 6 is written. The plan is in
[CONSOLIDATION.md](../CONSOLIDATION.md#the-survey).*

Each result carries one mark. **Lean** means that the stated theorem is proved in the proof assistant Lean, and the link goes to
the proof. **Paper** means a written proof. **Simulation** means numerical evidence only. The full list
is in [AGENTS.md](../AGENTS.md#status-of-a-result). The symbols are those of the [entries](README.md#symbols).

## 1. The natural length

Not yet written.

## 2. Nobody picks

Not yet written.

## 3. The truth picks

Not yet written.

## 4. A pilot picks

**Can a rule that sees only the sample do as well as the truth?** Yes, to first order, and the recipe is short. First estimate the density, by any good method. Call this estimate $g$ the **pilot**. Then
take the histogram that is closest to $g$. Its heights are the usual ones, computed from the counts. So the sample is used twice: once to decide where the bins go, and once to fill them.

One inequality carries the section. Write $L(H)=\int(H-f)^2$ for the loss of a histogram $H$.

**Theorem 4.1 (use the sample twice)** (**Lean**, [`use_twice`](lean/Survey/Attainment.lean)). *Let $f$ be a density in $H^1[0,1]$, $g$ a square integrable function on $[0,1]$, and $\tau\ge0$. Take any list of partitions.
Let $\widehat H$ be a histogram of the sample from this list, with $\int(\widehat H-g)^2$ within $\tau$ of the least value in the list. Let $L_*$ be the least loss in the list. Then*
$$
\sqrt{L(\widehat H)}\;\le\;\sqrt{L_*}+2\sqrt{\int(g-f)^2}+\sqrt\tau .
$$

*Proof.* Replacing $f$ by $g$ changes the distance to any histogram by at most the distance between $f$ and $g$. We pay this once for $\widehat H$ and once for its best competitor. That is the factor two. $\square$

Nothing here is random, so it does no harm that pilot and heights come from the same data.

**How good must the pilot be?** The loss of the truth is of order $n^{-2/3}$. So a pilot with a mean squared error of smaller order is enough
(**Lean**, [`attain`](lean/Survey/Attainment.lean)). A histogram of the sample is never that good, unless $f$ is uniform. But many smooth estimates are. They follow the slope of $f$ and average over many natural lengths.

**Theorem 4.2 (one rule for all densities)** (**Lean**, [`spline_pilot`](lean/Survey/Attainment.lean) and [`every_class`](lean/Survey/Attainment.lean)). *Let $g_n$ be the least squares fit to the sample by a continuous function that is linear on each of $q$ equal
intervals, where $q$ is a power of two with $q^3\le n$, chosen by cross-validation. Then $n^{2/3}\,\mathbb E\int(g_n-f)^2\to0$ for every density $f\in H^1[0,1]$.*

*For each $n$ fix a list of partitions before the data: all of them, or all with at most $K_n\ge1$ bins, or any nonempty countable list. One rule, computed from the sample alone, picks from the list a histogram whose squared distance
to $g_n$ is within $n^{-3}$ of the least. For every density $f\in H^1[0,1]$ and every number $a$: if $n^{2/3}\,\mathbb EL_*\to a$, then $n^{2/3}\,\mathbb EL(\widehat H)\to a$.*

For all partitions $a=CJ$ with $C\approx0.22$, as in [section 3](#3-the-truth-picks). For a shorter list the rule matches the truth with the same list. Other pilots work too: a Gaussian kernel with cross-validated width, for $H^1$ densities on the whole line
(**Lean**, [`gauss_cv_rule`](lean/KernelCv/Kernels.lean)). There is also a rule for every density of bounded variation on $[0,1]$, so jumps are allowed (**Lean**, [`jumps`](lean/Survey/Domains.lean)). A kernel with one fixed width does not work there. It turns a jump into a ramp,
and the histogram follows the ramp.

**Why does this not chase noise?** The rules of the [next section](#5-the-fit-picks) choose the bins by their fit to the sample, and they do chase it. The two kinds of rule look almost the same. Both make a score small:
$$
\text{fit: }\int H^2-\frac2n\sum_iH(X_i),\qquad\text{pilot: }\int H^2-2\int Hg .
$$
Suppose that five observations happen to lie close together. A narrow bin around them is tall. The first score likes this, since the same five observations vouch for the bar. The second score asks the pilot. It has averaged
over hundreds of neighbours, sees nothing special there, and counts the tall bar as an error. So the noise in the heights is judged by something that hardly shares it.

**The pilot need not even be close to $f$.** It only has to rank the partitions. Add a constant to it, and the same bins are chosen, because all histograms have the same integral. So the pilot $f+100$ is perfect
(**Lean**, [`shift_exact`](lean/SmallClaims/Shift.lean)). What matters is its slope.

**How soon is this true?** Suppose we know that our density $\frac12+x$ is a line, and fit one. This pilot has mean squared error $\frac{11}{12n}$ (**Paper**: only the slope is estimated). By Theorem 4.1 the mean loss is then at most about
$5.3$ times that of the truth at $n=10^3$, $2.0$ times at $10^6$ and $1.3$ times at $10^9$. In practice it is better. With the spline, and edges on a fine grid, the average ratio over six densities was $2.65$, $1.84$ and $1.46$ at $n=125$, $500$ and $2000$
(**Simulation**, [table](entries/attainment.md#2-one-pilot-for-many-partition-classes)).

### What is impossible

So far $f$ was fixed while $n$ grew. No sample size works for all densities at once.

**Theorem 4.3 (no uniform rule)** (**Lean**, [`no_uniform`](lean/Survey/OneRule.lean)). *There is $c>0$ such that for every $A>0$ and all large $n$ the following holds. For every rule that computes a partition from the sample there is a density $f\ge\frac12$ on $[0,1]$
with $|f(x)-f(y)|\le A|x-y|$, at which the rule has at least $1+c$ times the mean loss of the best histogram for the sample.*

*Idea.* Add small waves to $f$, about as long as a natural length. The sample hardly shows which way each wave goes, but the best cuts depend on it.

For a very weak trend the price of not knowing $f$ is a simple number.

**Theorem 4.4 (the factor five)** (**Lean**, [`ratio_five`](lean/WeakTrend/Main.lean)). *Let $b_n\ne0$ and $\sqrt n\,b_n\to0$, and take the two densities $1\pm b_n(x-\frac12)$ on $[0,1]$. For an estimator, take the ratio of its mean loss to that of the best histogram for the
sample, and the larger of the two ratios. The least possible value of this, over all estimators, histograms or not, tends to $5$.*

*Idea.* With $n=1000$ and $b=0.01$ the slope is a tenth of its own standard error. Nobody can see its sign, so nobody beats one flat bin, which costs $b^2/12$. The truth knows the sign. It cuts where the empirical and the true
distribution function happen to agree. Such cuts add no noise, and they bring the loss down to about $b^2/60$.

*Earlier work.* To estimate first and then approximate is a known plan. Kon and Plaskota ([2005](https://doi.org/10.1016/j.jco.2004.11.001)) study it for random functions with a known prior. The [entry](entries/attainment.md) says what differs here,
and has more pilots, tails, a rule that takes linear time, and rules without a pilot.

## 5. The fit picks

Not yet written.

## 6. Picking among few

Not yet written, except for the following subsection.

### Equal bins, AIC and hindsight

**The question.** Cut $[0,1]$ into $m$ equal bins and draw the histogram. AIC is a common way to choose $m$ from
the data. How much worse is its choice than the best $m$?

**The answer.** There are two natural meanings of "best".

* The best *fixed* count has the smallest expected loss. It depends on the density $f$, but not on the sample.
* *Hindsight* picks the count with the smallest loss for the sample at hand. It has to know $f$ and see the sample.

Hindsight beats the best fixed count by some amount $\Gamma$, the **hindsight gain**. AIC loses to the best fixed count, by
$\frac12\Gamma$ in the limit of large samples. So AIC loses half of what hindsight gains. Against hindsight itself it loses $\frac32\Gamma$.
All of this is of second order: $\Gamma$ divided by the loss tends to zero. But it does so slowly, and at ordinary sample sizes AIC does worse than
the limit says ([numbers below](#what-the-numbers-mean-in-practice)).

#### Setting

Let $X_1,\dots,X_n$ be independent with density $f$ on $[0,1]$. For a positive integer $m$ let $N_j$ be the number of observations
in the $j$th of $m$ equal bins. The histogram $H_m$ has height $mN_j/n$ there. **AIC** picks an $m$ that minimizes
$$
-\frac1n\sum_{i=1}^n\log H_m(X_i)+\frac{m-1}n .
$$
This is the usual AIC divided by $2n$. The search is over **all** positive integers $m$. No upper limit is set.

The loss is the Kullback-Leibler divergence
$$
L_m=\int_0^1 f\log\frac f{\tilde H_m},\qquad
\tilde H_m=\begin{cases}H_m&\text{if no bin is empty,}\\(1-\frac1n)H_m+\frac1n&\text{if some bin is empty.}\end{cases}
$$
The second case is needed because the loss of $H_m$ itself is infinite if a bin is empty. The change is made only when the loss is computed. AIC
sees the raw histogram. Without the change the question has no useful answer in expectation: for every $n\ge2$ the expected
loss of $H_m$ at the AIC choice is infinite, already if $f$ is only positive on $(0,1]$ and satisfies (A) below (**Lean**, [`aic_kl_top`](lean/SmallClaims/AicEmpty.lean)). For every $n\ge1$
almost every sample has a minimizer (**Lean**, [`aic_exists`](lean/SmallClaims/AicEmpty.lean)).

Let $\hat m$ be the choice of AIC and put
$$
R^*=\inf_{m\ge1}\mathbb E L_m,\qquad \Gamma=R^*-\mathbb E\inf_{m\ge1}L_m .
$$
So $R^*$ is the expected loss of the best fixed count, and $R^*-\Gamma$ is that of hindsight.

**Conditions on $f$.**

* **(A)** $f$ is not constant on $[0,1]$, and it is the integral of a derivative $f'$ with $\int_0^1 f'^2<\infty$.
* **(S)** For some $A$ and all $0<t\le1$, $\int_0^{1-t}(f'(x+t)-f'(x))^2dx\le At$. Kinks are allowed. Jumps in $f$ are not.
* **(P)** $f\ge\varepsilon$ on $[0,1]$ for some $\varepsilon>0$.

A nonconstant density with a bounded second derivative on $[0,1]$ satisfies (A) and (S) (**Lean**, [`unit_of_second`](lean/SmallClaims/TwoDerivs.lean)). The endpoints may have any height. In Lean, (A) and (S) together are
[`UnitDensity`](lean/RegularSecond/GoalsUnit.lean).

#### Likelihood

**Theorem 1.** *Assume (A), (S) and (P). Let $\hat m$ minimize AIC over all positive integers, with ties broken in any way that makes
$L_{\hat m}$ measurable. Then, for all large $n$, $L_{\hat m}$ is integrable and $\mathbb E L_{\hat m}>R^*$. As $n\to\infty$,*
$$
\frac{\mathbb E L_{\hat m}-R^*}{\Gamma}\to\frac12,\qquad
\frac{\mathbb E L_{\hat m}}{\mathbb E\inf_mL_m}\to1 .
$$
**Lean**: [`classical_cost`](lean/RegularSecond/AIC/LogCosts.lean).

It is enough that $\hat m$ is a minimizer with probability one for all large $n$. Such a measurable rule exists, and it can
take the smallest minimizer. **Lean**: [`likelihood_winner`](lean/RegularSecond/AIC/LogSelector.lean).

**The sizes.** Put $a=\bigl(\frac n6\int_0^1f'^2/f\bigr)^{1/3}$. Under the same conditions
$$
\Gamma=(1+o(1))\frac{\sqrt{a\log a}}{2n},\qquad R^*=\frac{3a}{4n}+o(\Gamma).
$$
**Lean**: [`gain_limit`](lean/RegularSecond/AIC/LogCosts.lean) and [`risk_level`](lean/RegularSecond/AIC/LogCosts.lean).

**A better penalty does not help.** The penalty $(m-1)/n$ is an approximation. Replace it by the exact expected gap between the loss,
up to a constant that does not depend on $m$, and the training score at that $m$. Only someone who knows $f$ could do this. Theorem 1 still
holds, with the same $\frac12$. **Lean**: [`perfect_cost`](lean/RegularSecond/AIC/LogCosts.lean).

**Idea of the proof.** The chance fluctuation that makes the true loss of a grid small makes its AIC score large. Once
the part shared by all grids is removed, the noise in the loss and the noise in the score have correlation $-\frac12$, and a rule that follows the second gets that
share of what following the first would give. The [note](notes/regular-ranking.md#1515-the-expected-likelihood-cost-over-all-counts-in-lean) has the steps.

#### Squared error

For squared error the rule is not AIC. It is **leave-one-out cross-validation**, which minimizes
$$
-\int_0^1H_m^2+\frac2{n-1}\Big(m-\int_0^1H_m^2\Big)
$$
over all positive integers. The loss is $\int_0^1(H_m-f)^2$, with the raw histogram, since empty bins do no harm. Define $R^*$ and $\Gamma$ as before, but with this loss.

**Theorem 2.** *Assume (A) and (S). The density may have zeros. Then the conclusions of Theorem 1 hold for this rule and this loss, with $\frac12$ replaced by*
$$
\frac1{\sqrt{1+3u}},\qquad u=\frac{\int f f'^2}{\int f'^2\int f^2}.
$$
**Lean**: [`squared_costs`](lean/RegularSecond/AIC/Squared.lean). It includes the exact expected correction, which again has the same constant. A
measurable rule that takes the smallest minimizer exists: [`first_winner`](lean/RegularSecond/AIC/Selector.lean). Here
$\Gamma=(1+o(1))\sqrt{\int f^2}\sqrt{b\log b}/n$ with $b=(\frac n6\int f'^2)^{1/3}$: [`hindsight_unit`](lean/RegularSecond/Noise/Main.lean).

The constant depends on $f$ and is at most one. So here "half" is wrong in general. We have no result on the squared error of the count
that AIC picks.

#### An example

For $f(x)=\frac12+x$ all conditions hold. AIC loses $\frac12\Gamma$ in likelihood. Cross-validation loses $\frac{\sqrt{13}}7\Gamma\approx0.52\,\Gamma$ in
squared error. The two $\Gamma$ are different numbers. **Lean**: [`ramp_aic`](lean/RegularSecond/AIC/Example.lean) and [`ramp_lscv`](lean/RegularSecond/AIC/Example.lean) state this in full
for the rule with the smallest minimizer, and [`ramp_fisher`](lean/RegularSecond/AIC/Example.lean) gives $\int f'^2/f=\log3$.

#### What the numbers mean in practice

Take $f(x)=\frac12+x$ and likelihood loss. The last column uses the leading terms above. The others are a
**Simulation** ([code](sim/regular/aic/ramp.py), [output](sim/regular/aic/ramp.csv)). Standard errors are at most 0.012 for the gain and 0.03
for the extra loss, in units of $g=\sqrt{a\log a}/(2n)$, the leading term of $\Gamma$.

| $n$ | Best fixed count | Hindsight gain $/g$ (limit 1) | Extra loss of AIC over the best fixed count $/g$ (limit $\frac12$) | Extra loss / gain (limit $\frac12$) | AIC loss / hindsight loss | The same from the leading terms |
|--:|--:|--:|--:|--:|--:|--:|
| 1,000 | 6 | 0.59 | 1.37 | 2.33 | 2.08 | 1.88 |
| 10,000 | 12 | 0.63 | 0.98 | 1.55 | 1.64 | 1.65 |
| 100,000 | 26 | 0.67 | 0.80 | 1.19 | 1.43 | 1.46 |

Three things follow for this density.

* **The constant $\frac12$ is a fact about very large samples.** Up to $n=10^5$ AIC lost more than hindsight gained, not half as much.
* **"First order" is not "small".** The ratio of the AIC loss to the hindsight loss tends to one, but at $n=10^5$ it was still 1.43. The leading
  terms describe this ratio well, much better than they describe how the difference splits into gain and loss. At $n=10^6$ they give 1.32.
* **A cleverer penalty of the same kind is not the cure.** The cost comes from noise in the training score. Rules that
  smooth the score do better: for squared error, some gain as much as hindsight to first order in $\Gamma$ (**Lean** on $[0,1]$, see the
  [table of selectors](notes/regular-results.md)).

An earlier **Simulation** for cross-validation shows the same pattern: for the density $6x(1-x)$ and squared error the limit is 0.63, but the extra loss divided by the gain was
about 1.6 at $n=4\cdot10^3$ and 1.2 at $n=1.1\cdot10^5$ ([table](notes/regular-without-pilot.md#6-simulation)).

#### What is not covered

* The limits hold for one fixed $f$ as $n\to\infty$. There is no bound at a given $n$, and no uniformity over $f$.
* The constant density is excluded. There one bin has no loss at all.
* The first bin starts at 0 and the interval is known. The origin and the interval are not chosen from the data.
* If (S) is weakened too much, no single constant holds. For likelihood there are densities bounded away from zero, with (A) but without
  (S), for which the first ratio in Theorem 1 has more than one limit point (**Paper**, [AI-refereed](notes/regular-ranking.md#14-how-much-smoothness-does-aic-need)).

#### Earlier work

This section rests on a [literature check](../literature/bins-and-penalties.md#equal-bins) by an AI agent.

* **AIC matches hindsight to first order.** This was known in close forms. Hall ([1990](https://doi.org/10.1007/BF01203164)) shows that AIC and the likelihood
  loss both equal the bias plus $m/(2n)$, up to smaller terms, uniformly for $n^\varepsilon\le m\le n^{1-\varepsilon}$. Saumard and Navarro
  ([2018](https://arxiv.org/abs/1803.02078)) bound the loss of AIC with a slightly raised penalty by $1+O((\log n)^{-1/2})$ times the least loss, with high probability.
  Taylor ([1987](https://doi.org/10.1093/biomet/74.3.636)) has the AIC width by a heuristic expansion.
* **Cross-validation.** Rudemo (1982, Scand. J. Statist. 9, 65–78) has the criterion. First-order results, under various conditions, are due to
  Stone ([1984](https://digicoll.lib.berkeley.edu/record/85658/files/34.pdf)), Celisse ([2008](https://arxiv.org/abs/0811.0802)), and Arlot and Lerasle ([2012](https://arxiv.org/abs/1210.5830)).
* **The exact correction does not help.** For least squares, Arlot and Lerasle show that differences of the criterion have the same variance, up to smaller terms, for
  leave-one-out and for the exact expected penalty. They link this to the loss by a heuristic.
* **The second-order question.** It is known for kernel estimates, with other answers. Hall and Marron ([1987](https://doi.org/10.1007/BF00363516)) find what cross-validation and the best fixed
  bandwidth lose against hindsight. Hall and Johnstone ([1992](https://doi.org/10.1111/j.2517-6161.1992.tb01892.x)) find the least that a rule must lose, and rules that attain it by smoothing the score.
  There hindsight gains only order $\frac1n$, and no rule gets all of it. For equal bins it gains more, and some rules get all of it to first order in $\Gamma$. The check has a [comparison](../literature/bins-and-penalties.md#the-same-question-for-kernels).
* **The constants.** The check did not find $\frac12$ or $(1+3u)^{-1/2}$ for histograms.

## 7. What the best histogram looks like

Not yet written.

## 8. Where the picture ends

Not yet written.
