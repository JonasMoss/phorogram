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

Not yet written.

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

Formula (1) needs a fixed density, a large sample and a cost that settles within a natural length.

### Six limits

**Jumps.** At a jump there is no slope, and so no natural length. Someone who knows $f$ just cuts there.

**Theorem 8.1 (jumps)** (**Lean**, [`jumps`](lean/Survey/Domains.lean)). *For every density $f$ of bounded variation on $[0,1]$ the oracle has $n^{2/3}\,\mathbb EL_*\to CJ$, where $f'$ is the derivative almost everywhere. One rule, computed from the sample alone, has this limit for all of them.*

Simple pilots pay. With a Gaussian kernel pilot of one fixed width, reflected at the ends, the mean loss is at least of order $n^{-1/2}$ for every small width, if $f$ jumps inside $[0,1]$ and is in $H^1$ between its jumps
(**Lean**, [`jump_floor`](lean/PilotJump/Main.lean), [entry](entries/attainment.md#5-tails-and-jumps)).

**Tails.** The loss needs no condition on them. On the whole line Theorem 8.1 still holds (**Lean**, [`unbounded`](lean/Survey/Domains.lean)). The number of bins does. On $[0,1]$ it is of order $n^{2/3}$ ([section 7](#7-what-the-best-histogram-looks-like)), but in a heavy tail the best histogram puts bins around
single observations.

**Theorem 8.2 (tails)** (**Lean**, [`no_sublinear_rate`](lean/RateLadder/Sublinear.lean)). *Let $r_n>0$ and $r_n/n\to0$. Some smooth, positive, symmetric density in $H^1(\mathbb R)$ decreases on $[0,\infty)$, and for it the least number of occupied bins of a best histogram, divided by $r_n$, tends to infinity in probability.*

So no rate below $n$ covers all tails ([entry](entries/best-partition.md#1-the-number-of-bins)).

**Weak trends.** Let the slope shrink until the whole interval is less than one natural length. This is the setting of [Theorem 4.4](#4-a-pilot-picks). To first order the loss of the oracle then depends on the slope and not on $n$, and formula (1) is far too large
([entry](entries/attainment.md#weak-trends)).

**Whole classes.** All limits are for one $f$ at a time. Over all densities with bounded slope no rule keeps up with the oracle ([Theorem 4.3](#4-a-pilot-picks)). Even near one good density, no estimator has the limit $CJ$ uniformly.

**Theorem 8.3 (near one density)** (**Lean**, [`local_bound`](lean/Survey/TautString.lean)). *Let $f$ be a positive $C^1$ density on $[0,1]$, not uniform. There is $A$ such that for all large $n$ every estimator, histogram or not, has a density $g$ with $|g-f|\le An^{-1/3}$ everywhere, rising and falling where $f$ does, at which its mean
loss is at least $0.34\,n^{-2/3}J(f)$. This is more than $1.04\,CJ(f)n^{-2/3}$.*

Such a $g$ bends unseen, within a few natural lengths ([entry](entries/taut-string.md#4-the-string-as-a-pilot)).

**Very small widths.** Fit by least squares with $k$ bins of width at least $w$. If $w$ is tiny, the fit finds the closest pairs of observations and puts a spike on them.

**Theorem 8.4 (close pairs)** (**Lean**, [`perfect_short`](lean/ShortBins/Main.lean)). *Let $f\in H^1[0,1]$ be a positive density, not uniform. Let $n^{\kappa}\le n^2w\le n^{3/5-\kappa}$ for some $\kappa>0$ and all large $n$, and let each fit be within $\tau$ of the best score, with $(n^2w)^{2/3}\tau\to0$. Let $L_k$ be the loss with $k$ bins, $k\le1/w$. Then*
$$
(n^2w)^{2/3}\,\mathbb E\min_kL_k\;\to\;3^{-1/3}\int_0^1|f'|^{2/3}.
$$

For $w=n^{-3/2}$ this is order $n^{-1/3}$ in place of $n^{-2/3}$, and $J$ is gone ([entry](entries/bin-number.md#5-when-is-hindsight-itself-poor)).

**Flat densities.** If $f$ is uniform, the natural length is infinite and one bin has loss zero. But chance makes finer partitions fit perfectly too.

**Theorem 8.5 (birthdays)** (**Lean**, [`bins_count_trees`](lean/StepCounts/TreeLaw.lean)). *Let $f$ be uniform on $[0,1]$ and $n\ge1$. Almost surely there is one finest best partition. It has $r$ occupied bins with probability $r\,n(n-1)\cdots(n-r+1)/n^{r+1}$, for $1\le r\le n$.*

That is the number of people one can ask before a birthday repeats, if a year has $n$ days. For $n=1000$ the mean is about 40 ([entry](entries/best-partition.md#2-what-is-in-the-bins)).

### Eight open problems

1. **The price of not knowing the slope.** Let $f$ be increasing, and take the worst mean loss of a histogram rule over increasing densities within $Bn^{-1/3}$ of $f$, for large $n$ and then large $B$. What is the least value, and can one rule reach it and also have $CJ$ at every fixed $f$?
   Theorem 8.3 is a lower bound. It would say how good the [taut string](entries/taut-string.md#open) is.
2. **Equal bins or fitted bins?** Let $f=3x^2$, where all natural lengths are equal and equal bins reach $C_{\rm fix}J$. Does the limit in [Theorem 5.1](#5-the-fit-picks) exceed this by a fixed amount, for all widths $c$ and prices? Simulations say yes, and there are [proofs for some widths and prices](entries/width-and-price.md#1-width-of-order-n-13).
   If so, searching for edges does not pay when natural lengths are nearly equal.
3. **CART with central cuts.** Let CART cut only in the middle half of each bin, start from one bin, and prune with $f$ known. Is its limiting loss above $C_{\rm fix}J$? Yes, for positive $C^1$ densities with $f'\ne0$, if it starts from given blocks, twice the best bin width, and cuts each once (**Lean**, [`middle_half_sample`](lean/MiddleCut/Sample.lean)).
   This would show a popular method losing to the simplest one ([entry](entries/fitted-trees.md#5-cuts-in-the-middle-half-against-equal-bins)).
4. **Does greedy splitting have a constant?** Does $n^{2/3}$ times the loss in [Theorem 3.6](#3-the-truth-picks) converge, or does it wave for ever with $\log n$? Simulations see no wave. In the local model, a rule that cuts only at midpoints [has one](entries/greedy.md#2-the-constant) (**Lean**). So $0.29$ may not be one number.
5. **What is a choice of cuts worth?** Let a tree, built with $f$ known, cut each bin only at $q$ equally spaced fractions. How fast does its constant fall to $C$? The excess is at least of order $q^{-2}$ and at most of order $q^{-1/2}$, up to logarithms (**Lean**, [`equal_price`](lean/CountGap/Upper.lean)).
   This tells how many candidates a tree needs.
6. **Are equally spaced edges best?** In [Theorem 3.4](#3-the-truth-picks), zoom in on a line plus noise and allow $r$ edges per natural length. Is equal spacing best for every $r$? Is $\varphi$ decreasing? Both are known only in part ([entry](entries/oracle-loss.md#open)).
7. **How random is the number of bins?** Let $f\in H^1[0,1]$ be constant on no interval. Is the variance of the number of bins of the best histogram at most $Cn$, and is the number asymptotically normal? Both hold for [well-behaved densities](entries/best-partition.md#3-how-random-the-number-is) (**Lean**). This says how much the picture varies between samples.
8. **How large must $n$ be?** At what rate does $n^{2/3}\,\mathbb EL_*$ approach $CJ$ in Theorem 3.1? No rate is proved. With one, the constants would say something about a given sample.
