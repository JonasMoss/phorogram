# Is the natural length the organizing idea?

*Written by an AI agent. No human has read this. A proposal for the survey. The entries keep the exact statements and their status. A mark is repeated here only where it decides something.*

## The answer

**Use the natural length as the coordinate system, not as the backbone.** At $x$ it is $(f/(nf'^2))^{1/3}$ ([definition](../entries/oracle-loss.md#natural-lengths)). It takes $f$ and $n$ out of nearly every first-order result. But the number $r$ of bins per natural length does not explain the loss. The taut string and the best partition with as many bins both have $r\approx1.33$. They cost $0.664$ and $0.231$.

What explains the loss is **who picks the bins, and among how many places per natural length**. The first half is the [earlier proposal](map.md). The second half is the number that it lacked.

![Left: loss against bins per natural length. Right: loss against places to cut per natural length.](natural-length.svg)

*Simulation, except the green curve and the string. CART\* may cut only in the middle half of a bin. "Best price" is the best on a grid of prices. On the right, $q$ is the number of allowed edges per natural length for the lowest curve, and one over the least width for the other two. The mesh is $\frac1{64}$ for the trees and $\frac1{16}$ for the best fit, and finer meshes raise that curve. Code: [natural-length.py](natural-length.py).*

## Four numbers

| Number | Meaning | Size |
|:--|:--|:--|
| $N=\Theta n^{1/3}$, $\Theta=\int(f'^2/f)^{1/3}$ | natural lengths in $[0,1]$ | grows like $n^{1/3}$ |
| $m=(n^2f^4/f'^2)^{1/3}$ | expected observations in one | grows like $n^{2/3}$ |
| $q$ | places on offer in one: allowed edges, or one over the least width | set by the method |
| $r$ | bins used in one | set by us, or an outcome |

The local model is the limit $N,m\to\infty$. Then only $q$, $r$ and the rule are left, and the loss is $\int\theta f\,\psi\,dx$ times $n^{-2/3}$ with $\theta=(f'^2/f)^{1/3}$ ([one formula](../entries/oracle-loss.md#one-formula)). $\psi$ is the loss per natural length.

## 1. Can every method be a point in the plane of $r$ and loss?

| Method | $r$ | Loss | |
|:--|--:|--:|:--|
| Equal bins, or any fixed bins | $r$ | $r+\frac1{12r^2}$ | a curve, least at $(0.55,0.826)$ |
| Best partition with $r$ bins | $r$ | $E(r)$ | a curve, and the lower limit for every method |
| Best partition, or best fit to a good pilot | $\infty$ | $0.220$ | no point, only a height |
| Taut string | $1.328$ | $0.664$ | a point. That it has no more bins is a conjecture |
| Greedy, best of 2, 16 or 256 random cuts | $1.04$, $2.13$, $4.58$ | $0.723$, $0.419$, $0.311$ | points |
| Greedy, all cuts | $\infty$ | $0.29$ | perhaps with a tiny wave in $\log n$ |
| Halving, pruned by the truth | $0.86$ | $0.72$ | a wave of half a percent, so not quite a point |
| CART\*, pruned by the truth | $0.46$ | $0.89$ | a point |
| CART\*, best price | $0.26$ | $1.79$ | a point |
| Fit with least width and price, best pair found | $0.41$ | $1.06$ | a surface, rises on finer meshes |
| Fit just above the critical price $L$ | $(6L)^{-1/3}$ | $\frac1{12r^2}$ | on the curve for few bins |
| Fit just below it | twice that | three times that | far above every curve |

So yes for nearly all, and the repository has the numbers. The critical price is nicer than expected. **$r$ tends to zero there, not to infinity.** The price makes the bins so long that only bias is left, and the rule lands on the common left end of all the oracle curves (this rewrites [Theorem 2](../entries/width-and-price.md#2-the-jump-at-the-critical-price)).

But the plane is a picture of results. Except for fixed bins, $r$ does not determine the loss. Few bins explain [2.6 percent](../notes/string-budget.md#the-answer) of what the string loses to the best partition.

## 2. Tunings in natural lengths

Call a rule **scale-free** if its law in natural lengths is the same at every $x$.

| Rule or tuning | Scale-free? | What it costs if not |
|:--|:--|:--|
| Taut string, any tube in the allowed range | Yes. The radius cancels | |
| Greedy, halving, cuts at shares of the parent | Yes, up to the wave | |
| Price per bin for likelihood, or proportional to the height for least squares | Yes | |
| The same price per bin for least squares | No. It counts as $\lambda/f(x)$ | $0.361$, for the best number of bins, against $0.273$ for $\frac12+x$, $w=n^{-1/2}$ ([entry](../entries/bin-number.md#5-when-is-hindsight-itself-poor)) |
| Equal bins | No. $r\propto1/\theta(x)$ | the factor $(\int f'^2)^{1/3}/\int(f\lvert f'\rvert)^{2/3}$ |
| Least width $w=cn^{-1/3}$ | No. It counts as $c\,\theta(x)$ | the best constant grows like the $\frac23$ power of the logarithm of the same factor |
| Least width far below $n^{-1/3}$ | Nearly. $\theta$ only shifts $2\log q$ by a constant | nothing to first order |
| Allowed edges with density $\rho$ | Only if $\rho\propto\theta$ | that is not the best $\rho$ for squared error |
| Pilot | Need not be. Its window must be many natural lengths long and short in $x$ | nothing to first order |

[Theorem 1 on least widths](../entries/width-and-price.md#1-width-of-order-n-13) is formula (1) again: its integrand is $\theta f\,R(c\theta,\lambda)$, where $R(\delta,\lambda)$ is the loss at slope one and least width $\delta$.

## 3. Is a constant $r$ the best way to spend a budget?

**For squared error, no.** Each natural length weighs $f/n$, so bins should go where $f$ is large.

* With a limited number of free bins the best $r$ is $P'(t/f)$, which varies with $f$ (Lean, [`share_attains`](../lean/EdgePlaces/Share.lean)). For menus a constant $r$ is never best (Lean, [`equal_not_best`](../lean/EdgePlaces/Short.lean)).
* If all bins are fixed and their number is free, a constant $r=6^{-1/3}$ is best (Lean, [`only_kogure`](../lean/FixedPlaces/Main.lean), among placements bounded below).
* The mistake is small for free bins: at most about 2 percent at $r=1.33$ for three densities (Simulation).

**For chi-square loss, yes.** There the weight $f$ is replaced by $1$. For $f\in H^1[0,1]$ with $f>0$ on $[0,1]$, the best loss $\int(H-f)^2/f$ with at most $\lambda n^{1/3}$ bins, times $n^{2/3}$, tends to $\Theta E(\lambda/\Theta)$ if $f$ is not uniform. No way to share the bins has a smaller $\int\theta E(r)$, and the constant $r=\lambda/\Theta$ attains it (Lean, [the theorem](../entries/oracle-loss.md#where-the-edges-go)).

*Why a constant is best.* $E(r)=\sup_{s\ge0}(P(s)-rs)$, so $\int\theta E(r)\ge\Theta P(s)-\lambda s$ for each $s\ge0$. Take the supremum over $s$. $\square$

In the formula the same holds for any convex $\psi$, so also for fixed bins and for excesses $r^{-p}$ (**Paper**). The powers of $f$ in [the lemma](../entries/oracle-loss.md#where-the-edges-go) then disappear in every row. For menus of a given length it is open, since $\varphi$ is not known to be convex. For the likelihood loss, that the formula is the limit for samples is a **Conjecture**, with one exception. Just above the critical price the limit of twice the Kullback–Leibler loss is $\frac12 6^{-1/3}\,\Theta\,(L/n)^{2/3}$ (Lean, [`price_jump`](../lean/Penalised/FastExample.lean) with $\gamma=0$). There every natural length costs the same.

So $\lambda=\int\theta r$ is $r\Theta$ for constant $r$. Keep $\lambda$ for theorems about budgets, and $r$ for everything else.

## 4. $N$ as the effective sample size

* **Weak trends are the case $N\to0$.** For $1\pm b_n(x-\frac12)$ we have $N\sim(nb_n^2)^{1/3}$, so the condition $\sqrt n\,b_n\to0$ in [attainment](../entries/attainment.md#7-can-one-sample-size-work-for-a-whole-class) says exactly $N\to0$. In units of $1/n$ one bin costs $N^3/12$ and the oracle $N^3/60$. For $N\to\infty$ the best fixed bins cost $0.826N$ and the oracle $0.220N$. Hindsight gains a factor 5 at one end and 3.75 at the other.
* **Equal bins at second order.** If all natural lengths are equal, AIC picks among about $0.55N$ bins, and what hindsight gains is the share $\frac23\sqrt{\log a/a}$ of the loss, with $a=6^{-1/3}N$. So $N$ gives the size of the effect. It does not give the constants $\frac12$ and $(1+3r)^{-1/2}$ in [the survey](../survey.md#equal-bins-aic-and-hindsight).
* **Peaks and flat parts.** A flat part has no natural lengths and costs nothing. At a peak the formula gives an infinite length at one point. This does not matter to first order, but the string's bin at a smooth mode still has a share of order $n^{-1/6}$ of its loss.

## 5. The number of places, $q$

**When the truth or a good pilot picks, more places help.** When the fit to the same data picks, they hurt, because the best of $q$ independent noise terms is about $2\log q$.

| Who picks, and how | Loss per natural length for large $q$ |
|:--|:--|
| Truth, any of the places | $0.220+0.153\,q^{-1/2}$. If $q$ grows with $n$, the excess has order $q^{-1/2}$ up to $q\approx m$ and $\sqrt m/q$ beyond |
| Fit, any partition, at the best price | $\frac12 6^{-1/3}(2\log q)^{2/3}$ |
| CART, even if the truth prunes | order $(\log\log q)^{2/3}$ |
| Cuts at shares of the parent that stay away from the ends, with a high price | bounded |

This is why the critical price is $L=2\log q$: up to a constant, a search over $q$ places costs as much as having only $n/L$ observations. It also puts results on other quantities on one scale.

* **Every resource has its threshold at order one per natural length.** This holds for [bins](../entries/oracle-loss.md#2-how-many-bins-are-needed), allowed edges, [changes of bin width](../notes/pseudo-regular.md) and [information about the sample](../notes/information-theorem.md). A fixed amount always leaves a gap to $C$. An amount that tends to infinity closes it.
* **The oracle's bin count** is $\kappa\sqrt m$ per natural length. On a grid the least count has order $\min\{q,q^{1/5},\sqrt m\}$ (this rewrites [`grid_count_full`](../lean/GridH1/FullCount.lean), Lean, for positive $f$).
* **A kernel pilot's count** depends on the density only through its bandwidth in natural lengths, apart from the usual $\sqrt f$ ([formula](../notes/limit-law.md#1-statements)).

## What does not fit

* **Jumps.** The natural length is zero there. A jump costs the free oracle nothing to first order, but the picture does not say why.
* **Extremes over the whole sample.** The thresholds $w\approx\log n/n$ and $n^2w\approx1$ come from the emptiest bin and the closest pair of observations. So does the likelihood at $w=\frac1n$, where counts are not normal.
* **A fixed number of bins.** Factor four holds for any natural length. The fitted cut misses the best one by order one natural length, but the constant depends on all bins together.
* **Coarse grids under weak trends.** The condition $\lvert b_n\rvert G\le4$ compares bias with single observations.
* **Exact identities and normal limits.** The latter add up $N$ nearly independent stretches, so the picture suggests their scale and nothing more.
* **Uniformity.** How well a rule can do near $f$ depends on how long a line it may assume. That is not in $q$ or $r$.

## How it fits with the map

The columns of [the map](map.md) stay: truth, pilot, fit. Its rows become values of $q$ with a way of proposing: none, a list, a tree, all cuts. Its colours become the table in section 5. One cell needs a repair: equal bins have $0.83$ only if $f'^2/f$ is constant. For $6x(1-x)$ they have $1.14$ in the same unit.

## Verdict

**Coordinate system: yes. Backbone: no.** The backbone is the question *who picks, and among how many places per natural length*. The survey would have these sections.

| Section | Holds |
|:--|:--|
| 1. The natural length | the four numbers, the local model, formula (1), the weight $f$ and what other losses change |
| 2. Nobody picks | Kogure, equal bins, few bins. $r$ is the only choice |
| 3. The truth picks | $C$, then the price of each resource: bins, edges, runs, information, tree fractions, greedy cuts |
| 4. A pilot picks | matching the oracle. Averages over many natural lengths, the string as a pilot, limits of uniformity |
| 5. The fit picks | $2\log q$, the critical price, least width, number of bins, CART, balanced trees. The taut string as the scale-free rule without a price |
| 6. Picking among few | equal bins and AIC at second order, factor four for a fixed number of bins |
| 7. What the best histogram looks like | $\sqrt m$ bins per natural length, their contents, grids, fluctuations |
| 8. Where the picture ends | jumps, weak trends, extreme widths, exact identities, open problems |

Compared with the [current outline](../../CONSOLIDATION.md#the-survey), rules that match the oracle move ahead of fitted bins, and equal bins with AIC get a section of their own.
