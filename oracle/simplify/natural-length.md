# Is the natural length the organizing idea?

*Written by an AI agent. A second AI agent has [checked](../reviews/natural-length-referee.md) the formulas against the entries and the main Lean statements, and corrected them here. It did not rerun the simulations, check the Lean proofs or judge the literature. No human has read this. A proposal for the survey. The entries keep the exact statements and their status. A mark is repeated here only where it decides something.*

## The answer

**Use the natural length as the coordinate system, not as the backbone.** At $x$ it is $\ell=(f/(nf'^2))^{1/3}$ ([definition](../entries/oracle-loss.md#natural-lengths)). It takes $f$ and $n$ out of nearly every first-order result. But the number $r$ of bins per natural length does not explain the loss. The taut string and the best partition with as many bins both have $r\approx1.33$. They cost $0.664$ and $0.231$.

What explains the loss is **who picks the bins, and from which list of partitions**. The first half is the [earlier proposal](map.md). For most lists the size that counts is $g$, the number of places on offer per natural length. But one rule escapes it: the taut string is picked by the fit among all places, and costs only $0.664$.

![Left: loss against bins per natural length. Right: loss against places to cut per natural length.](natural-length.svg)

*Simulation, except the green curve and the string. CART\* may cut only in the middle half of a bin. "Best price" is the best on a grid of prices. On the right, $g$ is the number of allowed edges per natural length for the lowest curve, and one over the least width for the other two. The mesh is $\frac1{64}$ for the trees and $\frac1{16}$ for the best fit, and finer meshes raise that curve. Code: [natural-length.py](natural-length.py).*

## Four numbers

| Number | Meaning | Size |
|:--|:--|:--|
| $T=\Theta n^{1/3}$ | natural lengths in $[0,1]$ | grows like $n^{1/3}$ |
| $N=nf\ell=(n^2f^4/f'^2)^{1/3}$ | expected observations in one | grows like $n^{2/3}$ |
| $g$ | places on offer in one: allowed edges, or one over the least width | set by the method |
| $r$ | bins used in one | set by us, or an outcome |

The other letters are in the [table of symbols](../README.md#symbols). $T$ is used only here. $N$ is as in [the entry on the best partition](../entries/best-partition.md#setting), which writes $r$ for $g$. $N$, $g$ and $r$ depend on $x$. Allowed edges are counted by $g$ here, to tell them from the bins in use.

The local model is the limit $T,N\to\infty$. Then only $g$, $r$ and the rule are left, and the loss is $\int\theta f\,\psi\,dx$ times $n^{-2/3}$ ([one formula](../entries/oracle-loss.md#one-formula)). $\psi$ is the loss per natural length, in units of $f/n$.

## 1. Can every method be a point in the plane of $r$ and loss?

| Method | $r$ | Loss | |
|:--|--:|--:|:--|
| Equal bins, or any fixed bins | $r$ | $r+\frac1{12r^2}$ | a curve, least at $(0.55,0.825)$ |
| Best partition with $r$ bins | $r$ | $E(r)$ | a curve, and the lower limit for every method |
| Best partition, or best fit to a good pilot | $\infty$ | $0.220$ | no point, only a height |
| Taut string | $1.328$ | $0.664$ | a point. That it has no more bins is a conjecture |
| Greedy, best of 2, 16 or 256 random cuts | $1.04$, $2.13$, $4.58$ | $0.723$, $0.419$, $0.311$ | points |
| Greedy, all cuts | $\infty$ | $0.29$ | perhaps with a tiny wave in $\log n$ |
| Halving, pruned by the truth | $0.86$ | $0.72$ | a wave of half a percent, so not quite a point |
| CART\*, pruned by the truth | $0.46$ | $0.89$ | a point |
| CART\*, best price | $0.26$ | $1.79$ | a point |
| Fit with least width and price, best pair found | $0.41$ | $1.06$ | a surface, rises on finer meshes |
| Fit just above the critical price $\Lambda$ | $(6\Lambda)^{-1/3}$ | $\frac1{12r^2}=\frac12\,6^{-1/3}\Lambda^{2/3}$ | on the curve for few bins, as $\Lambda\to\infty$ |
| Fit just below it | twice that | three times that | with its own $r$ it is $\frac1{r^2}$, twelve times the curve for few bins |

So yes for nearly all, and the repository has the numbers. The critical price is nicer than expected. **$r$ tends to zero there, not to infinity.** The price makes the bins so long that only bias is left, and the rule lands on the common left end of all the oracle curves (this rewrites [Theorem 2](../entries/width-and-price.md#2-the-jump-at-the-critical-price)).

But the plane is a picture of results. Except for fixed bins, $r$ does not determine the loss. Few bins explain [2.6 percent](../notes/string-budget.md#the-answer) of what the string loses to the best partition.

## 2. Tunings in natural lengths

Call a rule **scale-free** if its law in natural lengths is the same at every $x$.

| Rule or tuning | Scale-free? | What it costs if not |
|:--|:--|:--|
| Taut string, any tube in the allowed range | Yes. The radius cancels | |
| Greedy, halving, cuts at shares of the parent | Yes, up to the wave | |
| Price per bin for likelihood, or proportional to the height for least squares | Yes, if $g$ is the same everywhere. The price is then the same number $\lambda$ at every $x$ | |
| The same price per bin for least squares | No. It counts as $\lambda/f(x)$ | $0.361$, for the best number of bins, against $0.273$ for $\frac12+x$, $w=n^{-1/2}$, in units of $(\Lambda/n)^{2/3}$ ([entry](../entries/bin-number.md#5-when-is-hindsight-itself-poor)) |
| Equal bins | No. $r\propto1/\theta(x)$ | the factor $F=(\int f'^2)^{1/3}/J$ |
| Least width $w=cn^{-1/3}$ | No. It counts as $c\,\theta(x)$ | the best constant is of the order $J\,(1+\log F)^{2/3}$ |
| Least width far below $n^{-1/3}$ | Nearly. $\theta$ only shifts $2\log g$ by a constant | nothing to first order |
| Allowed edges with density $\rho$ | Only if $\rho\propto\theta$ | that is not the best $\rho$ for squared error |
| Pilot | Need not be. A mean squared error of $o(n^{-2/3})$ is enough. So a window must be many natural lengths long, and short enough in $x$ for the bias. For the number of bins any $b\to0$ with $nb^3\to\infty$ will do. For the loss it need not ([kernels](../notes/attainment.md#1-statements)) | nothing to first order |

[Theorem 1 on least widths](../entries/width-and-price.md#1-width-of-order-n-13) is formula (1) again where $f'\ne0$: its integrand is $\theta f\,R(c\theta,\lambda)$, where $R(\delta,\lambda)$ is the loss at slope one, least width $\delta$ and price $\lambda$. Flat pieces add a term of their own, for noise that is fitted there.

## 3. Is a constant $r$ the best way to spend a budget?

**For squared error, no.** Each natural length weighs $f/n$, so bins should go where $f$ is large.

* With a limited number of free bins the best $r$ is $P'(t/f)$ (Lean, [`share_attains`](../lean/EdgePlaces/Share.lean)). $P$ is concave, so $r$ does not fall where $f$ is larger. With many bins it grows like $f^{1/6}$. For allowed edges a constant $r$ is never best (Lean, [`equal_not_best`](../lean/EdgePlaces/Short.lean)).
* If all bins are fixed and their number is free, a constant $r=6^{-1/3}$ is best (Lean, [`only_kogure`](../lean/FixedPlaces/Main.lean), among placements bounded below).
* The mistake is small for free bins: at most about 2 percent at $r=1.33$ for three densities (Simulation).

**For chi-square loss, yes.** There the weight $f$ is replaced by $1$. For $f\in H^1[0,1]$ with $f>0$ on $[0,1]$, not uniform, the best loss $\int(H-f)^2/f$ with at most $\nu n^{1/3}$ bins, times $n^{2/3}$, tends to $\Theta E(\nu/\Theta)$. No way to share the bins has a smaller $\int\theta E(r)$, and the constant $r=\nu/\Theta$ attains it (Lean, [the theorem](../entries/oracle-loss.md#other-weights-in-the-loss)).

*Why a constant is best.* $E(r)=\sup_{s\ge0}(P(s)-rs)$, so for each $s\ge0$
$$\int\theta E(r)\ge\Theta P(s)-s\int\theta r\ge\Theta P(s)-s\nu .$$
The supremum of the right side over $s$ is $\Theta E(\nu/\Theta)$. The left side is defined, since $E\ge P(0)=C>0$. It may be infinite, as $E(0)=\infty$. $\square$

By Jensen's inequality the same holds in the formula (**Paper**, checked by a second AI agent) for every convex curve $\psi$ that does not increase, such as the excess $r^{-p}$. If $\psi$ increases somewhere, it holds when the whole budget must be used. For bins fixed before the data $\psi=r+\frac1{12r^2}$ is least at $6^{-1/3}$, so the best is $r=\min\{\nu/\Theta,6^{-1/3}\}$ everywhere.
So in every row of [the lemma](../entries/oracle-loss.md#where-the-edges-go) the best density of edges becomes $\theta/\Theta$. For a given number of allowed edges this is open, since $\varphi$ is not known to be convex, or even to decrease.

For the likelihood loss, that the formula is the limit for samples is a **Conjecture**. Two cases are known, both for twice the Kullback–Leibler loss. The heights are mixed with a uniform density of weight $\frac1n$, in the second case only if a bin is empty. In both cases every natural length has the weight one.

* Just above the critical price the limit is $\frac12 6^{-1/3}\,\Theta\,(\Lambda/n)^{2/3}$ (Lean, [`price_jump`](../lean/Penalised/FastExample.lean) with $\gamma=0$, for positive $f\in C^2$ with $f'\ne0$).
* The best number of equal bins costs $C_{\rm fix}\,(\int f'^2/f)^{1/3}n^{-2/3}$ (Lean, [`risk_level`](../lean/RegularSecond/AIC/LogCosts.lean), with the conditions [there](../entries/regular.md#aic-and-cross-validation)). That is (1) with $r=\nu/\theta$, the best $\nu$, and weight one.

So the budget $\nu=\int\theta r$ is $r\Theta$ for constant $r$. Keep $\nu$ for theorems about budgets, and $r$ for everything else.

## 4. $T$ as the effective sample size

* **Weak trends are the case $T\to0$.** For $1\pm b_n(x-\frac12)$ with $b_n\to0$ we have $T\sim(nb_n^2)^{1/3}$, so the condition $\sqrt n\,b_n\to0$ in [attainment](../entries/attainment.md#7-can-one-sample-size-work-for-a-whole-class) says exactly $T\to0$. In units of $1/n$ one bin costs $T^3/12$ and the oracle $T^3/60$ (Lean, there). At the other end, for a fixed $f$ close to $1$ and $n\to\infty$, the best fixed bins cost about $0.826\,T$ and the oracle $0.220\,T$. So hindsight gains a factor 5 at one end and 3.75 at the other. What happens in between is not known.
* **Equal bins at second order, for likelihood.** Let all natural lengths be equal, and put $a=6^{-1/3}T$. AIC picks about $a\approx0.55\,T$ bins, and hindsight gains the share $\frac23\sqrt{\log a/a}$ of the loss, to first order (from the sizes in [equal bins](../entries/regular.md#aic-and-cross-validation)). For squared error the share is $\sqrt{\int f^2}$ times this, so there $T$ is not enough. Nor does it give the constants in Theorems 6.1 and 6.2 of the survey, $\frac12$ for AIC and another one for cross-validation.
* **Peaks and flat parts.** A flat part has no natural lengths. It costs an oracle nothing, but a fit with least width $cn^{-1/3}$ pays there to first order. At a peak the formula gives an infinite length at one point. This does not matter to first order, but the string's bin at a smooth mode still has a share of order $n^{-1/6}$ of its loss.

## 5. The number of places, $g$

**When the truth or a good pilot picks, more places help.** When the fit to the same data picks and pays per bin, they hurt, because the best of $g$ independent noise terms is about $2\log g$. A price of another kind, or cuts that must stay away from the ends of the parent, can avoid this.

| Who picks, and how | Loss per natural length for large $g$ |
|:--|:--|
| Truth, best partition on an equal grid | $0.220+0.153\,g^{-1/2}$ to first order. At $g=64$ the excess is $0.026$, not $0.019$ (Simulation). If $g$ grows with $n$, the excess has order $g^{-1/2}$ up to $g\approx N$ and $\sqrt N/g$ beyond |
| Fit, any partition, at the best price | $\frac12 6^{-1/3}(2\log g)^{2/3}$ |
| Taut string, all places | $0.664$ |
| CART, even if the truth prunes | order $(\log\log g)^{2/3}$ |
| Cuts at shares of the parent that stay away from the ends, with a high price | bounded |

For the fit with a price and for CART, $g=\ell/w$, and the least width $w$ must be well above $\log n/n$. The row for the fit is why the critical price is $\Lambda=2\log(n^{-1/3}/w)$, which is $2\log g$ up to a constant. Up to a constant factor, a search over $g$ places costs as much as having only $n/\Lambda$ observations. Results on other quantities fit the same scale.

* **Four resources have their threshold at order one per natural length**, that is at order $n^{1/3}$ in all. A fixed multiple of $n^{1/3}$ leaves a gap to $C$, and $C$ can be reached if and only if the multiple tends to infinity. Below that order they differ.

  | Resource | Loss if there is less than order one | Lean |
  |:--|:--|:--|
  | [Bins](../entries/oracle-loss.md#2-how-many-bins-are-needed) | larger order than $n^{-2/3}$ | [`threshold_iff`](../lean/Threshold/Final.lean) |
  | [Allowed edges](../entries/oracle-loss.md#3-allowed-edges-fixed-before-the-data), if well placed, as on an equal grid | larger order than $n^{-2/3}$ | [`menu_excess`](../lean/MenuOrder/Main.lean) for every set, [`menu_upper`](../lean/MenuOrder/Menus.lean) for sets with small gaps |
  | [Changes of bin width](../entries/freedom.md#2-runs), if their number tends to infinity | $C_{\rm fix}$, as without the sample | [`oracle_gap_iff`](../lean/PseudoRegular/Critical.lean), [`capG_strictAnti`](../lean/PseudoRegular/RunFifth.lean), [`supercritical_l1`](../lean/PseudoRegular/RunSuper.lean) |
  | [Information about the sample](../entries/freedom.md#1-nats), in nats | $C_{\rm fix}$ | [`budget_iff`](../lean/Information/Main.lean), [`sharp_budget_iff`](../lean/HaarRisk/FiniteRate.lean) |

  Not every resource is like this. [Fractions](../entries/freedom.md#3-cuts-at-a-few-fractions) at which a tree may cut are not counted per natural length, and a fixed number of them leaves a gap at every $n$. And more [regions fixed in advance](../entries/freedom.md#2-runs), with equal bins in each, do harm in the end.
* **The oracle's bin count** is $\kappa\sqrt N$ per natural length. On an equal grid the least count has order $\min\{g,g^{1/5},\sqrt N\}$, where the first term is the least if $g<1$. This rewrites [`grid_count_full`](../lean/GridH1/FullCount.lean), which is Lean for the mean count on all of $[0,1]$, for $f$ positive and not uniform. There $g$ stands for $Gn^{-1/3}$ and $N$ for $n^{2/3}$. It is not a statement at each $x$.
* **A kernel pilot's count** is $\sqrt N\,\beta^{-1/2}\,\Phi(\beta^3)$ per natural length, where $\beta=b/\ell$ is the bandwidth in natural lengths ([formula](../notes/limit-law.md#1-statements), rewritten). For large $\beta$ this is $\kappa\sqrt N$ again.

## What does not fit

* **Jumps.** The natural length is zero there. A jump costs the free oracle nothing to first order, but the picture does not say why.
* **Extremes over the whole sample.** The thresholds $w\approx\log n/n$ and $n^2w\approx1$ come from the emptiest bin and the closest pair of observations. So does the likelihood at $w=\frac1n$, where counts are not normal.
* **A fixed number of bins.** Factor four holds for any natural length. The fitted cut misses the best one by a distance of order one natural length, but the constant depends on all bins together.
* **Coarse grids under weak trends.** The condition $\lvert b_n\rvert G\le4$ compares bias with single observations.
* **Exact identities and normal limits.** The latter add up $T$ nearly independent stretches, so the picture suggests their scale and nothing more.
* **Uniformity.** How well a rule can do near $f$ depends on how long a line it may assume. That is not in $g$ or $r$. Near every positive $C^1$ density that is not uniform, some density costs any rule more than $1.04\,CJ$ ([Theorem 6 there](../entries/taut-string.md#4-the-string-as-a-pilot)). So "a pilot picks as well as the truth" is a statement about one fixed $f$.
* **The number of bins and what is in them.** Two partitions can have nearly the same loss, one with two bins per natural length and one with $\kappa\sqrt N$. Neither who picks nor $g$ says which.

## How it fits with the map

The columns of [the map](map.md) stay: truth, pilot, fit. Its rows become values of $g$ with a way of proposing: none, a list, a tree, all cuts. Its colours become the table in section 5. One cell needs a repair: equal bins have $0.83$ only if $f'^2/f$ is constant. For $6x(1-x)$ they have $1.14$ in the same unit.

## Verdict

*Accepted by Jonas on 1 January 2027 as the outline of the survey. The working version is in [CONSOLIDATION.md](../../CONSOLIDATION.md#the-survey).*

**Coordinate system: yes. Backbone: no.** The backbone is the question *who picks, and from which list of partitions*. The first version of this proposal had *among how many places per natural length* as the second half. That is the right measure where the truth picks from a grid, or where the fit pays per bin. It fails in three places:

* The taut string. The fit picks, among all places, and the loss stays at $0.664$. What saves it is the kind of price, not the number of places.
* With all places on offer, the truth can cost $0.22$ (best partition), $0.29$ (greedy) or grow like $(\log\log g)^{2/3}$ (pruning a tree that the fit has grown). What differs is how the list was made.
* Other limits on the oracle are measured in bins, runs or nats.

So $g$ belongs in the sections on allowed edges and on fits, and not in the title of the survey. The sections could be these.

| Section | Holds |
|:--|:--|
| 1. The natural length | the four numbers, the local model, formula (1), the weight $f$ and what other losses change |
| 2. Nobody picks | Kogure, equal bins, few bins. $r$ is the only choice |
| 3. The truth picks | $C$, then the price of each resource: bins, edges, runs, information, tree fractions, greedy cuts |
| 4. A pilot picks | matching the oracle. Averages over many natural lengths, the string as a pilot, limits of uniformity |
| 5. The fit picks | $2\log g$, the critical price, least width, number of bins, CART, balanced trees. The taut string, with a price on the ups and downs of the height and not on bins |
| 6. Picking among few | equal bins and AIC at second order, factor four for a fixed number of bins |
| 7. What the best histogram looks like | $\kappa\sqrt N$ bins per natural length, their contents, grids, fluctuations |
| 8. Where the picture ends | jumps, weak trends, extreme widths, exact identities, open problems |

Compared with the earlier outline, rules that match the oracle move ahead of fitted bins, and equal bins with AIC get a section of their own.
