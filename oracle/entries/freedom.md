# How much freedom does hindsight need?

*Written by an AI agent. No human has read this. A [literature check](../../literature/trees-and-hindsight.md#freedom-nats-runs-and-fixed-fractions) of 31 December 2026 covers nats, runs, fixed fractions and pruning. Some close papers could not be opened, so nothing here is claimed to be new.*

## The answer

A partition chosen after seeing the sample beats every partition fixed before it, by a constant factor. [The best partition for the sample](oracle-loss.md)
has that result, for a choice without limits. Here the choice is limited. How much of the gain is left?

There are many ways to limit an oracle. We can allow it only a list of partitions, or a few facts about the sample, or a few changes of bin width, or cuts at a few fractions.
**In all of them the loss is described by a curve that falls towards the same end**, and for most of them what counts is the freedom per [natural length](oracle-loss.md#natural-lengths), the distance over which the change in the density stands out from the noise.
The number of natural lengths is a multiple of $n^{1/3}$ that depends on $f$. Measured per natural length, the least loss is

* $C_{\rm fix}\approx0.826$ with no freedom, for the best bins fixed before the data,
* $C\approx0.220$ with full freedom.

Nats and runs start at the first number. Too few bins or edges can do worse than it, since they cannot even make the bins fixed before the data.
In the table $r$ counts per natural length. A budget of $\nu n^{1/3}$ in all gives $r=\nu/\Theta$ on average, with $\Theta n^{1/3}$ the [number of natural lengths](oracle-loss.md#natural-lengths).

| What is limited | With little freedom | With much freedom |
|:--|:--|:--|
| **Nats** of information about the sample, $r$ per natural length | starts at $C_{\rm fix}$, gains order $r^{1/2}$ | misses $C$ by order $(\log r/r)^5$ |
| **Runs** of equal bins, $r$ per natural length | starts at $C_{\rm fix}$, gains order $(r\log\frac1r)^{1/2}$ | misses $C$ by order $r^{-5}$ |
| **Bins**, $r$ per natural length ([Theorems 3 and 4](oracle-loss.md#2-how-many-bins-are-needed)) | no bins, no fit: the loss grows like $\frac1{12r^2}$ | misses $C$ by order $r^{-5}$ |
| **Allowed edges**, $r$ per natural length ([Theorems 5 to 7](oracle-loss.md#3-allowed-edges-fixed-before-the-data)) | the loss grows like $\frac1{12r^2}$ | misses $C$ by order $r^{-1/2}$ |
| **Fractions** at which a bin may be cut, $q$ in all | one fraction: about $0.72$ for halving | misses $C$ by at least order $q^{-2}$, and at most $(\log q)^5q^{-1/2}$ if they are equally spaced |

* **A fixed amount per natural length is the threshold.** If the oracle gets $o(n^{1/3})$ nats, or $o(n^{1/3})$ runs, hindsight gains nothing to first order. With any
  positive multiple of $n^{1/3}$ it gains a fixed share. It reaches $C$ only if the multiple tends to infinity (Lean).
* **Nats are the common currency.** A run costs about a logarithm of nats, the price of saying where it starts and how wide its bins are. With this exchange rate the first two rows of the table are one row, [at both ends](#one-exchange-rate).
* **The first nats are worth the most.** The curves start with infinite slope.
* **Pruning alone is worth little.** Fix a balanced tree of cuts before the data and let the oracle prune it as it likes. The loss stays above $0.686$ (Lean). The gain comes from moving the edges. With two
  fractions, 40 and 60 percent, instead of one, the loss falls from about $0.74$ to $0.44$ (Simulation).

## Setting

$X_1,\dots,X_n$ are independent with density $f\in H^1[0,1]$. A histogram has a finite partition into intervals and the usual heights, computed from the counts. Its loss is $L=\int_0^1(\hat f-f)^2$. Put
$$J=\int_0^1(f|f'|)^{2/3},\qquad C_{\rm fix}=\frac3{2\sqrt[3]6}=0.8255\ldots$$
These and the other symbols are in the [common table](../README.md#symbols). As there, $\nu$ is a budget: at most $\nu n^{1/3}$ nats in section 1, and at most $\nu n^{1/3}$ runs in section 2.
In every theorem $f$ is fixed, $n\to\infty$, and "the loss is $c$ per natural length" means $n^{2/3}\,\mathbb E L\to c\,J$. The oracle knows $f$ and the sample. Without limits its loss is $C$ per natural length ([Theorem 1](oracle-loss.md#1-the-least-loss)).
The best partition fixed before the data has $C_{\rm fix}$. Lean has that lower bound in [`classical_floor`](../lean/Information/Floor.lean).

*Not uniform* means that $f$ is not constant on $[0,1]$. All theorems below hold for $f(x)=\frac12+x$, unless a theorem says otherwise. [oracle-loss](oracle-loss.md#setting) has the Lean names.

Two more integrals say where freedom is best spent:
$$J_1=\int_0^1f^{5/3}|f'|^{2/3},\qquad I_5=\int_{f>0}|f'|^{2/3}f^{-1/6}.$$
$J_1$ rules when there is little freedom, $I_5$ when there is much. $I_5$ is the integral of [Theorem 4 on many bins](oracle-loss.md#2-how-many-bins-are-needed), which says when it is finite.

## 1. Nats

Let a description $Y$ of the partition be any random variable, computed from the sample, from $f$ and from outside randomness. Its cost is the mutual information $I(X;Y)$ with the sample, in nats. A nat is $1.44$ bits. Only the partition is charged, not the heights.
A **list of partitions** is finite and fixed before the data. Choosing from a list costs at most the logarithm of its length. So a list is a special case.

Let $D(\nu)$ be the least limiting value of $n^{2/3}\,\mathbb E L$ with at most $\nu n^{1/3}$ nats, and $D_{\rm list}(\nu)$ the same for lists of at most $e^{\nu n^{1/3}}$ partitions. Then $D\le D_{\rm list}$.
(Precisely: the infimum of the numbers $y$ such that for each $\varepsilon>0$ and all large $n$, $(\nu+\varepsilon)n^{1/3}$ nats give $n^{2/3}\,\mathbb E L\le y+\varepsilon$.)

**Theorem 1 (the threshold)** (Lean, [`budget_iff`](../lean/Information/Main.lean) and [`sharp_budget_iff`](../lean/HaarRisk/FiniteRate.lean)). *Let $f$ not be uniform and let $b_n$ be any budgets in nats.*

* *The oracle beats $C_{\rm fix}J$ by a fixed margin for all large $n$ if and only if $b_n\ge c\,n^{1/3}$ for some $c>0$ and all large $n$.*
* *It reaches $CJ$ if and only if $b_n/n^{1/3}\to\infty$.*

*Both hold for descriptions and for lists of partitions.*

With $o(n^{1/3})$ nats the failure is also in probability: for each $\varepsilon>0$ the chance that $n^{2/3}L<C_{\rm fix}J-\varepsilon$ tends to zero (Lean, [`probability_converse`](../lean/Information.lean)).

**Theorem 2 (the curve)** (Lean, [`theorem_one`](../lean/Information/Main.lean), [`sharp_rate`](../lean/Information/SharpRate.lean) and [`high_information`](../lean/HaarRisk/HighInformation.lean)).
*Let $f$ not be uniform. Both $D$ and $D_{\rm list}$ start at $C_{\rm fix}J$, do not increase, and tend to $CJ$.*

* *Few nats.* *As $\nu\downarrow0$, both curves equal*
$$C_{\rm fix}J-\sqrt{\tfrac89C_{\rm fix}J_1\,\nu}\,(1+o(1)).$$
* *Many nats.* *If $I_5<\infty$, then for all large $\nu$ both curves lie between $CJ+c\,I_5^6(\frac{\log\nu}\nu)^5$ and $CJ+c'I_5^6(\frac{\log\nu}\nu)^5$. The constants $c,c'>0$ do not depend on $f$, but how large $\nu$ must be does.*

If $I_5=\infty$, the excess over $CJ$ is of larger order than $(\log\nu/\nu)^5$ (Lean, [`high_information_slow`](../lean/HaarRisk/HighInformation.lean)). For every $f$ that is not uniform the excess is at least $c_f(1+\nu)^{-5}$ for all $\nu\ge0$ (Lean, [`finite_rate_gap`](../lean/HaarRisk/FiniteRate.lean)).

## 2. Runs

A **run** is a longest group of neighbouring bins of the same width. One run is an equal-width histogram. A run may have any number of bins, so a limit on runs is weaker than a limit on bins.
Let $L^{(k)}$ be the least loss for the sample with at most $k$ runs.

**Theorem 3 (few runs, a known target)** (Lean, [`subcritical_oracle`](../lean/PseudoRegular/StageB.lean)). *Let $k_n\ge1$ and $k_n=o(n^{1/3})$. Then $n^{2/3}L^{(k_n)}-T_{k_n}\to0$ almost surely and in mean, where*
$$T_k=C_{\rm fix}\inf\sum_B\Bigl(\int_Bf'^2\Bigr)^{1/3}\Bigl(\int_Bf\Bigr)^{2/3},$$
*with the infimum over partitions of $[0,1]$ into at most $k$ intervals $B$.*

So $T_1=C_{\rm fix}(\int f'^2)^{1/3}$, the value for equal bins, and $T_k\downarrow C_{\rm fix}J$ as $k\to\infty$ (Lean, [`growing_cap_oracle`](../lean/PseudoRegular/StageB.lean) for $T_{k_n}\to C_{\rm fix}J$). Such an oracle does no better than one that fixes its runs before the data:

**Corollary 4 (the threshold)** (Lean, [`oracle_gap_iff`](../lean/PseudoRegular/Critical.lean)). *Let $f$ not be uniform and $k_n\ge1$. Seeing the sample lowers the expected loss of the best partition with at most $k_n$ runs by $o(n^{-2/3})$ if and only if $k_n=o(n^{1/3})$.*

*Proof* (Paper, checked by a second AI agent, [details](../simplify/few-theorems.md#threshold-in-runs)). If $k_n=o(n^{1/3})$, equal bins of the best width in the best regions $B$, both fixed before the data, have at most $T_{k_n}$ in the limit. By Theorem 3 hindsight does no better. Otherwise $k_n\ge\nu n^{1/3}$ for some $\nu>0$ and infinitely many $n$. There hindsight has at most $B_{\rm run}(\nu)<C_{\rm fix}J$ in the limit, by Theorem 5 below, and no partition fixed before the data has less than $C_{\rm fix}J$. $\square$

**Theorem 5 (the curve)** (Lean, [`critical_l1`](../lean/PseudoRegular/StageD.lean), [`supercritical_l1`](../lean/PseudoRegular/RunSuper.lean), [`capG_strictAnti`](../lean/PseudoRegular/RunFifth.lean), [`capG_tendsto_limitingC`](../lean/PseudoRegular/RunEndpoints.lean) and [`capG_tendsto_atTop`](../lean/PseudoRegular/RunDual.lean)).
*Let $f$ not be uniform. If $k_n/n^{1/3}\to\nu>0$, then $n^{2/3}L^{(k_n)}\to B_{\rm run}(\nu)$ in mean. $B_{\rm run}$ is strictly decreasing, from $C_{\rm fix}J$ at $\nu\downarrow0$ to $CJ$ as $\nu\to\infty$. If $k_n/n^{1/3}\to\infty$ the limit is $CJ$.*

**Theorem 6 (the two ends)** (Lean, [`small_budget_saving`](../lean/PseudoRegular/StageG.lean) and [`stageH_large_budget`](../lean/PseudoRegular/StageH.lean)). *Let $f$ not be uniform.*

* *Few runs.* *As $\nu\downarrow0$, $\;B_{\rm run}(\nu)=C_{\rm fix}J-\sqrt{6^{-1/3}\,J_1\,\nu\log\frac1\nu}\,(1+o(1))$.*
* *Many runs.* *If $I_5<\infty$, then as $\nu\to\infty$, $\;\nu^5(B_{\rm run}(\nu)-CJ)\to\frac{5^5}{6^6}(c_UI_5)^6$, with a constant $c_U>0$ that does not depend on $f$.*

The second formula is the one for [few and many bins](oracle-loss.md#2-how-many-bins-are-needed), with $c_U$ for $c_P$. Both are cases of [one theorem](oracle-loss.md#where-the-edges-go) (Lean, [`runs_end`](../lean/EdgePlaces/EndBudgets.lean)). So with many runs, as with many bins, the misses have the same form, and a run is worth more than a bin by a constant factor.
Lean has $\frac12c_P<c_U<c_P$ ([`cU_strict`](../lean/PseudoRegular/StageH.lean)). The excess over $CJ$ is then smaller by the factor $(c_U/c_P)^6$, which is about $0.64$ (Simulation, [note](../notes/pseudo-ratio.md)).

**Where the runs go.** With few of them, a near-optimal oracle changes the bin width most often where $f^{5/3}|f'|^{2/3}$ is large (Lean, [`small_budget_starts`](../lean/PseudoRegular/StageG.lean)). With many, where $|f'|^{2/3}f^{-1/6}$ is large, if $I_5<\infty$ (last part of `stageH_large_budget`).
These are the integrands of $J_1$ and $I_5$.

**The places must be free.** Suppose $[0,1]$ is first cut into about $\nu n^{1/3}$ equal regions, and each region then gets equal bins, any number of them, chosen after the data. The limiting loss is at least $\nu$, however good the choice (Lean, [`equal_region_limit`](../lean/PseudoRegular/FixedRegions.lean)).
So more regions make it worse in the end, while more runs with free places never do. The reason is that every region holds at least one bin, and $k$ equal bins have noise of about $k/n$ whether they help or not.

## One exchange rate

Compare Theorems 2 and 6. Take $\nu n^{1/3}$ runs, or spend $\nu'n^{1/3}$ nats instead, with
$$\nu'=\tfrac34\,\nu\log\tfrac1\nu\ \text{ when }\nu\text{ is small},\qquad \nu'=\nu\log\nu\ \text{ when }\nu\text{ is large}.$$

**Corollary 7** (of Theorems 2 and 6; Lean, [`exchange_small`](../lean/PseudoRegular/Exchange.lean) and [`exchange_large`](../lean/PseudoRegular/Exchange.lean)). *For $f$ not uniform, the gains over $C_{\rm fix}J$ from these runs and from these nats have ratio tending to one as $\nu\downarrow0$. If $I_5<\infty$, the excesses over $CJ$ are of the same order as $\nu\to\infty$.* Both parts hold for descriptions and for menus. In the second part the constants do not depend on $f$, but how large $\nu$ must be does.

*Proof.* $\frac89C_{\rm fix}=\frac43\,6^{-1/3}$, so $\frac89C_{\rm fix}J_1\cdot\frac34\nu\log\frac1\nu=6^{-1/3}J_1\nu\log\frac1\nu$. For large $\nu$, $\log\nu'\sim\log\nu$ and $\log\nu'/\nu'\sim1/\nu$. $\square$

So one run is worth a logarithm of nats. This is what one expects. To say where a run starts, and which width it has, to the precision that matters, takes about a logarithm of nats. The proof of the upper bound in `high_information` does this with bins: $\nu n^{1/3}$ bins on a fine grid can be described by a multiple of $\nu\log\nu\,n^{1/3}$ nats.

**Trees fit the same picture, but limit another thing.** A tree with $q$ allowed fractions has at most $(4q)^N$ shapes with $N$ cuts (Lean, [`shape_count`](../lean/CountGap/Split.lean)). So it may spend about $\log(4q)$ nats *per bin*, and any number of bins. This is a limit on the price of an edge and not on the budget. It explains why such an oracle misses $C$
for ever, however large $n$ is. In terms of the nats per cut, $s=\log(4q)$, the miss in Theorem 9 is at least of order $e^{-2s}$.

## 3. Cuts at a few fractions

Start with $[0,1]$. Each interval is left as a bin or cut at one of $q$ fixed fractions, and so on. A histogram with such a partition is a **tree histogram**. The oracle picks the best one for the sample. For halving only, $q=1$ and the fraction is 50 percent.

**Theorem 8 (one constant)** (Lean, [`pattern_limit`](../lean/Patterns/Empirical.lean)). *For every finite nonempty set $S$ of allowed cuts there is one constant $C_S>C$ such that $n^{2/3}\,\mathbb E L\to C_SJ$ for every $f\in H^1[0,1]$, unless all pieces are powers of one number.
A cut may have two or more pieces, with fixed proportions.*

If all pieces are powers of one number, as for halving, the loss follows a continuous function that repeats itself in $\log n$ (Lean, [`pattern_profile`](../lean/Patterns/Empirical.lean)). It need not settle. For halving and $f=\alpha+cx$, $c\ne0$, it has no limit (Lean, [`linear_no_limit`](../lean/Halving/Linear.lean)).
The same holds for cuts into $k$ equal pieces, $k\ge2$ (Lean, [`linear_no_limit`](../lean/Patterns/EqualLinear.lean)). For halving the size of the swing is tiny, $\pm0.19$ percent for $\frac12+x$ (Simulation, [note](../notes/split-constants.md)).

| Allowed cuts, percent | $q$ | $C_S$ | Status |
|:--|--:|--:|:--|
| 50 | 1 | $0.722$ on average | Simulation (by convolution, without random numbers) |
| 40 | 1 | $0.736$ | Simulation (by convolution, without random numbers) |
| 40, 60 | 2 | $0.440$ | Simulation |
| 30, 50, 70 | 3 | $0.365$ | Simulation |
| 5 equally spaced | 5 | $0.315$ | Simulation |
| 9 equally spaced | 9 | $0.275$ | Simulation |
| 31 equally spaced | 31 | $0.239$ | Simulation |
| free | | $0.220$ | Simulation |

These are from [split-constants](../notes/split-constants.md), with error bars. In that range the excess is about $0.5/q$.

**Theorem 9 (the price of $q$ fractions)** (Lean, [`fraction_liminf`](../lean/CountGap/Final.lean) and [`equal_price`](../lean/CountGap/Upper.lean)). *There are universal constants $a,a'>0$ such that the following holds for every $f\in H^1[0,1]$.*

* *For any $q\ge1$ fractions, $\;\liminf n^{2/3}\,\mathbb E L\ge(C+aq^{-2})J$.*
* *For the $q\ge3$ equally spaced fractions $\frac j{q+1}$, $\;C_S\le C+a'(\log q)^5q^{-1/2}$.*

The lower bound only uses that there are few trees. In the Brownian model on a long interval, take any family of partitions fixed in advance, with at most $A^N$ members with $N$ cuts, where $A\ge1$. It misses $C$ by at least $aA^{-2}$ per unit of length, up to a bounded total (Lean, [`counting_bound`](../lean/CountGap/Final.lean)).

**Which fractions.** For $f$ not uniform, each new fraction lowers the loss for all large $n$. The margin in $n^{2/3}\,\mathbb E L$ is $aJ$, where $a>0$ depends only on the old and the new fractions (Lean, [`strict_price`](../lean/MenuStrict/Strict.lean)). For cuts into several pieces this can fail, if the old cuts can already make the same partitions almost everywhere. Then nothing is gained to first order. There is no middle way: the gain is zero or has a fixed margin (Lean for the limiting profiles of finite sets of cuts, [`dichotomy`](../lean/Patterns/WindowStrict.lean). The exact condition is in the [note](../notes/split-patterns.md)).
If all fractions with denominators up to $d_n$ are allowed, the loss tends to $CJ$ if and only if $d_n\to\infty$, for $f$ not uniform (Lean, [`rational_sharp_iff`](../lean/HaarRisk/RationalRisk.lean)).

### Pruning is worth little

**Theorem 10 (the floor for pruning)** (Lean, [`prescribed`](../lean/HaarRisk/Kakutani.lean)). *Fix a rule that cuts every interval in two, each part having at least a fixed share $\eta\in(0,\frac12]$. Let a histogram use any pruning of the resulting infinite tree, finite and chosen with knowledge of the sample and of $f$, with integrable loss. Then*
$$\liminf_{n\to\infty}\,n^{2/3}\,\mathbb E L\ge C_{\rm prune}J,\qquad C_{\rm prune}=C_{\rm fix}\,\mathbb E|Z|^{4/3}=0.6858\ldots,\quad Z\sim N(0,1).$$

Halving is a case, and so is Kakutani's scheme, which always cuts the longest interval at the same fraction (Lean, [`kakutani`](../lean/HaarRisk/Kakutani.lean)). So the cut order does not matter, only which intervals exist.

**The tree itself may cost nats.** The floor stays if the tree is chosen after the data, as long as the choice uses $o(n^{1/3})$ nats and pruning is free (Lean, [`geometry`](../lean/HaarRisk.lean)). So no balanced tree with cheap choices helps:

* a list of trees whose length has logarithm $o(n^{1/3})$ (Lean, [`menu_floor`](../lean/HaarRisk/MenuFloor.lean)), and
* halving with the best common shift of the whole grid (Lean, [`translated_haar`](../lean/HaarRisk/TranslatedHaar.lean)).

Many small local choices do help. Fix short cells before the data, with a length suited to $f$. If each cell may stay whole, or be cut at 40 or at 60 percent, the loss falls below $C_{\rm prune}J$ (Lean, [`adaptive_separation`](../lean/HaarRisk/Aggregate.lean), for some finite rate of nats, $f$ not uniform).

**Pruning is easy to compute.** For any tree and sample a recursion from the leaves up finds the pruning with the least loss (Lean, [`best_pruning`](../lean/Patterns/Pruning.lean)).

### Trees with few nats

Now both limits at once: only cuts from a finite set $S$ of fractions, *and* at most $\nu n^{1/3}$ nats, pruning included. How fast does the loss fall when $\nu$ is small? For partitions of any kind the gain is $\sqrt{\frac89C_{\rm fix}J_1\nu}$, by Theorem 2. For trees it depends on how many good trees there are to choose from.

| Allowed cuts, percent | Gain at a small budget $\nu$ | Status |
|:--|:--|:--|
| one fraction, dense | $3\bigl(\frac{J_2}{72\,\mu\,t_*}\bigr)^{1/3}\nu^{2/3}$ | Lean, [`risk_rate`](../lean/OneCut/Samples.lean) |
| 50 | $\nu^{2/3}$ for typical $f$, other powers from $\nu^{1/2}$ to $\nu$ for special $f$ | Paper, [AI-refereed](../notes/halving-rate.md) |
| 40, 60 | $2\sqrt{\sigma_SJ_1\nu}$ with $\sigma_S\approx0.212$ | Paper, [AI-refereed](../notes/menu-rate.md), repairs not refereed |
| 50, and 25, 75 | $\sqrt{\frac89C_{\rm fix}J_1\nu}$, as for all partitions | Paper, [AI-refereed](../notes/menu-arithmetic.md), repairs not refereed |
| 50, and 40, 60 | between $\nu$ and $\nu$ times a power of $\log\frac1\nu$, up to constants | Paper, [AI-refereed](../notes/menu-arithmetic.md), repairs not refereed |

In the first row $J_2=\int f^{8/3}|f'|^{2/3}$, and $\mu$ and $t_*$ depend on the fraction ([Theorem 2 there](../notes/menu-rate.md)). *Dense* means that the two pieces are not powers of one number. The last two rows show that no simple rule holds for all sets of fractions: adding 50 to 40 and 60 lowers the value at $\nu=0$ from about $0.87\,J$ to $C_{\rm fix}J$, and slows the first gain.

## The sample is enough

The oracles for lists of partitions, runs and trees know $f$. Rules that see only the sample do as well to first order.

* **Any class.** Pick from the class the partition whose histogram is closest to a certain cross-validated spline from the same sample. It has the loss of the oracle of that class to first order, for $f$ not uniform. The class may be any countable set of partitions fixed before the data, and may change with $n$ (Lean, [`class_data_driven`](../lean/ClassRule/Trees.lean)).
* **Tree histograms** from a finite set of cuts are a case (Lean, [`tree_rule`](../lean/ClassRule/Trees.lean)), and so are lists of partitions.
* **Runs.** One rule, fitted to such a spline, has the limit $B_{\rm run}(\nu)$ of the oracle whenever $k_n/n^{1/3}\to\nu\in(0,\infty)$. It is the same rule for every $\nu$ and every $f$ (Lean, [`attain_curve`](../lean/PseudoRegular/StageE.lean)).

[Matching the oracle from the sample](attainment.md) explains why. For small samples it is not free: at $n=2000$ the rule has $1.14$ times the loss of its oracle for halving, and $1.37$ times for 30, 50, 70 (Simulation, [table](attainment.md#2-one-pilot-for-many-partition-classes)).
These rules know which partitions are allowed. Growing a tree from the data by CART is another matter. See [trees grown from the data](fitted-trees.md).

## Why

**A few nats buy only a few lucky numbers.** For one partition the loss is a sum over many bins, and its noise is concentrated. If each of $M$ partitions has noise of standard deviation $\sigma$, the best of them gains at most about $\sigma\sqrt{2\log M}$. The same bound holds with $I(X;Y)$ for $\log M$. A stretch of $T$ natural lengths has noise with variance of order $T$.
With $b$ nats in all, spread over $n^{1/3}$ natural lengths, the gain per natural length is of order $\sqrt{b/n^{1/3}}$. That gives the threshold and the square root in Theorem 2.

**Where the gain comes from at small rates.** Take the best bins fixed before the data and shift a stretch of them sideways. The bias does not change, to first order, but the noise does. So shifts are free alternatives. The variance of the noise under such shifts gives the constant $\frac89C_{\rm fix}$. The matching lower bound compares the loss with its own average over all shifts, which no partition can influence.

**Many nats, many runs.** To gain the last bit, the oracle must place very short and very precise bins at rare lucky places. A limit on their number has a price $t$ per bin. The value of the best partition with price $t$ differs from $C$ by a multiple of $t^{5/6}$, and this turns into a miss of order $\nu^{-5}$ for a budget $\nu$.

**One constant for a set of cuts.** Near a point the problem looks the same at each scale, apart from the length of the interval. Cutting multiplies this length by the pieces. If the logarithms of the pieces are not all multiples of one number, a long tree visits all lengths evenly, and the length of the first interval is forgotten. If they are, it is remembered for ever, and $n$ plays the role of that length.

**The floor for pruning.** In a fixed tree every interval has a definite length and a definite noise. Pruning can only weigh, at each cut, the bias it removes against one squared normal variable. A bound for each cut, with a potential that sums along the tree, gives $C_{\rm fix}\,\mathbb E|Z|^{4/3}$. Trees that cost few nats cannot change the law of these variables by much.

### Where the steps are

| Step | Lean | Text |
|:--|:--|:--|
| Nats: threshold and curve | [Information](../lean/Information/Main.lean) | [threshold](../notes/information-theorem.md), [conventions in Lean](../notes/information-lean.md) |
| Nats: few | [SharpRate](../lean/Information/SharpRate.lean) | [small rates](../notes/small-rate.md) |
| Nats: many | [HighInformation](../lean/HaarRisk/HighInformation.lean) | [finite rates](../notes/finite-rate-gap.md), [high rates](../notes/high-information.md) |
| Runs | [plan and index](../lean/PseudoRegular/Plan.md) | [paper](../note/pseudo-regular.pdf), [notes](../notes/pseudo-regular.md) |
| Trees: one constant | [Patterns](../lean/Patterns/Empirical.lean) | [split patterns](../notes/split-patterns.md), [the phase](../notes/recursive-phase.md) |
| Trees: price of $q$ fractions | [CountGap](../lean/CountGap/Final.lean) | [rate](../notes/split-rate.md), [equal spacing](../notes/equal-spacing.md) |
| Trees: more fractions | [MenuStrict](../lean/MenuStrict/Strict.lean) | [strict gain](../notes/split-strict.md) |
| Trees: growing sets of fractions | [RationalRisk](../lean/HaarRisk/RationalRisk.lean) | [dictionary gap](../notes/dictionary-gap.md) |
| Pruning | [Kakutani](../lean/HaarRisk/Kakutani.lean) | [scope of the Lean results](../notes/haar-risk-lean.md), [geometry](../notes/geometry-information.md), [shifts](../notes/translated-haar.md) |

## Open

* Is $D=D_{\rm list}$ at every rate? The two agree at both ends, to first order for few nats and in order for many.
* How fast does the cost of $q$ fractions fall, between $q^{-2}$ and $q^{-1/2}$? The simulations suggest $q^{-1}$. Which $q$ fractions are best?
* Does any balanced fixed tree reach $0.686$? That 50 percent is the best single fraction is also only read off the numbers.
* Is the best shifted halving grid better than a fixed one in the limit?
* The gain of trees with few nats, for a general set of fractions.

## Earlier work

The [literature check](../../literature/trees-and-hindsight.md#freedom-nats-runs-and-fixed-fractions) has page numbers and what could not be read. It did not find the thresholds, the curves or the constants $C$, $C_S$ and $C_{\rm prune}$.

* **Fixed bins.** The value $C_{\rm fix}$, with the integral $J$, is due to Kogure (1987, 1989), for smoother densities. Some papers call this partition the oracle, for example Li, Guo and Munk ([2017](https://arxiv.org/abs/1708.03942)). It does not see the sample.
* **Nats.** That selection with little information gains at most $\sigma\sqrt{2I}$ is Lemma 1 of Xu and Raginsky ([2017](https://arxiv.org/abs/1705.07809)), after Russo and Zou ([2020](https://arxiv.org/abs/1511.05219)). Zhu and Lafferty ([2018](https://arxiv.org/abs/1503.07368)) study estimators stored in a limited number of bits. There the whole estimator is charged, here only the partition.
  That a list can do as well as a description with the same number of nats is the content of Shannon's source coding theorem, for independent blocks. It is the natural tool for the first open question.
* **Dyadic partitions.** Cohen and Mirebeau ([2009](https://arxiv.org/abs/1101.1587)) note that one with $N$ cells takes $2N$ bits. Without noise it has the same order of error as free cuts, if $f'$ is slightly better than integrable. They have no sharp constant for it.
* **Powers of one number.** The same condition decides whether the number of cells of a splitting scheme has a limit (Drmota and Infusino 2012, Janson and Neininger [2008](https://arxiv.org/abs/math/0609350)).
  It also does so for adaptive partitions without noise, where the cells are split until a local error is small (Keßeböhmer and Niemann [2026](https://arxiv.org/abs/2612.20693)). They also give a smooth density for which halving does not oscillate, for their criterion. For wavelet methods a factor that is periodic in $\log n$ is known from Donoho and Johnstone (1998).
* **Upper bounds for trees.** Kolaczyk and Nowak ([2004](https://arxiv.org/abs/math/0406424)) have rates, with a logarithm more for midpoint trees than for free cuts.

More on [trees](../notes/split-literature-trees.md) and on [splitting schemes](../notes/split-literature-kakutani.md).
