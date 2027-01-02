# How much freedom does hindsight need?

*Written by an AI agent. No human has read this. A [literature check](../../literature/trees-and-hindsight.md#freedom-nats-runs-and-fixed-fractions) of 31 December 2026 covers nats, runs, fixed fractions and pruning. Some close papers could not be opened, so nothing here is claimed to be new.*

## The answer

A partition chosen after seeing the sample beats every partition fixed before it, by [a constant factor](oracle-loss.md). That holds for a choice without limits. Here the choice is limited. How much of the gain is left?

**The picture is the same each time: one curve for each resource, and the density only sets the units.** Measure along the axis in [natural lengths](oracle-loss.md#natural-lengths), the distance over which the change in the density stands out from the noise. There are $\Theta n^{1/3}$ of them, where $\Theta$ depends on the density $f$. Per natural length the least loss is

* $C_{\rm fix}\approx0.825$ with no freedom, for the best bins fixed before the data,
* $C\approx0.220$ with full freedom.

A limit on the freedom gives a loss that falls from one end to the other. What counts is the freedom $r$ per natural length.

| What is limited, $r$ per natural length | With little freedom | With much freedom |
|:--|:--|:--|
| [**Nats**](#1-nats) of information about the sample | starts at $C_{\rm fix}$, gains order $r^{1/2}$ | misses $C$ by order $(\log r/r)^5$ |
| [**Runs**](#2-runs) of equal bins | starts at $C_{\rm fix}$, gains order $(r\log\frac1r)^{1/2}$ | misses $C$ by order $r^{-5}$ |
| [Bins](oracle-loss.md#2-how-many-bins-are-needed) | the loss grows like $\frac1{12r^2}$ | misses $C$ by order $r^{-5}$ |
| [Allowed edges](oracle-loss.md#3-allowed-edges-fixed-before-the-data), fixed before the data | the loss grows like $\frac1{12r^2}$ | misses $C$ by order $r^{-1/2}$ |

Too few bins or edges do worse than $C_{\rm fix}$, since they cannot even make the best fixed bins.

* **A fixed amount per natural length is the threshold** (Lean). With $o(n^{1/3})$ nats or runs, hindsight gains nothing to first order. With any positive multiple of $n^{1/3}$ it gains a fixed share. It reaches $C$ only if the multiple tends to infinity.
* **The first nats and runs are worth the most.** Their curves start with infinite slope.
* **Nats are the common currency.** A run costs about a logarithm of nats, the price of saying where it starts and how wide its bins are. With this [exchange rate](#one-exchange-rate) the first two rows agree at both ends.

**Another kind of limit** is a tree whose [cuts are at $q$ fixed fractions](#3-cuts-at-a-few-fractions). It limits the choice of each edge, not the total. So it misses $C$ for ever: by about $0.5/q$ in the simulated range. If each interval can be cut in one way only, never too close to an end, and the oracle just decides where to stop, the limit is at least $0.685$ (Lean). So the gain comes from moving the edges.

## Setting

$X_1,\dots,X_n$ are independent with density $f\in H^1[0,1]$: $f$ is absolutely continuous with $\int f'^2<\infty$. A histogram has a finite partition into intervals and the usual heights, computed from the counts. Its loss is $L=\int_0^1(\hat f-f)^2$. The oracle knows $f$ and the sample. Put $\theta=(f'^2/f)^{1/3}$, with $\theta=0$ where $f'=0$ or $f=0$, and
$$J=\int_0^1\theta f=\int_0^1(f|f'|)^{2/3},\qquad\Theta=\int_0^1\theta,\qquad C_{\rm fix}=\frac3{2\sqrt[3]6}=0.8255\ldots$$
There are $\theta n^{1/3}$ natural lengths per unit of $x$.

* In every theorem $f$ is fixed and $n\to\infty$. "The loss is $c$ per natural length" means $n^{2/3}\,\mathbb EL\to cJ$. Without limits it is [$C$](oracle-loss.md#1-the-least-loss). The best partition fixed before the data has $C_{\rm fix}$, and none has less in the limit (Lean, [`classical_floor`](../lean/Information/Floor.lean)).
* $\nu$ is a **budget**: at most $\nu n^{1/3}$ nats, or runs. That is $r=\nu/\Theta$ per natural length on average.
* *Not uniform* means that $f$ is not constant on $[0,1]$. All theorems apply to $f(x)=\frac12+x$, unless they say otherwise ([Lean names](oracle-loss.md#setting)). The symbols are in the [common table](../README.md#symbols). Names after *short:* are readable restatements of the theorems in Lean, collected in [one folder](../lean/Survey/README.md).

Two more integrals say where freedom is best spent. $J_1$ rules when there is little, $I_5$ when there is much:
$$J_1=\int_0^1\theta f^2=\int_0^1f^{5/3}|f'|^{2/3},\qquad I_5=\int_0^1\theta f^{1/6}=\int_{f>0}|f'|^{2/3}f^{-1/6}.$$
$I_5$ is the integral that appears for [many bins](oracle-loss.md#where-the-edges-go). It is finite if $f$ is bounded below by a positive number.

## 1. Nats

Let a description $Y$ of the partition be any random variable, computed from the sample, from $f$ and from outside randomness. Its cost is the mutual information $I(X;Y)$ with the sample, in nats. A nat is $1.44$ bits. Only the partition is charged, not the heights. A **list of partitions** is finite and fixed before the data. To choose from it costs at most the logarithm of its length, so a list is a special case.

Let $D(\nu)$ be the least limiting value of $n^{2/3}\,\mathbb EL$ with at most $\nu n^{1/3}$ nats, and $D_{\rm list}(\nu)$ the same for lists of at most $e^{\nu n^{1/3}}$ partitions. Then $D\le D_{\rm list}$. (Precisely: the infimum of the numbers $y$ such that for each $\varepsilon>0$ and all large $n$, $(\nu+\varepsilon)n^{1/3}$ nats give $n^{2/3}\,\mathbb EL\le y+\varepsilon$.) In fact $D=D_{\rm list}$ at every $\nu\ge0$, for every density in $H^1[0,1]$ (**Paper**, [proof](../simplify/other-views.md#lists-do-as-well-as-descriptions), checked by a second AI agent).

**Theorem 1 (the threshold)** (Lean, [`budget_iff`](../lean/Information/Main.lean), [`sharp_budget_iff`](../lean/HaarRisk/FiniteRate.lean); short: [`list_length`](../lean/Survey/Lists.lean), [proof](../notes/information-theorem.md)). *Let $f$ not be uniform and let $b_n$ be any budgets in nats.*

* *The oracle beats $C_{\rm fix}J$ by a fixed margin for all large $n$ if and only if $b_n\ge c\,n^{1/3}$ for some $c>0$ and all large $n$.*
* *It reaches $CJ$ if and only if $b_n/n^{1/3}\to\infty$.*

*Both hold for descriptions and for lists of partitions.*

With $o(n^{1/3})$ nats the chance that $n^{2/3}L<C_{\rm fix}J-\varepsilon$ also tends to zero, for each $\varepsilon>0$ (Lean, [`probability_converse`](../lean/Information.lean), [conventions](../notes/information-lean.md)).

*Idea.* For one partition the loss is a sum over many bins, and its noise is concentrated. If each of $M$ partitions has noise of standard deviation $\sigma$, the best of them gains at most about $\sigma\sqrt{2\log M}$. The same bound holds with $I(X;Y)$ for $\log M$. A stretch of $T$ natural lengths has noise with variance of order $T$. So $b$ nats, spread over $n^{1/3}$ natural lengths, gain order $\sqrt{b/n^{1/3}}$ per natural length.

**Theorem 2 (the curve)** (Lean, [`theorem_one`](../lean/Information/Main.lean), [`sharp_rate`](../lean/Information/SharpRate.lean), [`high_information`](../lean/HaarRisk/HighInformation.lean)).
*Let $f$ not be uniform. Both $D$ and $D_{\rm list}$ start at $C_{\rm fix}J$, do not increase, and tend to $CJ$.*

* *Few nats.* *As $\nu\downarrow0$, both curves equal*
$$C_{\rm fix}J-\sqrt{\tfrac89C_{\rm fix}J_1\,\nu}\,(1+o(1)).$$
* *Many nats.* *If $I_5<\infty$, then for all large $\nu$ both curves lie between $CJ+c\,I_5^6(\frac{\log\nu}\nu)^5$ and $CJ+c'I_5^6(\frac{\log\nu}\nu)^5$. The constants $c,c'>0$ do not depend on $f$, but how large $\nu$ must be does.*

If $I_5=\infty$, the excess over $CJ$ is of larger order than $(\log\nu/\nu)^5$ (Lean, [`high_information_slow`](../lean/HaarRisk/HighInformation.lean)). For every $f$ that is not uniform it is at least $c_f(1+\nu)^{-5}$ for all $\nu\ge0$ (Lean, [`finite_rate_gap`](../lean/HaarRisk/FiniteRate.lean), [proof](../notes/finite-rate-gap.md)).

*Idea for few nats* ([proof](../notes/small-rate.md)). Take the best bins fixed before the data and shift a stretch of them sideways. To first order the bias does not change, but the noise does. So shifts are free alternatives, and the variance of the noise under them gives the constant $\frac89C_{\rm fix}$. The matching lower bound compares the loss with its own average over all shifts, which no partition can influence.

*Idea for many nats* ([proof](../notes/high-information.md)). The last gains come from very short and precise bins at rare lucky places. With $\nu n^{1/3}$ bins the miss is of order $\nu^{-5}$. Bins on a fine grid can be described by a multiple of $\nu\log\nu\,n^{1/3}$ nats.

## 2. Runs

A **run** is a longest group of neighbouring bins of the same width. One run is an equal-width histogram. A run may have any number of bins, so a limit on runs is weaker than a limit on bins. Let $L^{(k)}$ be the least loss for the sample with at most $k$ runs.

**Theorem 3 (few runs, a known target)** (Lean, [`subcritical_oracle`](../lean/PseudoRegular/StageB.lean)). *Let $k_n\ge1$ and $k_n=o(n^{1/3})$. Then $n^{2/3}L^{(k_n)}-T_{k_n}\to0$ almost surely and in mean, where*
$$T_k=C_{\rm fix}\inf\sum_B\Bigl(\int_Bf'^2\Bigr)^{1/3}\Bigl(\int_Bf\Bigr)^{2/3},$$
*with the infimum over partitions of $[0,1]$ into at most $k$ intervals $B$.*

So $T_1=C_{\rm fix}(\int f'^2)^{1/3}$, the value for equal bins, and $T_k\downarrow C_{\rm fix}J$ as $k\to\infty$ (Lean, [`growing_cap_oracle`](../lean/PseudoRegular/StageB.lean) for $T_{k_n}\to C_{\rm fix}J$). Such an oracle does no better than one that fixes its runs before the data:

**Corollary 4 (the threshold)** (Lean, [`oracle_gap_iff`](../lean/PseudoRegular/Critical.lean)). *Let $f$ not be uniform and $k_n\ge1$. Seeing the sample lowers the expected loss of the best partition with at most $k_n$ runs by $o(n^{-2/3})$ if and only if $k_n=o(n^{1/3})$.* It follows from Theorems 3 and 5 (Paper, checked by a second AI agent, [proof](../simplify/few-theorems.md#threshold-in-runs)).

**From a price to a budget.** Give each run a price $t/n$. Near a point the problem is then the same everywhere, and its least cost per natural length is a curve $U(s)$ at the price $s$, with $U(0)=C$. [Theorem B on the oracle](oracle-loss.md#from-a-price-to-a-budget) turns the price into a limit on the number of runs:
$$B_{\rm run}(\nu)=\sup_{t\ge0}\Bigl(\int_0^1\theta f\,U(t/f)-\nu t\Bigr).\tag{1}$$

**Theorem 5 (the curve)** (Lean, [`critical_l1`](../lean/PseudoRegular/StageD.lean), [`run_budget`](../lean/OneFormula/Main.lean), [`supercritical_l1`](../lean/PseudoRegular/RunSuper.lean), [`capG_strictAnti`](../lean/PseudoRegular/RunFifth.lean), [`capG_tendsto_limitingC`](../lean/PseudoRegular/RunEndpoints.lean), [`capG_tendsto_atTop`](../lean/PseudoRegular/RunDual.lean)).
*Let $f$ not be uniform. If $k_n/n^{1/3}\to\nu>0$, then $n^{2/3}L^{(k_n)}\to B_{\rm run}(\nu)$ in mean. $B_{\rm run}$ is strictly decreasing, from $C_{\rm fix}J$ at $\nu\downarrow0$ to $CJ$ as $\nu\to\infty$. If $k_n/n^{1/3}\to\infty$ the limit is $CJ$.*

**Theorem 6 (the two ends)** (Lean, [`small_budget_saving`](../lean/PseudoRegular/StageG.lean), [`stageH_large_budget`](../lean/PseudoRegular/StageH.lean)). *Let $f$ not be uniform.*

* *Few runs.* *As $\nu\downarrow0$, $\;B_{\rm run}(\nu)=C_{\rm fix}J-\sqrt{6^{-1/3}\,J_1\,\nu\log\frac1\nu}\,(1+o(1))$.*
* *Many runs.* *If $I_5<\infty$, then as $\nu\to\infty$, $\;\nu^5(B_{\rm run}(\nu)-CJ)\to\frac{5^5}{6^6}(c_UI_5)^6$, with a constant $c_U>0$ that does not depend on $f$.*

*Many runs* are a row of [Theorem C on the oracle](oracle-loss.md#where-the-edges-go), next to many bins, which have another constant $c_P$ for $c_U$. So a run is worth more than a bin by a constant factor. Lean has $\frac12c_P<c_U<c_P$ ([`cU_strict`](../lean/PseudoRegular/StageH.lean)). The excess over $CJ$ is smaller by the factor $(c_U/c_P)^6$, about $0.64$ (Simulation, [note](../notes/pseudo-ratio.md)).

**Where the runs go.** With few of them, a near-optimal oracle changes the bin width most often where $f^{5/3}|f'|^{2/3}$ is large (Lean, [`small_budget_starts`](../lean/PseudoRegular/StageG.lean)). With many, where $|f'|^{2/3}f^{-1/6}$ is large, if $I_5<\infty$ (Lean, last part of `stageH_large_budget`). These are the integrands of $J_1$ and $I_5$.

**The places must be free.** Cut $[0,1]$ into about $\nu n^{1/3}$ equal regions, and give each region equal bins, any number of them, chosen after the data. If $n^{2/3}$ times the mean loss has a limit, it is at least $\nu$, however good the choice (Lean, [`equal_region_limit`](../lean/PseudoRegular/FixedRegions.lean)). So more regions make it worse in the end, while more runs with free places never do. Every region holds at least one bin, and $k$ equal bins have noise of about $k/n$ whether they help or not.

*Proofs:* [paper](../note/pseudo-regular.pdf), [notes](../notes/pseudo-regular.md), [index of the Lean files](../lean/PseudoRegular/Plan.md).

## One exchange rate

Compare Theorems 2 and 6. Take $\nu n^{1/3}$ runs, or spend $\nu'n^{1/3}$ nats instead, with
$$\nu'=\tfrac34\,\nu\log\tfrac1\nu\ \text{ when }\nu\text{ is small},\qquad \nu'=\nu\log\nu\ \text{ when }\nu\text{ is large}.$$

**Corollary 7** (of Theorems 2 and 6; Lean, [`exchange_small`](../lean/PseudoRegular/Exchange.lean), [`exchange_large`](../lean/PseudoRegular/Exchange.lean)). *For $f$ not uniform, the gains over $C_{\rm fix}J$ from these runs and from these nats have ratio tending to one as $\nu\downarrow0$. If $I_5<\infty$, the excesses over $CJ$ are of the same order as $\nu\to\infty$.* Both parts hold for descriptions and for lists. In the second part the constants do not depend on $f$, but how large $\nu$ must be does.

*Proof.* $\frac89C_{\rm fix}=\frac43\,6^{-1/3}$, so $\frac89C_{\rm fix}J_1\cdot\frac34\nu\log\frac1\nu=6^{-1/3}J_1\nu\log\frac1\nu$. For large $\nu$, $\log\nu'\sim\log\nu$ and $\log\nu'/\nu'\sim1/\nu$. $\square$

So one run is worth a logarithm of nats: that is what it takes to say where a run starts, and which width it has, to the precision that matters.

## 3. Cuts at a few fractions

Start with $[0,1]$. Each interval is left as a bin or cut at one of $q$ fixed fractions, and so on. A histogram with such a partition is a **tree histogram**. The oracle picks the best one for the sample. For halving only, $q=1$ and the fraction is 50 percent.

**Theorem 8 (one constant)** (Lean, [`pattern_limit`](../lean/Patterns/Empirical.lean), [proof](../notes/split-patterns.md)). *For every finite nonempty set $S$ of allowed cuts there is one constant $C_S>C$ such that $n^{2/3}\,\mathbb EL\to C_SJ$ for every $f\in H^1[0,1]$, unless all pieces are powers of one number. A cut may have two or more pieces, with fixed proportions.*

*Idea.* Near a point the problem looks the same at each scale, apart from the length of the interval. Cutting multiplies this length by the pieces. If the logarithms of the pieces are not all multiples of one number, a long tree visits all lengths evenly, and the length of the first interval is forgotten. If they are, it is remembered for ever, and $n$ plays the role of that length.

In that case, as for halving, the loss follows a continuous function that [repeats itself in $\log n$](../notes/recursive-phase.md) (Lean, [`pattern_profile`](../lean/Patterns/Empirical.lean)). For $f=\alpha+cx$ with $c\ne0$ it has no limit, for halving (Lean, [`linear_no_limit`](../lean/Halving/Linear.lean)) and for cuts into $k\ge2$ equal pieces (Lean, [`linear_no_limit`](../lean/Patterns/EqualLinear.lean)). For halving the swing is tiny, $\pm0.19$ percent for $\frac12+x$ (Simulation, [note](../notes/split-constants.md)).

| Allowed cuts, percent | 50 | 40 | 40, 60 | 30, 50, 70 | 5 equally spaced | 9 | 31 | free |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|
| $C_S$ | $0.722$ on average | $0.736$ | $0.440$ | $0.365$ | $0.315$ | $0.275$ | $0.239$ | $0.220$ |

*Simulation, [note](../notes/split-constants.md) with error bars. The first two by convolution, without random numbers.*

**Theorem 9 (the price of $q$ fractions)** (Lean, [`fraction_liminf`](../lean/CountGap/Final.lean), [`equal_price`](../lean/CountGap/Upper.lean); short: [`equal_cuts`](../lean/Survey/EqualFractions.lean); [lower bound](../notes/split-rate.md), [upper bound](../notes/equal-spacing.md)). *There are universal constants $a,a'>0$ such that the following holds for every $f\in H^1[0,1]$.*

* *For any $q\ge1$ fractions, $\;\liminf n^{2/3}\,\mathbb EL\ge(C+aq^{-2})J$.*
* *For the $q\ge3$ equally spaced fractions $\frac j{q+1}$, $\;C_S\le C+a'(\log q)^5q^{-1/2}$.*

*Idea for the lower bound: there are few trees.* With $N$ cuts there are at most $(4q)^N$ shapes (Lean, [`shape_count`](../lean/CountGap/Split.lean)). So a tree may spend about $s=\log(4q)$ nats *per bin*, on any number of bins. This limits the precision of each edge, and the miss is at least of order $e^{-2s}$. In the [local model](oracle-loss.md#why), a line plus Brownian noise, on a long interval, any family of partitions fixed in advance, with at most $A^N$ members with $N$ cuts and $A\ge1$, misses $C$ by at least $aA^{-2}$ per unit of length, up to a bounded total (Lean, [`counting_bound`](../lean/CountGap/Final.lean)).

**More fractions.**

* *Each new fraction helps* (Lean, [`strict_price`](../lean/MenuStrict/Strict.lean), [proof](../notes/split-strict.md)). For $f$ not uniform it lowers $n^{2/3}\,\mathbb EL$ by at least $aJ$ for all large $n$, where $a>0$ depends only on the old and the new fractions.
* *For cuts into several pieces the gain is zero or has a fixed margin* (Lean for the limiting profiles of finite sets of cuts, [`dichotomy`](../lean/Patterns/WindowStrict.lean)). It is zero if the old cuts can already make the same partitions almost everywhere. The exact condition is in the [note](../notes/split-patterns.md).
* *A growing set* (Lean, [`rational_sharp_iff`](../lean/HaarRisk/RationalRisk.lean), [proof](../notes/dictionary-gap.md)). If all fractions with denominators up to $d_n$ are allowed, and $f$ is not uniform, the loss tends to $CJ$ if and only if $d_n\to\infty$.

### Pruning is worth little

**Theorem 10 (the floor for pruning)** (Lean, [`prescribed`](../lean/HaarRisk/Kakutani.lean), [scope](../notes/haar-risk-lean.md)). *Fix a rule that cuts every interval in two, each part having at least a fixed share $\eta\in(0,\frac12]$. Let a histogram use any pruning of the resulting infinite tree, finite and chosen with knowledge of the sample and of $f$, with integrable loss. Then*
$$\liminf_{n\to\infty}\,n^{2/3}\,\mathbb EL\ge C_{\rm prune}J,\qquad C_{\rm prune}=C_{\rm fix}\,\mathbb E|Z|^{4/3}=0.6858\ldots,\quad Z\sim N(0,1).$$

*Idea.* In a fixed tree every interval has a definite length and a definite noise. Pruning can only weigh, at each cut, the bias it removes against one squared normal variable. A bound for each cut, with a potential that sums along the tree, gives the constant.

* *The order of the cuts does not matter*, only which intervals exist. Halving is a case, and so is Kakutani's scheme, which always cuts the longest interval at the same fraction (Lean, [`kakutani`](../lean/HaarRisk/Kakutani.lean)).
* *The tree itself may cost nats.* The floor stays if the tree is chosen after the data, as long as all its cuts keep the least share $\eta$, the choice uses $o(n^{1/3})$ nats and pruning is free (Lean, [`geometry`](../lean/HaarRisk.lean), [proof](../notes/geometry-information.md)). Cases are a list of trees whose length has logarithm $o(n^{1/3})$ (Lean, [`menu_floor`](../lean/HaarRisk/MenuFloor.lean)), and halving with the best common shift of the whole grid (Lean, [`translated_haar`](../lean/HaarRisk/TranslatedHaar.lean), [proof](../notes/translated-haar.md)).
* *Many small local choices do help.* Fix short cells before the data, with a length suited to $f$. If each cell may stay whole, or be cut at 40 or at 60 percent, the scaled risk tends to a limit below $C_{\rm prune}J$, if $f$ is not uniform (Lean, [`layout_separation`](../lean/HaarRisk/Aggregate.lean)). So lists of partitions get below it with $cn^{1/3}$ nats for some $c$ (Lean, [`adaptive_separation`](../lean/HaarRisk/Aggregate.lean)).
* *Pruning is easy to compute.* For any tree and sample a recursion from the leaves up finds the pruning with the least loss (Lean, [`best_pruning`](../lean/Patterns/Pruning.lean)).

### Trees with few nats

Now both limits at once: only cuts from a finite set $S$ of fractions, *and* at most $\nu n^{1/3}$ nats, pruning included. How fast does the loss fall when $\nu$ is small? For partitions of any kind the gain is $\sqrt{\frac89C_{\rm fix}J_1\nu}$, by Theorem 2. For trees it depends on how many good trees there are to choose from.

| Allowed cuts, percent | Gain at a small budget $\nu$ | Status |
|:--|:--|:--|
| one fraction, dense | $3\bigl(\frac{J_2}{72\,\mu\,t_*}\bigr)^{1/3}\nu^{2/3}$ | Lean, [`risk_rate`](../lean/OneCut/Samples.lean) |
| 50 | $\nu^{2/3}$ for typical $f$, other powers from $\nu^{1/2}$ to $\nu$ for special $f$ | Paper, [AI-refereed](../notes/halving-rate.md) |
| 40, 60 | $2\sqrt{\sigma_SJ_1\nu}$ with $\sigma_S\approx0.212$ | Paper, [AI-refereed](../notes/menu-rate.md), repairs not refereed |
| 50, and 25, 75 | $\sqrt{\frac89C_{\rm fix}J_1\nu}$, as for all partitions | Paper, [AI-refereed](../notes/menu-arithmetic.md), repairs not refereed |
| 50, and 40, 60 | between $\nu$ and $\nu$ times a power of $\log\frac1\nu$, up to constants | Paper, [AI-refereed](../notes/menu-arithmetic.md), repairs not refereed |

Here $J_2=\int f^{8/3}|f'|^{2/3}$, and $\mu$ and $t_*$ depend on the fraction ([Theorem 2 there](../notes/menu-rate.md)). *Dense* means that the two pieces are not powers of one number. The last two rows show that no simple rule holds for all sets of fractions: adding 50 to 40 and 60 lowers the value at $\nu=0$ from about $0.87\,J$ to $C_{\rm fix}J$, and slows the first gain.

## The sample is enough

The oracles for lists, runs and trees know $f$. Rules that see only the sample do as well to first order.

* **Any class.** From any countable set of partitions fixed before the data, which may change with $n$, pick the one whose histogram is [closest to a certain spline](attainment.md#2-one-pilot-for-many-partition-classes) from the same sample. For $f$ not uniform it has the loss of the oracle of that class to first order (Lean, [`class_data_driven`](../lean/ClassRule/Trees.lean)). Lists are a case, and so are tree histograms from a finite set of cuts (Lean, [`tree_rule`](../lean/ClassRule/Trees.lean)).
* **Runs.** One rule, fitted to such a spline, has the limit $B_{\rm run}(\nu)$ whenever $k_n/n^{1/3}\to\nu\in(0,\infty)$, the same rule for every $\nu$ and every $f$ (Lean, [`attain_curve`](../lean/PseudoRegular/StageE.lean)).

For small samples it is [not free](attainment.md#2-one-pilot-for-many-partition-classes): at $n=2000$ the rule has $1.14$ times the loss of its oracle for halving, and $1.37$ times for 30, 50, 70 (Simulation). These rules know which partitions are allowed. [Trees grown from the data](fitted-trees.md) by CART are another matter.

## Open

* How fast does the cost of $q$ fractions fall, between $q^{-2}$ and $q^{-1/2}$? On paper it is at least of order $q^{-5/3-s}$ for every $s>0$ (Paper, [Corollary 3](../explore/few-cuts.md#proved-statements), refereed by an AI agent). The simulations suggest $q^{-1}$. Which $q$ fractions are best?
* Does any balanced fixed tree reach the lower bound $0.68586$? That 50 percent is the best single fraction is also only read off the numbers.
* Is the best shifted halving grid better than a fixed one in the limit?
* The gain of trees with few nats, for a general set of fractions.

## Earlier work

The [literature check](../../literature/trees-and-hindsight.md#freedom-nats-runs-and-fixed-fractions) has page numbers and what could not be read. It did not find the thresholds, the curves or the constants $C$, $C_S$ and $C_{\rm prune}$.

* **Fixed bins.** The value $C_{\rm fix}$, with the integral $J$, is due to Kogure (1987, 1989), for smoother densities. Some papers call this partition the oracle, for example Li, Guo and Munk ([2019](https://arxiv.org/abs/1708.03942)). It does not see the sample.
* **Nats.** That selection with little information gains at most $\sigma\sqrt{2I}$ is Lemma 1 of Xu and Raginsky ([2017](https://arxiv.org/abs/1705.07809)), after Russo and Zou ([2020](https://arxiv.org/abs/1511.05219)). Zhu and Lafferty ([2015](https://arxiv.org/abs/1503.07368)) study estimators stored in a limited number of bits. There the whole estimator is charged, here only the partition. That a list can do as well as a description with the same number of nats is the content of Shannon's source coding theorem, for independent blocks. It is the natural tool for the first open question.
* **Dyadic partitions.** Cohen and Mirebeau ([2009](https://arxiv.org/abs/1101.1587)) note that one with $N$ cells takes $2N$ bits. Without noise it has the same order of error as free cuts, if $f'$ is slightly better than integrable. For $f'\in L^p$, $p>1$, that goes back to [Birman and Solomyak (1967)](https://doi.org/10.1070/sm1967v002n03abeh002343), Theorem 3.1. Neither has a sharp constant.
* **One best shift.** Coifman and Donoho ([1995](https://doi.org/10.1007/978-1-4612-2544-7_9), pp. 127 and 144–145) compute the best common shift from noisy data, and believe that one shift is usually not enough, since jumps compete for it. They have [no theorem on this](../../literature/trees-and-hindsight.md#coifman-and-donoho-one-best-shift).
* **Powers of one number.** The same condition decides whether the number of cells of a splitting scheme has a limit (Drmota and Infusino 2012, Janson and Neininger [2008](https://arxiv.org/abs/math/0609350)). It also does so for adaptive partitions without noise, where the cells are split until a local error is small (Keßeböhmer and Niemann [2026](https://arxiv.org/abs/2612.20693)). They also give a smooth density for which halving does not oscillate, for their criterion. For the minimax risk over Besov balls a factor that is periodic in $\log n$ is known from [Donoho and Johnstone (1998)](https://doi.org/10.1214/aos/1024691081), Theorem 1. For one fixed density we [found none](../notes/split-literature-trees.md#b-with-midpoint-cuts-the-risk-oscillates).
* **Upper bounds for trees.** Kolaczyk and Nowak ([2004](https://arxiv.org/abs/math/0406424)) have rates, with a logarithm more for midpoint trees than for free cuts.

More on [trees](../notes/split-literature-trees.md) and on [splitting schemes](../notes/split-literature-kakutani.md).
