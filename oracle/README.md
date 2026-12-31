# Histogram oracles before and after sampling

How much does seeing the data change the best partition? The project studies
both the loss attained by the histogram and the number of bins it uses.

## Entries

Each entry covers one topic and can be read alone. More are planned in
[CONSOLIDATION.md](../CONSOLIDATION.md).

- [The best partition for the sample](entries/oracle-loss.md): what hindsight gains, and how many bins or allowed edges it takes
- [What the best partition looks like](entries/best-partition.md): the number of its bins, what is in them, how random this is, and what a grid changes
- [Least width and price per bin](entries/width-and-price.md): what it costs to choose the bins by their fit to the data
- [Choosing the number of fitted bins with a corrected AIC](entries/bin-number.md): how much a fit flatters itself, and when a correction does as well as hindsight
- [Greedy splitting when the density is known](entries/greedy.md): what is lost by never taking back a cut
- [Histogram trees grown from the data](entries/fitted-trees.md): when CART has the rate $n^{-2/3}$, and why pruning cannot repair its cuts
- [The taut string histogram](entries/taut-string.md): a rule without tuning, with a proved risk constant that beats every partition fixed before the data
- [Matching the oracle from the sample](entries/attainment.md): when a pilot recovers the oracle risk, and why the number of bins can still differ
- [How much freedom does hindsight need?](entries/freedom.md): limits on information, on changes of bin width and on the allowed cuts, in one table
- [Equal bins, chosen after seeing the sample](entries/regular.md): the best width and origin, what hindsight gains, and a rule that finds it

For a fixed number of bins, see the [handoff on fitted splits and heights](note/fixed-bin/README.md)
for the cube-root limit, ties, sharp rates and multiscale examples.

### Symbols

The entries and the [survey](survey.md) use these letters with these meanings only. Other letters are local to a section.

| Symbol | Meaning |
|:--|:--|
| $\theta=(f'^2/f)^{1/3}$, $\Theta=\int\theta$ | Natural lengths per unit of $x$, and on the whole range, both in units of $n^{1/3}$. $\theta=0$ where $f'=0$ or $f=0$ |
| $\ell(x)=1/(\theta n^{1/3})$ | The [natural length](entries/oracle-loss.md#natural-lengths): how far the change in $f$ takes to stand out from the noise |
| $J=\int\theta f=\int(f\lvert f'\rvert)^{2/3}$ | How much structure $f$ has. Most limits are a constant times $J$ |
| $r$ | Bins, or allowed edges, per natural length |
| $\nu$ | Budget: at most $\nu n^{1/3}$ bins or allowed edges. With $r$ the same everywhere, $\nu=r\Theta$ |
| $L$ | Loss: $L(H)=\int(H-f)^2$, and $L_*$ for the best partition for the sample |
| $C\approx0.220$ | The constant of the best partition for the sample: $n^{2/3}L_*\to CJ$ |
| $C_{\rm fix}=\frac32\,6^{-1/3}\approx0.8255$ | The same for the best bins fixed before the data |
| $G\approx0.664$ | The same for the [taut string](entries/taut-string.md) |
| $w$ | Least allowed bin width. It may depend on $n$ |
| $\delta$ | Least allowed bin width in natural lengths |
| $\lambda$ | Price per bin in a penalized fit |
| $\Lambda=2\log(n^{-1/3}/w)$ | The [critical price](entries/width-and-price.md#2-the-jump-at-the-critical-price) |
| $\kappa\approx0.52$ | Constant in the number of bins of the best partition, $\kappa n^{2/3}\int(f\lvert f'\rvert)^{1/3}$ |
| $\tau$ | Tolerance: how far a choice may be from the least value |

*Oracle* means the best histogram over all partitions, chosen with $f$ and the sample known. *Hindsight* means the best one of a given list, chosen in the same way.
*Pilot* means an estimate of $f$ that is used to choose the bins.

The Lean files and the older notes still write $\lambda$ or $l$ for the budget, $L$ for the critical price, and $G$ for the number of cells of a grid.

Ways to say the same with fewer ideas are collected under [proposals for simplification](simplify/README.md).

## Manuscripts

- [Histogram bin selection before and after sampling](note/histograms.pdf) and [supplement](note/supplement.pdf)
- [Choosing the width and origin after seeing the sample](note/regular-grid.pdf)
- [Regular histogram results by selector](notes/regular-results.md) compares assumptions, exact recovery and expected gain, with links to Lean proofs and simulation checks.
- [Regular histograms at second order](notes/regular-second-order.md): the gain from hindsight, its smoothness threshold $3/2$, and a pilot rule that attains it (paper proof, checked by AI referees; the constant under (S) is [in Lean](notes/regular-second-order-lean.md)). [One formula](notes/regular-formula.md) gives the gain for every density in $H^1[0,1]$ (in Lean), and under a half-derivative condition on the slope a spline rule finds [exactly the hindsight choice](notes/regular-exact.md) with probability tending to $1$ (in Lean). Both on the line and half-line: [formula](notes/regular-formula-line.md), [exact choice](notes/regular-exact-line.md) (in Lean; for the exact choice over all grids, not only integer $1/h$, there is a paper proof). [The line and half-line](notes/regular-second-order-line.md) have the same constant if $\mathbb E(\log^+|X|)^{1/4}<\infty$, which is sharp in $H^1$ (in $H^\sigma$ the order is [$\frac1{4\sigma}$](notes/regular-second-order-tails.md)), and the pilot rule needs no tail condition (paper proof, checked by AI referees; [Lean](notes/regular-second-order-lean.md) verifies the orders $\frac14$ and, in $H^{3/2}$, $\frac16$). Rules [without a pilot](notes/regular-without-pilot.md) come close or tie: a [theorem](notes/regular-ranking.md) ranks them, and biased cross-validation gets $3/\sqrt{10}$ of the gain (paper proof, checked by an AI referee; on $[0,1]$ the ranking of lag rules is [in Lean](notes/regular-second-order-lean.md))
- [How large can the oracle histogram be?](note/count-growth.pdf) and [proof audit](note/count-audit.pdf)
- [How many bins does the sample-dependent oracle use?](note/compact-count.pdf)

## Histogram selection from counts

See the [intrinsic estimator](notes/intrinsic-histogram.md), its
[Lean proof for compact densities under a bin cap](INTRINSIC-LEAN.md#pilot-free-budget-theorem) and the
[paired experiments](sim/jh/README.md). Its criterion uses the
density through its slope only, see [what the knot density is good for](notes/knot-density-slope.md).
A consistent slope is enough for the sharp constant, also on the [whole line](notes/knot-density-slope.md#2-a-consistent-slope-is-enough), for every density in $H^1(\mathbb R)$, with a Lean proof. The bound on the bins, the bandwidth and the scale can be computed from the sample, so one rule covers all of them.
A consistent slope also attains the [whole curve of bin budgets](notes/slope-budget.md), with a Lean proof. One such slope is that of [a cosine series with $x$ and $x^2$](notes/slope-series.md).
At real sample sizes most such slopes are not safe enough to replace a spline pilot, nor is the residual rule
([first](sim/budget/README.md) and [second](sim/budget2/README.md) benchmark with few bins). The series with $x$, $x^2$ and up to $4n^{1/3}$ cosines
[passed a frozen test](sim/budget3/README.md) on 16 new densities, with about the same loss as the spline.
[Implied pilots](notes/implied-pilots.md) (draft, parked) says when a pilot is good enough and what its errors cost. For the choice of pilot this changes nothing: pooled CV stays.
[The bin count of a pilot on every grid](notes/grid-pilots.md) (refereed, mostly in Lean) shows that on coarse grids, for densities without flat pieces, a pilot with a consistent slope finds the oracle's cuts, and on finer ones a bin count of the same order. For the reflected Gaussian pilot the [first row of the grid comparison](notes/ratio-one-general.md) gives a ratio tending to one on part of the finer range ([Lean](lean/GridCounts/RatioOne.lean)). Two AI-refereed paper proofs cover other cases. [Ratio one](notes/ratio-one.md): slightly finer grids where a precise pilot still finds the oracle's cuts, and why the general case is open. [The normal density](notes/normal-grid-count.md): the order $n^{7/20}$ on the grid of the paper also for the cross-validated pilot, and an upper bound beyond $n^{3/4}$ cells.
Related notes cover
[full-sample selection](notes/full-sample-counts.md) and
[sharp families of histograms](notes/two-theorems.md).

The [pilot-based budget theorem](INTRINSIC-LEAN.md#the-compact-pilot-based-budget-theorem)
uses a single cross-validated linear spline for all bin caps.

## A budget for changes of bin width

**[Pseudo-regular histograms](note/pseudo-regular.pdf)** · [LaTeX](note/pseudo-regular.tex) · [Technical notes](notes/pseudo-regular.md) · [Lean proofs](lean/PseudoRegular/Plan.md) · [Estimator](sim/pseudo_regular/practical/README.md)

The [entry](entries/freedom.md#2-runs) has the results. One run buys any number of consecutive equal-width bins. Seeing the
sample first changes the leading risk at the scale of $n^{1/3}$ runs.
The paper follows the budget from a single regular grid to the
unrestricted oracle, including where changes occur and why compulsory
boundaries cost risk.

The [Brownian calculation](notes/pseudo-ratio.md) suggests about 36%
less **excess** over the unrestricted oracle at equal large budgets.
The [paired experiments](sim/pseudo_regular/practical/RESULTS.md)
measure **total** integrated error on bounded data. In the
[Legendre follow-up](sim/pseudo_regular/practical/FOLLOWUP.md) at
$n=500$, about 17 runs gave 38 empirical bins and saved about 10%
against individual bins at the same realized budget.

## Information and adaptive partitions

The [entry](entries/freedom.md) has the results. These are its sources. [The information threshold](notes/information-theorem.md) compares what the final
partition learns with what a tree learns when pruning is free. It links the Haar,
Kakutani and translated-tree proofs, the local 40–60 construction and
[issue 8](https://github.com/JonasMoss/phorogram/issues/8). [Lean verifies the main information theorem](notes/information-lean.md).
[The first bits are worth the most](notes/small-rate.md): at a small rate $r$ the gain is of order $\sqrt r$, with an explicit constant, the same for menus and for arbitrary descriptions. [Verified in Lean](lean/Information/SharpRate.lean).
[A fixed tree gains more slowly](notes/halving-rate.md): for pruned halving the typical order is $r^{2/3}$ (paper proof, checked numerically). [Menus of cuts](notes/menu-rate.md): one formula for the whole curve of risk against information, for every finite menu. One fixed fraction gains $r^{2/3}$, and 40–60 gains $\sqrt r$, because a mirror image is free on average (paper proof, checked by AI referees; for one fraction the rate and its constant, for samples and over all rules for pruning, are in [Lean](lean/OneCut.lean)). [Arithmetic of the cuts](notes/menu-arithmetic.md): halving with 25–75 gains exactly as much as all partitions, but halving with 40–60 gains only $r$ times a power of $\log\frac1r$ (paper proof, checked by an AI referee).
The [recursive split dictionary results](notes/recursive-phase.md) include the Gaussian risk formula and, with no hypothesis left, the empirical mean formula. The [KMT coupling](../vendor/kmt/README.md) is vendored. [Numerical constants](notes/split-constants.md): halving only costs 3.3 times the free optimum, and for every linear density that is not uniform its scaled risk oscillates in $\log n$ without a limit ([in Lean](lean/Halving.lean)). 40–60 costs 2.0 times and five equally spaced fractions 1.43 times. [Cuts into several pieces](notes/split-patterns.md): the same limit theorem for the mean risk, for every finite menu ([in Lean](lean/Patterns.lean)). On paper it holds almost surely too, and for every menu whose pieces have lengths bounded below. The constant is one number unless all pieces are powers of one ratio. With thirds the risk swings by about 3 percent, with ten equal pieces by a factor of two. [Rate in the number of fractions](notes/split-rate.md): $q$ fractions cost at least $\kappa/q^2$ more than free knots, by a bound for any family with at most $A^N$ partitions with $N$ knots. For $q$ equally spaced fractions the price is at most of order $(\log q)^5/\sqrt q$. All of this is in Lean ([CountGap](lean/CountGap.lean)). [Each further fraction](notes/split-strict.md) lowers the risk strictly, for every non-uniform density in $H^1[0,1]$, also in Lean ([MenuStrict](lean/MenuStrict.lean)). [A rule computed from the sample](notes/class-rule.md) has the risk of the tree oracle to first order, and the same estimate serves every other class of partitions ([in Lean](lean/ClassRule.lean)). The main points are in the [entry](entries/freedom.md#3-cuts-at-a-few-fractions).

### Tree growth, pruning and minimum widths

[Current CART and Kakutani status](notes/cart-status.md) summarizes the Lean
comparison with equal bins, the two-generation bound and the open question
for growth from one long interval.

The [entry on fitted trees](entries/fitted-trees.md) has the results. These are its sources, written
proofs refereed by AI agents, with separate numerical checks.

* [Allowed bins](notes/allowed-bins.md) treats neighbouring widths and constant
  penalties. [Pruning a prescribed hierarchy](note/priced-trees.pdf) studies a
  fixed split fraction, including sparse widths and no floor
  ([code](sim/priced_fraction/README.md)).
* [Global fitting and CART](note/adaptive-trees.pdf) compares optimizing the whole
  tree with choosing cuts before pruning ([paired samples](sim/adaptive_price/README.md)).
* [Minimum child width or count](note/cart-width.pdf) treats midpoint CART.
  [Mirror and continuous cuts](note/cart-limits.pdf) studies two further cut
  rules. See the [literature comparison](notes/cart-width-literature.md) and
  [checks](sim/cart_limits/README.md).

## Research and replication

[Computing the ramp oracle](notes/ramp-computation.md) covers the finite table theorem, an exact tie and the open complexity question. See the [conic count tests](notes/ramp-cones.md) for the Lean results and remaining assumptions.

The [main theorems](notes/main-theorems.md) are on one page (draft), with the tame, free cut and tree results. The [handoff](notes/handoff.md) has the state of the project and what is open.

Start with the [theorem overview](notes/theorems.md), [count law](notes/count-law.md)
and [risk calculation](notes/sharp-honest-oracle.md). The [reviews](reviews/)
record checks on individual arguments. See [Lean verification](COUNT-LEAN.md)
for formal statements and build instructions.

Run simulation commands from this directory. See the [whole-line study](sim/whole/README.md),
[Berlinet–Devroye comparison](sim/bd/README.md) and [local model](notes/local-model.md). Greedy splitting has its own [notes](notes/greedy-bins.md) and [simulations](sim/greedy/README.md). An [overview](notes/adaptive-splitting.md) collects what is known about adaptive splitting, with known density and from the data alone. A [note on CART](notes/cart.md) explains why trees that choose their cuts from the data fail, whatever the pruning, and why greedy splitting with known density works (proofs on paper, checked by AI referees, and simulations). [Without it](notes/raw-trees.md) the [taut string](entries/taut-string.md) is a greedy tree without a threshold, and trees that test each cut do much worse in the local model. With [a few random candidate cuts](notes/random-candidates.md) at each node, greedy splitting and the best tree each have a single limiting constant (paper proof, Brownian model, checked by AI referees). [For samples](notes/random-candidates-samples.md) this holds for the best tree and every density in $H^1[0,1]$, and for greedy splitting from many equal bins, but not always from one bin (paper proof, checked by an AI referee). From one bin it does hold for [monotone densities](notes/random-candidates-monotone.md) with slope bounded away from zero, and for [typical smooth densities with finitely many bumps](notes/random-candidates-bumps.md) if and only if there are at least two candidates per bin (paper proofs, checked by AI referees). For linear densities greedy splitting from several starts, recombined, has the oracle's constant if and only if the number of different odd parts among the starts tends to infinity ([Theorem 4](entries/greedy.md), verified in Lean). The [taut string](entries/taut-string.md), a histogram without a pilot, has about three times the oracle's loss (the limit and a factor above 2.04 are verified in Lean). A histogram with a penalty on its [high frequencies](notes/penalized-sharp.md) has the oracle's constant for every density in $H^1[0,1]$ (verified in Lean).
The comparison scripts use the estimators in the adjacent [spline project](../splines/sim/README.md).
