# Histogram oracles before and after sampling

How much does seeing the data change the best partition? The project studies
both the loss attained by the histogram and the number of bins it uses.

## Manuscripts

- [Histogram bin selection before and after sampling](note/histograms.pdf) and [supplement](note/supplement.pdf)
- [Choosing the width and origin after seeing the sample](note/regular-grid.pdf)
- [Regular histograms at second order](notes/regular-second-order.md): the gain from hindsight, its smoothness threshold $3/2$, and a pilot rule that attains it (paper proof, checked by AI referees; the constant under (S) is [in Lean](notes/regular-second-order-lean.md)). [One formula](notes/regular-formula.md) gives the gain for every density in $H^1[0,1]$ (in Lean), and under a half-derivative condition on the slope a spline rule finds [exactly the hindsight choice](notes/regular-exact.md) with probability tending to $1$ (in Lean). Both on the line and half-line: [formula](notes/regular-formula-line.md), [exact choice](notes/regular-exact-line.md) (in Lean; for the exact choice over all grids, not only integer $1/h$, there is a paper proof). [The line and half-line](notes/regular-second-order-line.md) have the same constant if $\mathbb E(\log^+|X|)^{1/4}<\infty$, which is sharp in $H^1$ (in $H^\sigma$ the order is [$\frac1{4\sigma}$](notes/regular-second-order-tails.md)), and the pilot rule needs no tail condition (paper proof, checked by AI referees; [Lean](notes/regular-second-order-lean.md) verifies the orders $\frac14$ and, in $H^{3/2}$, $\frac16$). Rules [without a pilot](notes/regular-without-pilot.md) come close or tie: a [theorem](notes/regular-ranking.md) ranks them, and biased cross-validation gets $3/\sqrt{10}$ of the gain (paper proof, checked by an AI referee; on $[0,1]$ the ranking of lag rules is [in Lean](notes/regular-second-order-lean.md))
- [How large can the oracle histogram be?](note/count-growth.pdf) and [proof audit](note/count-audit.pdf)
- [How many bins does the sample-dependent oracle use?](note/compact-count.pdf)

## Histogram selection from counts

[The global statistical comparison](notes/global-risk.md) combines the focus experiment, seven additional meshes and the elementary exterior bounds.

[How much noise comes from moving the knots?](notes/knot-noise.md) compares fixed and selected counts, proves single-split bounds and tests the long-horizon gap near the low-penalty interior.
[A one-sided knot noise test](notes/knot-test.md) reports a 99% lower confidence bound at floor 1.58 and price 0.24 under the independent-bit model.

[Two parameter triangles](notes/knot-triangle.md) extend the statistical comparison to a full neighbourhood in minimum width and price.

[The 60-triangle risk test](notes/tessellation.md) addresses the entire low-penalty focus region in one statistical comparison.

[Fast-width selection and realised loss](PENALISED-SELECTION-LEAN.md) proves the sharp probability limit at the fitting power and the ordinary bin count for KL fitting.
[Cross-power transfer](PENALISED-FAST-TRANSFER-LEAN.md) gives the sharp realised loss at any fixed evaluation power and the ordinary bin count for every fitting power.
[Sharp expected squared error](PENALISED-EXPECTATION-LEAN.md) proves mean absolute convergence of the scaled loss for every fixed fitting power under measurable loss.
[Infinite expected forward KL](PENALISED-FAST-KL-LEAN.md) proves the obstruction for unsmoothed near fits at every fixed fitting power.
[Uniform smoothing](PENALISED-SMOOTH-KL-LEAN.md) gives finite expected forward KL with the sharp constant at every fixed fitting power.

[Sharp expected power risk](PENALISED-POWER-MEAN-LEAN.md) covers every fixed positive evaluation power on raw fast-width fits and every fixed nonnegative power after uniform smoothing with weight $1/n$.

[Uniform score expansion](PENALISED-EXPANSION-LEAN.md) proves equation (2) including the centred term and junction bins.
[Fitted-score comparison](PENALISED-SCORE-LEAN.md) bounds the Taylor and penalty errors and isolates the centred term.
[Matching partitions](PENALISED-MATCH-LEAN.md) attain the power bias and long-bin count targets uniformly on compact positive ranges of $c$.
[Uniform power bias](PENALISED-PROFILE-LEAN.md) proves the lower bound in (3) with an explicit error for every nonnegative power.
[Finite bias lower bound](PENALISED-BIAS-LEAN.md) gives the sharp local coefficient and explicit costs for short bins and cuts.
[Empirical power penalty](PENALISED-PENALTY-LEAN.md) proves the almost-sure weighted count approximation in Lean.

[Fast-width calibration](PENALISED-SCALE-LEAN.md) proves the uniform asymptotic noise rate in Lean.

[Uniform noise bound](PENALISED-GROUP-LEAN.md) combines all three estimates for weighted partitions in Lean.

[Long-bin noise](PENALISED-LONG-LEAN.md) gives a uniform weighted bound for disjoint long bins in Lean.

[Touching pairs](PENALISED-PAIR-LEAN.md) proves one joint threshold for adjacent short bins in Lean.

[Single-bin noise bounds](PENALISED-EXTREME-LEAN.md) proves the dyadic cover and weighted excess bound for arbitrary disjoint short bins in Lean.

[Fast-width penalty stability](PENALISED-FAST-LEAN.md) proves the conditional factor-three transition and finite-error bounds in Lean.

[Penalised least squares with a minimum width](PENALISED-LEAN.md) proves the expected risk rate in Lean for every H¹ density on [0,1], including densities with zeros.
[Brownian differentiation by common cuts](PENALISED-CUT-LEAN.md) proves the limiting local derivative and expected-loss convergence for every real slope and nonnegative price.
[Sharp global MISE](PENALISED-EDGE-LEAN.md) proves the limiting constant for the measurable least-squares estimator, including arbitrary zeros.
[Empirical transfer](PENALISED-TRANSFER-LEAN.md) gives the integrated derivative and an alternative route via tilted costs.
[Gluing and fixed-patch risk](PENALISED-GLUE-LEAN.md) gives sharp realised and expected loss for unrestricted fits on positive interior patches.
[Empirical block risk](PENALISED-ERROR-LEAN.md) gives the sharp realised loss limit on positive patches.
[Optimised Brownian block sums](PENALISED-SUM-LEAN.md) converge in mean square on H¹ densities, including zeros.
[Deterministic boundary insertion](PENALISED-BOUNDARY-LEAN.md) proves equation (13) for penalised least squares, including densities with zeros.
[Brownian clock freezing](PENALISED-CLOCK-LEAN.md) proves the weighted empirical path approximation on ordered blocks.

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
[The bin count of a pilot on every grid](notes/grid-pilots.md) (refereed, mostly in Lean) shows that on coarse grids, for densities without flat pieces, a pilot with a consistent slope finds the oracle's cuts, and on finer ones a bin count of the same order. Two notes on paper, both refereed by agents, go further. [Ratio one](notes/ratio-one.md): slightly finer grids where a precise pilot still finds the oracle's cuts, and why the general case is open. [The normal density](notes/normal-grid-count.md): the order $n^{7/20}$ on the grid of the paper also for the cross-validated pilot, and an upper bound beyond $n^{3/4}$ cells.
Related notes cover
[full-sample selection](notes/full-sample-counts.md) and
[sharp families of histograms](notes/two-theorems.md).

The [pilot-based budget theorem](INTRINSIC-LEAN.md#the-compact-pilot-based-budget-theorem)
uses a single cross-validated linear spline for all bin caps.

## Information and adaptive partitions

[The information threshold](notes/information-theorem.md) compares what the final
partition learns with what a tree learns when pruning is free. It links the Haar,
Kakutani and translated-tree proofs, the local 40–60 construction and
[issue 8](https://github.com/JonasMoss/phorogram/issues/8). [Lean verifies the main information theorem](notes/information-lean.md).
[The first bits are worth the most](notes/small-rate.md): at a small rate $r$ the gain is of order $\sqrt r$, with an explicit constant, the same for menus and for arbitrary descriptions. [Verified in Lean](lean/Information/SharpRate.lean).
[A fixed tree gains more slowly](notes/halving-rate.md): for pruned halving the typical order is $r^{2/3}$ (paper proof, checked numerically). [Menus of cuts](notes/menu-rate.md): one formula for the whole curve of risk against information, for every finite menu. One fixed fraction gains $r^{2/3}$, and 40–60 gains $\sqrt r$, because a mirror image is free on average (paper proof, checked by AI referees; for one fraction the rate and its constant, for samples and over all rules for pruning, are in [Lean](lean/OneCut.lean)). [Arithmetic of the cuts](notes/menu-arithmetic.md): halving with 25–75 gains exactly as much as all partitions, but halving with 40–60 gains only $r$ times a power of $\log\frac1r$ (paper proof, checked by an AI referee).
The [recursive split dictionary results](notes/recursive-phase.md) include the Gaussian risk formula and, with no hypothesis left, the empirical mean formula. The [KMT coupling](../vendor/kmt/README.md) is vendored. [Numerical constants](notes/split-constants.md): halving only costs 3.3 times the free optimum, and for every linear density that is not uniform its scaled risk oscillates in $\log n$ without a limit ([in Lean](lean/Halving.lean)). 40–60 costs 2.0 times and five equally spaced fractions 1.43 times. [Cuts into several pieces](notes/split-patterns.md): the same limit theorem for the mean risk, for every finite menu ([in Lean](lean/Patterns.lean)). On paper it holds almost surely too, and for every menu whose pieces have lengths bounded below. The constant is one number unless all pieces are powers of one ratio. With thirds the risk swings by about 3 percent, with ten equal pieces by a factor of two. [Rate in the number of fractions](notes/split-rate.md): $q$ fractions cost at least $\kappa/q^2$ more than free knots, by a bound for any family with at most $A^N$ partitions with $N$ knots. For $q$ equally spaced fractions the price is at most of order $(\log q)^5/\sqrt q$. All of this is in Lean ([CountGap](lean/CountGap.lean)). [Each further fraction](notes/split-strict.md) lowers the risk strictly, for every non-uniform density in $H^1[0,1]$, also in Lean ([MenuStrict](lean/MenuStrict.lean)). [A rule computed from the sample](notes/class-rule.md) has the risk of the tree oracle to first order, and the same estimate serves every other class of partitions ([in Lean](lean/ClassRule.lean)). The main points are on [one page](notes/tree-histograms.md).

## Research and replication

The [main theorems](notes/main-theorems.md) are on one page (draft), with the tame, free cut and tree results. The [handoff](notes/handoff.md) has the state of the project and what is open.

Start with the [theorem overview](notes/theorems.md), [count law](notes/count-law.md)
and [risk calculation](notes/sharp-honest-oracle.md). The [reviews](reviews/)
record checks on individual arguments. See [Lean verification](COUNT-LEAN.md)
for formal statements and build instructions.

Run simulation commands from this directory. See the [whole-line study](sim/whole/README.md),
[Berlinet–Devroye comparison](sim/bd/README.md) and [local model](notes/local-model.md). Greedy splitting has its own [notes](notes/greedy-bins.md) and [simulations](sim/greedy/README.md). An [overview](notes/adaptive-splitting.md) collects what is known about adaptive splitting, with known density and from the data alone. A [note on CART](notes/cart.md) explains why trees that choose their cuts from the data fail, whatever the pruning, and why greedy splitting with known density works (proofs on paper, checked by AI referees, and simulations). [Without it](notes/raw-trees.md) the taut string is a greedy tree without a threshold, and trees that test each cut do much worse in the local model. With [a few random candidate cuts](notes/random-candidates.md) at each node, greedy splitting and the best tree each have a single limiting constant (paper proof, Brownian model, checked by AI referees). [For samples](notes/random-candidates-samples.md) this holds for the best tree and every density in $H^1[0,1]$, and for greedy splitting from many equal bins, but not always from one bin (paper proof, checked by an AI referee). From one bin it does hold for [monotone densities](notes/random-candidates-monotone.md) with slope bounded away from zero, and for [typical smooth densities with finitely many bumps](notes/random-candidates-bumps.md) if and only if there are at least two candidates per bin (paper proofs, checked by AI referees). For linear densities a slowly growing number of greedy starts, recombined, has the oracle's constant ([paper proof](notes/greedy-many-theory.md), [partly in Lean](notes/greedy-sufficiency-lean.md)). The [taut string](notes/taut-string.md), a histogram without a pilot, has about three times the oracle's loss (limit verified in Lean, the number is numerical). A histogram with a penalty on its [high frequencies](notes/penalized-sharp.md) has the oracle's constant for every density in $H^1[0,1]$ (verified in Lean).
The comparison scripts use the estimators in the adjacent [spline project](../splines/sim/README.md).
