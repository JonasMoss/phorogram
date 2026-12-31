# Least width and price per bin

*Written by an AI agent. No human has read this. The literature check is not done, so nothing here is claimed to be new.*

## The answer

Fit a histogram by choosing the partition with the best score, least squares or
likelihood, among all partitions into bins of width at least $w$. Charge a price
$\lambda$ for each bin. How does the loss depend on $w$ and $\lambda$? And what if we choose the number of bins
instead of a price?

* **Width of order $n^{-1/3}$.** The loss is of the best order, $n^{-2/3}$, at any fixed
  price, even zero. The constant depends on the width and the price.
* **Smaller widths.** A raw fit finds bins that contain only noise. The loss is at least
  of order $(L/n)^{2/3}$ with $L=2\log(n^{-1/3}/w)$, so the rate $n^{-2/3}$ is lost, and no price
  fixed in advance avoids it. For $w=n^{-\beta}$ this is a power of $\log n$.
* **The price has to be about $L$.** Just above $L$ the loss has the least possible
  constant $C$. Just below, it is $3C$. At half of $L$ and lower it is of larger order.

* **Choosing the number of bins instead.** For each number of bins, take the best fit. AIC
  picks the number by adding an estimate of how much the fit flatters itself. If that amount is
  known exactly, AIC does as well as seeing the true loss of every fit, to first order,
  as long as $n^2w\to\infty$ under Theorem 3. At $w\sim c n^{-1/3}$, one split of the sample
  suffices to estimate the correction and match hindsight (Paper, section 4). At smaller widths the logarithm stays.

So a complexity penalty cannot replace a sensible least width. Equal bins with a good width have
the rate $n^{-2/3}$. The best histogram for the sample has it too, with a
smaller constant. The logarithm is what one pays for letting the data choose among
very many partitions by their fit.

![Loss against price: the constant jumps from 3C to C at the critical price.](width-and-price.svg)

*Limit of the scaled loss, divided by its least value $C$, at price $qL$.
For $q>1$ only the bias part is in Lean.*

## Setting

A sample of size $n$ comes from a density $f$ on $[0,1]$. A partition $D$ has half-open
bins $I$ with counts $N_I$ and heights $\hat f_I=N_I/(n|I|)$. Let $\phi_1(y)=y^2-y$ and $\phi_0(y)=2y\log y$,
and in general $\phi_\alpha''(y)=2y^{\alpha-1}$ with $\alpha\ge0$. The rule picks any partition
with bins of width at least $w$ whose score
$$n\sum_{I\in D}|I|\,\phi_\alpha(\hat f_I)\;-\;\lambda\sum_{I\in D}\hat f_I^{\,\alpha}\Bigl(1-\frac{N_I}n\Bigr)$$
is within one unit of the supremum. For $\alpha=0$ this is twice the log likelihood minus
exactly $\lambda(|D|-1)$. So prices are on the scale of $\chi^2$, and AIC is $\lambda=2$.
For $\alpha=1$ it is least squares, with a price proportional to the height.

The loss $D_\gamma(f,\hat f)$ is the Bregman divergence of $\phi_\gamma$, with the true density first.
It is the integrated squared error for $\gamma=1$ and twice the Kullback–Leibler divergence
for $\gamma=0$. In that case the heights are first mixed with a uniform density of weight
$1/n$, because an empty bin makes the divergence infinite. The powers $\alpha$ and $\gamma$ need not agree.

**Fast widths** means $L\to\infty$ and $nw/\log n\to\infty$. So $w$ is much smaller than
$n^{-1/3}$ and much larger than $\log n/n$. In the results for fast widths we use
$$L=2\log\frac{n^{-1/3}}w,\qquad C_\gamma=\frac1{2\sqrt[3]6}\int_0^1f^\gamma\Bigl(\frac{f'^2}f\Bigr)^{1/3},
\qquad R_n(\lambda)=\Bigl(\frac nL\Bigr)^{2/3}\mathbb E\,D_\gamma(f,\hat f).$$
For squared error $C_1=0.275\int(f|f'|)^{2/3}$.

**Densities.** The theorems for fast widths are proved for a class called
[`Model`](../lean/Penalised/FastAssembly.lean): $f$ is continuous and positive, with regularity conditions
on its pieces. [`model_of_slope`](../lean/Penalised/FastExample.lean) shows that it contains every positive
$f$ in $C^2$ with $f'\ne0$ on $[0,1]$. For positive $H^1$ densities bounded away from zero,
[`AttainedModel.build`](../lean/Penalised/FastAttainedModel.lean) (Lean) derives the model
from the [finite slope and flat piece conditions](../lean/Penalised/FastMarkedPieces.lean)
of section 3. It uses the derivative on $(0,1]$ as the input profile.

## Results

### 1. Width of order $n^{-1/3}$

**Theorem 1** (Lean, [`estimator_mise_limit`](../lean/Penalised/EdgeLimit.lean)). *Let $f\in H^1[0,1]$ be any density,
zeros allowed, and use least squares ($\alpha=1$). Let $n^{1/3}w\to c>0$, with a fixed price $\lambda\ge0$ and
a fixed tolerance $\delta>0$ in place of one unit. Then*
$$n^{2/3}\,\mathbb E\int(\hat f-f)^2\;\to\;\frac1c\int_0^1f\;\mathcal C\Bigl(c^{3/2}\frac{f'}{\sqrt f},\lambda\Bigr),$$
*where $\mathcal C(\theta,\lambda)$ is the loss per unit of length of the same rule for Brownian motion with slope
$\theta$ and least width 1.*

A finite-sample bound with the same rate is in [`h1_mise_bound`](../lean/Penalised/Rate.lean)
(Lean). The function $\mathcal C$ has no closed form. For other fitting powers $\alpha$, likelihood included, there is a
written proof of the same limit (Paper, [note](../notes/h1-fixed-width.md)).

**When do equal bins win?** The best equal bins have the limit $r_*J^{1/3}$, where
$$r_*=\frac3{2\sqrt[3]6}\approx0.8255,\qquad J=\int_0^1f'^2,\qquad I=\int_0^1(f|f'|)^{2/3}\le J^{1/3}.$$
There is equality exactly when $f'^2/f$ is constant. Let $K_*$ be the least loss per unit of length, over all widths and prices, of the penalised fit to
Brownian motion with slope 1.

**What is proved.** The best constant in Theorem 1 over $c$ and $\lambda$ is at least $K_*I$, with equality for
some densities, such as $3x^2$. Its order is $I\,(\log\frac{eJ^{1/3}}I)^{2/3}$
(Paper, [proof](../notes/universal-heterogeneity.md)). So fitted bins win when $I/J^{1/3}$ is small, that is, when the
steep part of $f$ holds little of the mass. If $K_*>r_*$, equal bins win when
$I/J^{1/3}>r_*/K_*$, that is, when $f'^2/f$ is nearly constant. The density $\frac12+x$ has $I/J^{1/3}\approx0.99$.

**Is $K_*>r_*$?** Very likely, but not proved for all widths and prices. Let $R(\delta,\lambda)$ be the loss for Brownian
motion with slope 1, least width $\delta$ and price $\lambda$, so $K_*=\min R$.

| What is known | Status |
|:--|:--|
| $K_*\ge0.83$ at 99 percent confidence. The minimum in simulations is above 1 | Simulation, [test](../notes/global-risk.md), [minimum](../sim/fixed_width/README.md) |
| $K_*>0.58871$, which is over 2.47 times the constant of an oracle that places cuts by true loss | Computer-assisted, [bound](../notes/homogeneous-gap.md#a-lower-bound-inside-the-unresolved-region) |
| $R>0.8255>r_*$ at every price for $\delta\le1.02$, at every width for $\lambda\ge1.48$, and in parts of the interior. At price two $R>0.884$ | Computer-assisted, [exclusions](../notes/homogeneous-gap.md#price-and-width-exclusions) |
| Equal bins win when the price is at least two and $I/J^{1/3}\ge0.935$. For $\frac12+x$ they win at every price from $1.6$ on | Computer-assisted, [proof](../notes/universal-heterogeneity.md#equal-bins-at-price-two) |
| At price zero $R>0.828$ for $\delta\le1.17$. At prices up to $0.016$, $R>r_*$ for $\delta\le1.16$ | Computer-assisted, [isotonic comparison](../notes/homogeneous-gap.md#isotonic-comparison-at-low-prices) |
| At every price $R>0.65363$ for $\delta\ge1.9$, and $R>0.8256>r_*$ for $\delta\ge2.537$. At $\delta=1.9$ and zero price $R>0.65377$ | Computer-assisted, [split test](../notes/bin-response.md#using-the-score-of-a-split), [wide bins](../notes/bin-response.md#8-averaging-on-the-jump-plateaux) |
| At any width and price, risk at most $0.8255$ requires a limiting bin count per unit length in $(0.3647,0.962/\delta)$. At $\delta=1.9$ the upper endpoint drops to $0.955/1.9$ and at zero price to $0.954/1.9$ | Computer-assisted, [ordered cuts](../notes/homogeneous-gap.md#ordered-cuts-and-little-spare-length) |

At price zero the comparison is open for $1.17<\delta<2.537$.
At width $1.9$ and price zero the [terminal score tests](../notes/knot-noise.md#testing-the-two-finite-expectations-with-stored-bits)
give $R(1.9,0)>0.853543$ under the independent uniform bit model
(**Simulation**). The [finite targets](../notes/knot-noise.md#what-remains-to-certify)
describe what would suffice for a deterministic comparison.
At $\delta=1.9$ the [local test](../notes/knot-noise.md#how-many-paths-must-the-score-comparison-cover)
cannot settle it by checking the score on only $7.5\%$ of paths
and using the cheapest bin at each point elsewhere (Paper, checked by
an independent AI agent). A [four-lattice bound](../notes/knot-noise.md#why-moving-the-cuts-alone-cannot-suffice)
also rules out relying on comparisons at the same or higher bin count
alone (Computer-assisted).

The [proof dependencies](../notes/homogeneous-gap.md#where-to-resume)
separate the global bounds from the open test at one width and price.
See the [verification commands](../notes/knot-noise.md#how-to-recheck-the-calculation)
for the numerical checks.

**The minimum itself** (Paper, checked by an independent AI agent). It
[is attained](../notes/knot-noise.md#hindsight-over-all-widths-and-prices). Even choosing the width and price after
seeing the true loss of every penalised fit gives the same limit $K_*$. The proof uses a
[stationary law for the cuts](../notes/knot-noise.md#the-original-fit-with-data-chosen-width-and-price)
and [strict slack above the floor](../notes/noise-response.md#which-bins-can-attain-the-floor).
The [derivative of the fitting score](../notes/knot-noise.md#risk-from-the-width-and-price-derivatives)
in the width is strictly negative. It enters the risk exactly and gives
[necessary conditions at a minimum](../notes/knot-noise.md#a-test-at-a-possible-minimiser).
By a [curvature inequality](../notes/knot-noise.md#curvature-along-rays-of-prices) bias is more than one third of the risk there.

**Why fitting the bins should cost more than $r_*$.** Cut selection changes both the width cost and the
noise. The [noise difference can have either sign](../notes/knot-stein.md#noise-on-three-minimum-widths-with-moving-endpoints)
even with every feasible cut available. It matters how much the two costs add to.

* *Pooling downward jumps* (Paper). The [cost of deleting cuts](../notes/knot-stein.md#the-cost-of-pooling-downward-jumps)
  gives a [short-window test of loss](../notes/knot-stein.md#a-local-test-using-the-lowest-selected-cut).
  The [lattice replay](../notes/knot-stein.md#what-pooling-costs-on-long-lattices)
  is encouraging (Simulation).

* *Refit on new data* (Lean). There is a [uniform strict gap](../notes/knot-noise.md#a-uniform-gap-for-independent-refitting),
  even for data-chosen prices and widths ([`Free.Refit.fresh_mean`](../lean/HaarRisk/KnotFresh.lean)).
  For the original fit, [`Free.exterior_mean`](../lean/HaarRisk/KnotExterior.lean)
  gives a [strict exterior risk bound](../notes/gap-analytic.md#1-a-pathwise-bound-from-adjacent-merges)
  using the same width penalty.
* *A given number of bins* (Paper). The noise is compared [near the largest possible number](../notes/knot-tilt.md#many-movable-knots-near-the-largest-count)
  (refereed by an independent AI agent), and there is an [exact leading term for small slack](../notes/knot-tilt.md#exact-leading-term-at-each-fixed-count).
  At the number that the price selects there is a [noise bound](../notes/knot-tilt.md#positive-excess-at-the-penalised-count)
  for some widths and prices. The sign in general is open, and
  [switching identities](../notes/knot-stein.md#switching-between-unrestricted-partitions) show why conditioning on one bridge can fail.
* *Three bins against two* (Computer-assisted). On a
  [fixed span of three minimum widths](../notes/knot-stein.md#three-bins-against-a-free-cut-on-a-fixed-span),
  choosing between three equal bins and two bins with a free cut costs
  strictly more than equal bins at their best width, even with a data-chosen price.
  With moving endpoints the same comparison [raises the local lower bound](../notes/knot-noise.md#one-new-cut-in-place-of-two)
  and [forces spare length](../notes/knot-noise.md#replacing-three-bins-near-the-maximum-count)
  at minimum width $1.9$. The first result uses zero price, the second any nonnegative price.
* *Testing both two and three bins* (Paper). At zero price the
  [two local tests together](../notes/knot-noise.md#when-the-two-tests-require-different-cuts)
  force a higher mean loss than taking the better bound separately on each path.
  Their joint mean at width $1.9$ is above $r_*$ on
  [four grids](../notes/knot-noise.md#testing-three-consecutive-bins-against-two-on-the-lattice) (Simulation).
* *Prunings of a fixed tree* (Lean, Gaussian Haar coordinates). The [risk](../notes/knot-stein.md#selection-from-a-fixed-tree)
  is at least the best fixed cost among common refinements ([`SplitTree.tree_oracle`](../lean/HaarRisk/KnotPruning.lean)).
  On a straight line the excess over $r_*$ has a [cubic lower bound](../notes/knot-stein.md#how-much-width-cost-must-remain)
  ([`SplitTree.tree_cubic`](../lean/HaarRisk/KnotPruning.lean)), and the exponent is sharp even at a fixed number of bins
  ([`midpoint_sharpness`](../lean/HaarRisk/KnotSandwich.lean)).
* *Many trees* (Lean). On one Brownian path the cubic bound survives
  [choosing among subexponentially many trees](../notes/knot-stein.md#choosing-a-tree-on-the-same-data)
  ([`Many.brownian_many`](../lean/HaarRisk/KnotBrownian.lean)). This does not reach the original fit: even exponentially many
  preassigned trees [miss its fitting score](../notes/knot-stein.md#why-preassigned-trees-miss-the-free-optimum)
  by at least a positive multiple of the length, with high probability at
  fixed positive least width and nonnegative price ([`ListGap.tree_comparison`](../lean/HaarRisk/KnotListGap.lean)).

### 2. The jump at the critical price

**Theorem 2** (Lean, [`price_jump`](../lean/Penalised/FastExample.lean)). *Let $f\in C^2$ be positive with $f'\ne0$ on $[0,1]$.
Let $\alpha,\gamma\ge0$, let $w$ be a fast width, and take a fixed choice of the fit with heights mixed as
above. Let $b_n>0$ with $b_n\to0$ and*
$$\sqrt{\frac{\log L}L}+\sqrt{\frac{\log n}{nw}}=o(b_n).$$
*Then:*

| Price $\lambda$ | Limit of $R_n(\lambda)$ |
|:--|:--|
| $(1+b_n)L$ | $C_\gamma$ |
| $(1-b_n)L$ | $3C_\gamma$ |
| $qL$ with $\frac12<q<1$, $s=(2q-1)^{1/3}$ | $C_\gamma\,(s^2+2/s)$ |
| $0$ | $\infty$ |

*For every sequence of prices $\lambda_n\ge0$ fixed in advance, $\liminf R_n(\lambda_n)\ge C_\gamma$.*

[`linear_jump`](../lean/Penalised/FastExample.lean) (Lean) is the case $f(x)=\frac12+x$, $w=n^{-1/2}$, with squared error
and explicit prices, and has no hypotheses left. There $C_1\approx0.273$.

For all densities in `Model`, with several slopes and flat pieces (Lean, conditional on
`Model` when $f$ has more than one piece):

* The number of bins, divided by $(n/L)^{1/3}$, tends to $6^{-1/3}\int(f'^2/f)^{1/3}$ just above $L$
  ([`Model.bin_count`](../lean/Penalised/FastTransfer.lean)).
* The bound from below is the best possible, and is attained at the explicit price $(1+\sqrt{e_n})L$, where $e_n$ is
  the sum of roots in Theorem 2 ([`Model.sharp_floor`](../lean/Penalised/FastOptimum.lean),
  [`Model.sqrt_attains`](../lean/Penalised/FastOptimum.lean)).
* At any price with $\limsup\lambda/L\le\frac12$ the scaled loss tends to infinity
  ([`Model.expected_escape`](../lean/Penalised/FastUniversal.lean)). This does not mean that the histogram is inconsistent.
* If $\lambda/L\to q\ge1$, the bias part tends to $q^{2/3}C_\gamma$ ([`Model.bias_fixed`](../lean/Penalised/FastOptimal.lean)).
  That the total loss has the same limit for $q>1$ is proved only for the local model below (Paper).
* For $\gamma>0$ mixing is not needed ([`Model.expected_power`](../lean/Penalised/FastPowerMean.lean)).
  Without it the expected Kullback–Leibler loss just above $L$ is infinite for all large $n$
  ([`eventual_infinite_kl`](../lean/Penalised/FastKL.lean)).

The fitting power $\alpha$ is not in the constant. Least squares and likelihood cost the same to
first order at the same price.

### 3. Inside the window

Theorem 2 leaves out prices with $|\lambda-L|$ of order $\sqrt{L\log L}$ or less. These results
are for cuts anywhere in $[0,1]$, positive densities whose pieces are flat or $C^{1,\eta}$ with $|f'|$ bounded away from zero, at least
one slope, and $nw/(\log n)^3\to\infty$. They have been audited only by AI agents, in part by their author.

Take $f\in H^1[0,1]$ bounded away from zero and a finite partition into those pieces.
Fix fitting and evaluation powers $\alpha,\gamma\ge0$ and an observable family of one-unit
near-maximisers. Put $B=L+\frac53\log L$.

* **First-order optimality** (Lean). The infimum of $R_n$ over nonnegative deterministic
  prices tends to $C_\gamma$. An eventually nonnegative sequence attains this infimum
  up to $o(1)$ exactly when $\lambda/L\to1$ and $\lambda-B\to+\infty$
  ([`AttainedInfimum.first_order_iff`](../lean/Penalised/FastAttainedInfimum.lean),
  [proof and constants](../notes/price-localisation.md#first-order-risk)).
* **Below the jump** (Paper). The limit is $3C_\gamma$ if $\lambda-B\to-\infty$
  and $\lambda/L\to1$, including $\lambda=L$
  ([proof](../notes/critical-global.md), [sharper window](../notes/critical-tight.md)).
* **Its shape** (Paper). At $\lambda=B+x$, with $r=(6f/f'^2)^{1/3}$ and the integral over the slopes, the limit is
  $$C_\gamma+\int\frac{f^\gamma}rF_r(x),\qquad F_r(x)=1-I_0\Bigl(\sqrt{\tfrac{2r}{3\sqrt{2\pi}}e^{-x/2}}\Bigr)^{-2}$$
  ([proof](../notes/critical-curve.md), [audit](../reviews/critical-curve-audit.md)).
* **The best price** (Lean). A deterministic nonnegative price comes within $o(1/L)$
  of the least scaled expected loss exactly when
  $\lambda=L+\frac{11}3\log L+2\log\dfrac{\int_{\rm slopes} f^\gamma}{4\sqrt{2\pi}\,C_\gamma}+o(1)$.
  See [the theorem and constants](../notes/critical-optimum.md),
  [SlopeSumOptimal.sharp](../lean/Penalised/FastSlopeSumOptimal.lean) and
  [the example with $f(x)=1/2+x$ and $w=n^{-1/2}$](../lean/Penalised/FastSlopeSumPriceExample.lean).
  [SlopeSumPriceProfile.fixed_gap](../lean/Penalised/FastSlopeSumPriceProfile.lean)
  also gives the [limiting cost of any fixed offset](../notes/critical-optimum.md#risk-differences-and-the-argmin).
* **Stationary points** (Lean). For strictly positive polynomial densities,
  [StationaryExterior.discard](../lean/Penalised/FastStationaryExterior.lean)
  controls the entire loss of bins meeting [shrinking neighbourhoods of all stationary points](../notes/critical-optimum.md#removing-all-stationary-neighbourhoods-at-once).
  The sharp price for this larger class remains open.
* **Why the positive floor matters** (Paper, no independent AI review).
  For $f(x)=2x$ and $w=1/\lceil\sqrt n\rceil$, least-squares fitting with the
  prescribed mixed KL loss admits one-unit fits for which the stated price
  fails. See the [counterexample for polynomial densities](../notes/critical-optimum.md#counterexample-for-polynomial-densities).
**Estimates behind the best price** (Lean)

| What | Lean | Explained in |
|:--|:--|:--|
| If $\lambda/L\to1$, then $\lambda-L-\frac{11}3\log L\to s$ exactly when $L$ times the contribution to $R_n$ from widths at most $(L/n)^{1/3}/L^6$ tends to $e^{-s/2}\int_{\rm slopes}f^\gamma/(3\sqrt{2\pi})$ | [`AttainedShort.profile`](../lean/Penalised/FastAttainedShort.lean) | [short-bin loss](../notes/critical-geometry.md#expected-short-bin-loss) |
| Counts of interior short bins, for both signs of tilt. They give the [long-bin risk comparison](../lean/Penalised/FastSlopeSumPriceProfile.lean) in the whole first-order optimal region | [SlopeSumOptimal.counts](../lean/Penalised/FastSlopeSumOptimal.lean) | [two tests](../notes/response-profile.md#two-tests-on-interior-short-counts) |
| Short bins are isolated and spaced | [SlopeSumRunKeep.prepare](../lean/Penalised/FastSlopeSumRunKeep.lean) | [geometry](../notes/response-profile.md#geometry-with-both-short-and-long-bins) |
| Coupled fits on an interior window | [SlopeSumOuterJoint.uniform](../lean/Penalised/FastSlopeSumOuterJoint.lean) | [windows](../notes/rare-exterior.md#tilted-fits-on-an-interior-window) |
| Comparison with fits that have long bins only, for both tilts | [SlopeSumLongMean.estimate](../lean/Penalised/FastSlopeSumLongMean.lean) | [all-long comparison](../notes/response-profile.md#count-tests-and-the-all-long-comparison) |
| A surcharge on short bins confines the count tests to a logarithmic window | [SlopeSumTerminal.effective](../lean/Penalised/FastSlopeSumTerminal.lean) | [fixed cap](../notes/response-profile.md#fixed-cap-and-removal-of-short-bins) |
| Long bins that meet flat pieces, also across into slopes, have negligible loss at price ratio one | [SlopeSumFlats.limit](../lean/Penalised/FastSlopeSumFlats.lean) | [flats](../notes/response-profile.md#long-loss-meeting-flats) |
| Loss missed by clipping to tiles, also across adjacent slopes | [SlopeSumExterior.expected](../lean/Penalised/FastSlopeSumExterior.lean) | [clipping](../notes/response-profile.md#removing-slope-bins-from-the-missed-charge) |
| Signed long loss with an explicit remainder, for negative tilt only | [SlopeSumSupport.signed](../lean/Penalised/FastSlopeSumSupport.lean) | [all widths](../notes/response-profile.md#local-comparison-with-all-bin-widths) |
| One-sided expected pressure on regular tiles, with uncapped loss | [SlopeSumPressure.signed](../lean/Penalised/FastSlopeSumPressure.lean) | [pressure](../notes/response-profile.md#expected-pressure-on-regular-tiles) |
| Inserting prescribed cuts, for the original score and bounded marks per bin | [SlopeSumInsertion.expected](../lean/Penalised/FastSlopeSumInsertion.lean) | [insertion](../notes/response-profile.md#inserting-prescribed-cuts) |
| [Condition (3)](../notes/response-profile.md#the-exact-obstruction) for the Brownian pressure with continuous cuts. Corners are allowed | [WienerSlope.left_increment](../lean/Penalised/FastWienerSlope.lean) | [Wiener pool](../notes/response-dilation.md#the-compact-wiener-pool) |
| Tilted bounds on Brownian blocks | [WienerPhysical.block](../lean/Penalised/FastWienerPhysical.lean) | [blocks](../notes/response-profile.md#tilted-brownian-blocks) |
| On full dyadic Gaussian grids, the expected winning count per length has a uniformly vanishing derivative in the log noise | [FlankTheorem.derivative](../lean/Penalised/FastFlankTheorem.lean) | [hypotheses and rate](../notes/response-tubes.md#finite-gaussian-score-bound) |
| On coupled Gaussian grids, a pilot covers the winning cuts with a vanishing share of the coarse cells | [`CombTheorem.prediction`](../lean/Penalised/FastCombTheorem.lean), [`CombCover.sparse`](../lean/Penalised/FastCombCover.lean) | [prediction](../notes/response-tubes.md#prediction-for-coupled-gaussian-grids) |
| A common rotation for which redrawing the unselected innovations changes the total count by $o(1)$ in mean square | [FlankDyadic.unselected](../lean/Penalised/FastFlankDyadic.lean) | [rotation](../notes/response-tubes.md#dyadic-rotation) |

### 4. Choosing the number of bins: AIC and hindsight

Except for the likelihood comparison at the end, this section uses least squares with an ordinary count of bins. For each $k$ let $\hat g_k$ be the best
fit with $k$ bins of width at least $w$, with training score $T_n(g)=\int g^2-\frac2n\sum_ig(X_i)$ and loss $L_k=\int(\hat g_k-f)^2$.
The fit looks better on its own data than it is. The **optimism** is the expected difference,
$$O_k=\mathbb E\Bigl[\int(\hat g_k-f)^2-\int f^2-T_n(\hat g_k)\Bigr].$$
So $T_n(\hat g_k)+O_k$ estimates the loss without bias, up to a constant. That is the idea of AIC. There are three ways to choose $k$:

* **AIC** takes the optimism that $\hat g_k$ would have if its cuts were fixed in advance,
  $\frac2n\sum_I\hat f_I(1-N_I/n)$. This is the price $\lambda=2$ of the setting above. With fitted cuts it is too small.
* **Perfect AIC** uses the exact $O_k$. For fitted cuts the notes call it CIC, for *cube root information criterion*.
* **Hindsight** sees $f$ and takes the $k$ with the least $L_k$.

The [general CIC definition](../notes/count-optimism.md#definition-and-a-sufficient-condition-for-cic-attainment)
also covers variable selection. See the [implication table](../notes/count-optimism.md#which-implications-can-fail)
and [nested sieve example](../notes/count-optimism.md#is-this-a-sieve-problem)
for the distinction between choosing the count and choosing which fits to retain
(**Paper**, unrefereed).

**How large is the optimism?** Fix $k\ge2$ and $w<\frac1k$ as $n\to\infty$. Let $f$ be positive and $C^1$, and let the best histogram with $k$ bins be unique,
with positive definite curvature, bins wider than $w$ and different neighbouring heights. Let $L_k^*$ be its loss. Then
$$n^{2/3}(\mathbb E L_k-L_k^*)\to m,\qquad n^{2/3}\,O_k\to4m,$$
with $m>0$ given by a Brownian maximum with quadratic drift (Paper, [proof](../notes/count-optimism.md#2-fixed-count-and-a-width-floor-with-slack)).
With fixed cuts both are of order $\frac1n$ and the factor is 2. For two bins, $f=\frac12+x$ and $w=\frac1{10}$ the
statement is proved in Lean ([`linear_cic`](../lean/HistogramAIC/Linear.lean), [`factor_four`](../lean/HistogramAIC/Linear.lean)).
The factor is for a fixed $k$. It is not known to hold when $k$ grows.

**Theorem 3** (Paper). *Let $f$ be a positive, nonconstant density on $[0,1]$. For every $k$ with $kw\le1$ take a fit with $k$ bins, real cuts and
nearly the best score. Choose $\hat k$ by perfect AIC.*

1. *Let $f\in C^1$, $w\to0$ and $\liminf n^{1/3}w>0$, with all scores within a common $o(\frac1{nw})$ of the best. Then
   $\mathbb E L_{\hat k}/\mathbb E\min_kL_k\to1$.*
2. *Let $f$ be continuous and piecewise $C^1$ with finitely many pieces, $w=o(n^{-1/3})$, and all scores within $\frac1n$ of the best. Then*
$$\frac{\mathbb E L_{\hat k}}{\mathbb E\min_kL_k}\to1\quad\Longleftrightarrow\quad n^2w\to\infty .$$

So perfect AIC needs very little: $w=n^{-1.9}$ is enough, far below the typical distance $\frac1n$ between observations. It fails from $n^{-2}$ on, where
two observations can share a shortest bin by chance. This is rare, but the loss is then so large that it decides the mean.
For $f=\frac12+x$ and $w=\frac1{100n^2}$ the ratio is at least 19 for every $n\ge200$ ([proof](../notes/count-optimism.md#a-width-where-perfect-cic-fails)).

*Who has checked it.* Two independent AI agents refereed the [threshold](../notes/count-optimism.md#8-the-threshold-for-perfect-cic) and the
[case $nw\le n^{-\eta}$](../notes/fit-then-count.md#6-sparse-counts-and-exceptional-clusters) that it uses. Two others refereed
[part 1](../notes/count-optimism.md#6-perfect-cic-over-all-feasible-counts) or the
[widths from there up to $n^{-1/3}$](../notes/count-optimism.md#7-perfect-cic-below-the-cube-root-width), one each, and found no gap ([reports](../reviews/perfect-cic-referee.md)).
In Lean are the steps from uniform bounds to selection ([`Row.oracle_limit`](../lean/HistogramAIC/FullRange.lean),
[`Clusters.selected_mean`](../lean/HistogramAIC/Clusters.lean)), but not the bounds.

**A number is a price.** The best fit at an ordinary price $p$ per bin is also the best fit for its own number of bins. Conversely, in the limit every
number below the largest possible one has a price. It is minus the slope of the best score as a function of the number, and it is negative for numbers above the one that the best fit without a price has.
Let $n^{1/3}w\to c$ and $kw\to z\in(0,1)$, let $f$ be as in part 1, and let $\ell(p)$ be the limit of the least score plus price, as defined in
[the proof](../notes/count-optimism.md#the-count-curve), where it is called $h$. A price for $z$ is any real $p$ that maximises $\ell(p)-pz$. With such a $p$
$$n^{2/3}\,\mathbb EL_k\;\to\;\frac1c\int_0^1f\;\mathcal C\Bigl(c^{3/2}\frac{f'}{\sqrt f},\frac pf\Bigr)$$
(Paper). This is Theorem 1 with the price $p/f(x)$ in place of $\lambda$, and with $\mathcal C$ extended to negative prices. In Lean:
prices exist for Brownian motion with one slope ([`support_interior`](../lean/HistogramAIC/Support.lean)), and $\mathcal C$ is the derivative of the optimal score at
prices of both signs ([`brownian_deriv_signed`](../lean/Penalised/BrownianPeak.lean)).
Four consequences are useful here.

* **Perfect AIC is never worse than equal bins of width $w$, to first order, when $w$ is of order $n^{-1/3}$** (Paper). The largest number of bins has no
  finite price. It is the limit of price $-\infty$, and it forces nearly all bins to have the least width. Its loss is that of equal bins,
  $n^{-2/3}\bigl(\frac1c+\frac{c^2}{12}\int f'^2\bigr)$. Perfect AIC has the least loss over all numbers, so at most this. At the best $c$ that is $r_*J^{1/3}$, the constant of the
  best equal bins. A price $\lambda\ge0$ cannot do the same where $K_*I>r_*J^{1/3}$.

* **Is the largest count best?** For $f=\frac12+x$ it is a strict local minimum of the limiting loss as a function of $kw$ at every $c>0$.
  At small fixed $c$ a much smaller count wins (Paper, [proof](../notes/count-optimism.md#does-perfect-cic-take-the-largest-count), refereed by an AI agent).
  The exclusion covers $0<c\le1/25$ ([Paper](../notes/count-optimism.md#a-fixed-count-fraction-without-the-airy-estimate))
  and $0<c\le1/12$ ([Computer-assisted](../notes/count-optimism.md#an-exclusion-through-one-twelfth)).
  The [Lean checks](../lean/HistogramAIC/CountRange.lean) take the stochastic bounds as inputs.
  On a mesh of $w/256$ the ordinary price 9 beats the maximum at $c=0.4$, using about 11 percent of the available bins.
  At $c=1$ the maximum beats all 16 prices tried from $-80$ to $12$ (Simulation, [table and code](../notes/count-optimism.md#slope-and-mesh-check)).
  Whether it is globally best at $c=1$ with real cuts remains open.

* **At smaller widths perfect AIC and hindsight do not remove the logarithm** (Paper). There they only find the best ordinary price. In the local model (Brownian motion with slope one,
  bins of length at least $\delta$) the best number has loss
  $\sim\kappa\Lambda^{2/3}$ per unit of length as $\delta\to0$, with $\Lambda=2\log\frac1\delta$ and $\kappa=\frac1{2\sqrt[3]6}$. That is the loss just above the critical price
  ([proof](../notes/least-squares-count.md), refereed by an AI agent). The best partition costs about $0.220$ and equal bins $0.825$, without any logarithm.
* **The right price is better than the best number** when $f$ varies (Paper). An ordinary price has to stop noise bins where $f$ is largest,
  and is then too high elsewhere. A price proportional to the height fits everywhere. For $f=\frac12+x$ and fast widths the best
  number gives $R_n\to\kappa(\frac32)^{2/3}\approx0.361$ ([proof](../notes/count-optimism.md#explicit-answer-for-the-linear-density)). In Theorem 2
  the price just above $L$ gives $C_1\approx0.273$.

At $w=\frac1n$, for $f$ as in part 2, the best number has loss $\sim\kappa\int|f'|^{2/3}\,(t^2/n)^{2/3}$, where
$(1+t)\log(1+t)-t=\frac23\log n$. So $t\sim\frac23\log n/\log\log n$, but this simpler form is too small by a factor of more than 2 in the loss at any realistic $n$
(Paper, [proof](../notes/count-optimism.md#7-perfect-cic-below-the-cube-root-width)).

**Perfect AIC can fail when two choices are nearly tied.** Its error matters when they have the same bias.

* One bin or two fitted bins, for $f=\frac12+x$ and $w=\frac1{10}$: perfect AIC and hindsight have the same limit $m$ for $n^{2/3}$ times the excess loss
  (Lean, [`perfect_cic`](../lean/HistogramAIC/Selection.lean)).
* A cut fixed at $\frac12$ or a fitted cut, for the same $f$. The fixed cut is best, so the fitted cut only adds noise. Perfect AIC still takes the fitted cut
  with a limiting probability of about 0.25, and pays about $0.45m$ (limits: Paper, [proof](../notes/count-optimism.md#what-perfect-cic-selects), numbers: Simulation).

**In practice** $O_k$ has to be estimated. The mean optimism of fits to small blocks can be estimated without bias from pairs of
independent blocks (Lean, [`paired_mean`](../lean/HistogramAIC/Pairs.lean)). For fixed $k$, rescaling by $(b/n)^{2/3}$ from blocks of size $b$ gives a consistent
correction (Paper, [proof](../notes/count-optimism.md#a-paired-estimator)).

**One score covers every minimum width** for least squares. Compare
the fitted histograms with a common cross-validated spline. The
[correction and proof](../notes/count-optimism.md#10-one-feasible-score-for-every-width)
give first-order attainment of hindsight for each nonuniform $H^1$
density (Paper, [AI report](../reviews/growing-count-cic-referee.md#attainment-and-inefficiency-at-0165689d)). This targets differences of realised
optimism. The threshold in section 8 of the note concerns unconditional
mean optimism.

**What does attaining hindsight buy?** If $w=o(n^{-1/3})$ under
part 2 of Theorem 3, even hindsight over the fitted counts loses by
a diverging factor to the equal grid with $\lfloor n^{1/3}\rfloor$
bins. At $w=n^{-3/2}$ both perfect CIC and the spline rule attain
hindsight and both lose a factor of order $n^{1/3}$ to that grid
(Paper, [AI reports](../reviews/growing-count-cic-referee.md#attainment-and-inefficiency-at-0165689d), [proof and example](../notes/count-optimism.md#11-perfect-correction-attainment-and-the-cost-of-fitting-first)).
The [definition and comparison bound](../notes/count-optimism.md#definition-and-a-sufficient-condition-for-cic-attainment)
separate exact mean correction from risk attainment.

**Without a pilot** one can keep the same counts and widths on a
training block of size $n-\lfloor n/\log n\rfloor$ and score against
the held-out observations. At very small widths charge the narrow bins
directly on the full sample. See [the rule and all-width proof](../notes/count-optimism.md#12-subsampling-with-a-correction-for-short-fitted-bins)
for positive nonconstant $C^1$ densities (Paper, unrefereed).

**One split suffices for growing counts** when $w\sim c n^{-1/3}$ (Paper, [rule and proof](../notes/one-sample-cic.md), refereed by an AI agent).
Let $f$ and the fits be as in part 1 of Theorem 3. Fit on each half with wider minimum bins and proportionally fewer bins. Score each fit on both halves and rescale the average gap.
Choosing among all the full-sample fits with this estimated correction matches hindsight to first order.
One can also [include equal bins](../notes/one-sample-cic.md#comparing-with-equal-bins) and attain the smaller of the two risk constants.
Round the wider minimum width so that a whole number of bins fits. The limit does not need this, but without it one split loses
1.38 instead of 1.21 (times $n^{-2/3}$) at $n=262144$ in the setting below (Simulation, [table](../notes/one-sample-cic.md#rounding-the-block-width)).

**Simulation.** The first-order theory is slow to set in. With $w=n^{-1/3}$,
$f=\frac12+x$ and cuts on a mesh of $w/4$,
[CIC calibrated by independent experiments](../notes/count-optimism.md#a-finite-sample-check)
loses 51 percent to hindsight at $n=512$, 13 percent at $n=32768$ and 2 percent at $n=884736$.
At the last sample size [one split](../notes/one-sample-cic.md#one-sample-simulation)
loses 12 percent and averaging seven splits loses 6 percent. Here equal grids with a
data-chosen count beat even hindsight over the irregular fits.

**An oracle that drops single cuts does better** (Paper). In the local model, from the fit at any price up to $\frac12\Lambda+b\log\Lambda$, $b<\frac32$, it gets the
constant of the best partition, because the cuts are dense there. Dropping them with a second sample brings the
logarithm back ([proof](../notes/drop-cuts.md)).

**Likelihood has a different answer** (Paper, [proof](../notes/likelihood-count.md), refereed by an AI agent).
For $f=\frac12+x$ perfect AIC matches hindsight in forward KL for
[all sufficiently small widths](../notes/likelihood-count.md#polynomial-widths-and-smaller), including $n^{-\beta}$ for large fixed $\beta$.
So here no condition like $n^2w\to\infty$ is needed. Fit by raw likelihood, within one unit of the best total log likelihood, and mix with uniform mass $\frac1n$ when scoring
both training and test data. The large reward for isolating observations then cancels from the centred criterion.
Without mixing every count above one has infinite expected forward KL.
At $w=\frac1{n^2}$ the [corrected scores](../notes/likelihood-count.md#the-corrected-scores-at-the-pair-scale)
follow the mean loss curve, but the comparison with hindsight is open there and at all widths between $n^{-\beta}$ and $n^{-2}$.

### 5. Fewer partitions

Here every bin costs the same. The rule minimises $-n\int\hat f^2+\lambda|D|$, or for likelihood
the score in the Setting. The least squares price in the Setting is different, since it is proportional to the height.
Both results are **Paper** ([proofs](../notes/allowed-bins.md), [refereed](../reviews/allowed-bins-referee.md) by an AI agent).

* **Similar neighbours.** Suppose every allowed partition has widths at least $a\log n/n$, and that the sum of
  $|\log(|I_{i+1}|/|I_i|)|$ over neighbouring bins is at most a constant times its number of bins. Suppose also
  that some allowed partition has $O(n^{1/3})$ bins, all of width $O(n^{-1/3})$. Then a large fixed $\lambda$ gives
  expected squared error $O(n^{-2/3})$ for every density $f\in H^1$. The same holds for likelihood, still with squared error as the loss, if $f$ is bounded away
  from zero and $a$ is large enough. An example is trees whose splits leave both parts at least a fixed fraction of
  the parent, if they may grow until every width is at most $n^{-1/3}$.
* **The least width is needed also for trees.** For halving with least squares, every fixed price fails for
  $f(x)=\frac12+x$ when $0<w=o(\log n/n)$. This holds for the price in the Setting too.

### 6. Usual penalties

For cuts at observations, $w=1/n$, which is outside Theorem 2. With $L\approx\frac43\log n$ as a formal
analogue, AIC has $q=0$ and BIC has $q=\frac34$, where $s^2+2/s\approx3.15$. The penalty of
Rozenholc, Mildenberger and Gather charges $L+O(\log L)$ at the margin, which has $q=1$. In the local model that
price is on the bad side of the window (Paper, [refereed](../reviews/logarithm-referee.md) by an AI agent).

For forward KL at $w=1/n$ the irregular RMG penalty with coefficient
one [attains the count oracle](../notes/likelihood-count.md#removing-the-count-cap)
for $f(x)=1/2+x$ on the known unit interval, using observation cuts
and exact optimisation over all counts (Computer-assisted, AI-refereed).
The squared-error comparison remains open. In the same likelihood
experiment, [the clipped linear pilot alone](../notes/likelihood-count.md#a-lower-bound-for-hindsight)
also attains count hindsight (**Lean**,
[`OracleCount.HistogramAIC.LikelihoodPilot.Search.pilot_attains`](../lean/HistogramAIC/LikelihoodAttainment.lean)).
The pilot [retains attainment with the RMG price divided by $\log n$](../notes/likelihood-count.md#trading-cuts-for-a-long-gap)
(**Lean**, [`OracleCount.HistogramAIC.LikelihoodPilot.Search.reduced_pilot_attains`](../lean/HistogramAIC/LikelihoodExchange.lean)).
Its [mean correction matches perfect optimism in relative error](../notes/likelihood-count.md#a-pilot-correction-with-a-smaller-rmg-penalty)
uniformly for $k\asymp(n/\log n)^{1/3}$ (**Lean**,
[`OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.perfect_equivalence`](../lean/HistogramAIC/LikelihoodSnap.lean)).
The [one-sample correction](../notes/likelihood-count.md#consistency-of-the-random-correction)
also concentrates uniformly relative to perfect optimism on this window
(**Lean**,
[`OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.cic_consistency`](../lean/HistogramAIC/LikelihoodCICConsistency.lean)).

At real sample sizes this says little (Simulation, [design and code](../sim/lscount/README.md)). The table gives $n^{2/3}$ times the squared error,
divided by $\int(f|f'|)^{2/3}$, at $n=10^3,10^4,10^5$.

| Rule | $\frac12+x$ | $0.9+10e^{-100x}$ |
|:--|:--|:--|
| Rozenholc, Mildenberger and Gather | 2.13, 2.52, 2.58 | 1.99, 2.43, 2.77 |
| BIC | 4.52, 5.38, 7.13 | 2.22, 2.31, 2.87 |
| Equal bins, rule of Birgé and Rozenholc | 1.02, 1.01, 0.94 | 5.63, 6.01, 5.57 |

So fitted bins lose clearly on a smooth density and win clearly on a sharp peak, at sample sizes up to $10^5$.

## Why

**Noise bins.** Loss is bias plus noise, $B+N$. The score of a fit is, up to a constant and a small term, $N-B$. So the
rule wants noise. For a fixed bin, $N$ is about $\chi^2_1$. There are about $n^{-1/3}/w$
separate places for a shortest bin in each interval of length $n^{-1/3}$, and the largest of that many
$\chi^2_1$ variables is about $L$.

**The jump.** A noise bin inside a long bin needs two new cuts. It gains $L$ and costs $2\lambda$, so it
does not pay when $\lambda>\frac12L$. Next to a cut that is there anyway, it needs only one more, and pays when $\lambda<L$. Two
touching noise bins gain only $L$ together. So just below $L$ every ordinary cut gets exactly one noise bin,
and just above $L$ none does.

**The constants.** An ordinary cut then costs $\mu L$ in the score, with $\mu=q$ for $q\ge1$ and $\mu=2q-1$ for $\frac12<q<1$. In local units the bins have
length $(6\mu L)^{1/3}$, and their bias is $\mu^{2/3}C$ on the scale $(L/n)^{2/3}$. For $q>1$ this is all.
Below 1 there is also noise $L$ for each cut, in total $2C\mu^{-1/3}$. With $s=\mu^{1/3}$ the sum is
$C(s^2+2/s)$, which tends to $3C$ as $q\uparrow1$.

**The window.** Near $L$ the number of noise bins is a rare event, and finer counts of
places and heights matter. They give $\frac53\log L$. Above the jump a higher price saves noise bins, in proportion to
$e^{-x/2}$, but makes the ordinary bins too long, at a rate $1/L$. Balancing the two adds $2\log L$, in total $\frac{11}3\log L$.

**Perfect AIC.** Its criterion is the expected loss of $\hat g_k$ plus the random error of the training score around its mean. The scores
average over many nearly independent stretches of $[0,1]$, so these errors are small compared with the loss, for all $k$ at once. An error only
matters if a rare sample gives one number a very good score. That is what happens at $w\approx n^{-2}$. The factor 4 for fixed $k$ comes from scaling: with noise of order
$\sqrt u$ and bias $u^2$ at distance $u$ from the best cut, the expected maximum of the score is $a^{-1/3}M$ when the bias is multiplied by $a$. So the
bias at the maximum is $\frac13M$. The training score gains $M$ and the true loss grows by $\frac13M$, in total $4\cdot\frac13M$.

**In Lean.** For Theorem 2, a bound for all bins at once shows that $N$ is at most $L$ for each
short bin and for each touching pair, up to a small error
([`Dense.uniform_rate`](../lean/Penalised/FastRate.lean), [`simultaneous_noise`](../lean/Penalised/FastGroup.lean)).
A convexity inequality bounds the bias from below by the number of long bins, and a deterministic partition attains it,
with noise bins added next to its cuts when $\lambda<L$ ([`Model.matching_shorts`](../lean/Penalised/FastMatchingShorts.lean)).
Comparing scores then forces both the bias and the counts to their limits. For Theorem 1, the score is
tilted by a small multiple of the loss, whose mean is the derivative of the optimal score. Long blocks share cuts with high
probability, so the score is a sum of nearly independent terms, and a coupling replaces the sample by Brownian motion.
Crude interval bounds handle the edges and zeros of $f$.

### Where the steps are in Lean

| Step | Files |
|:--|:--|
| Theorem 1: finite-sample bound, and a rate from both sides | [Rate](../lean/Penalised/Rate.lean), [Order](../lean/Penalised/Order.lean) |
| Theorem 1: the limit for Brownian motion exists and has a derivative at tilt 0 | [Tilt](../lean/Penalised/Tilt.lean), [BrownianPeak](../lean/Penalised/BrownianPeak.lean) |
| Theorem 1: blocks can share cuts at a small cost | [BoundaryInsert](../lean/Penalised/BoundaryInsert.lean), [BoundaryBlocks](../lean/Penalised/BoundaryBlocks.lean) |
| Theorem 1: from the sample to Brownian motion | [ClockLimit](../lean/Penalised/ClockLimit.lean), [SumCoupled](../lean/Penalised/SumCoupled.lean), [ErrorGrid](../lean/Penalised/ErrorGrid.lean) |
| Theorem 1: any interval where $f>0$, then all of $[0,1]$ | [GlueExpected](../lean/Penalised/GlueExpected.lean), [EdgeLimit](../lean/Penalised/EdgeLimit.lean) |
| Theorem 2: noise of single bins, touching pairs and all short bins | [FastShort](../lean/Penalised/FastShort.lean), [FastPair](../lean/Penalised/FastPair.lean), [FastRate](../lean/Penalised/FastRate.lean) |
| Theorem 2: long bins, the price term and the expansion of the score | [FastLong](../lean/Penalised/FastLong.lean), [FastPenalty](../lean/Penalised/FastPenalty.lean), [FastExpansion](../lean/Penalised/FastExpansion.lean) |
| Theorem 2: bias from below, and a partition that attains it | [FastProfile](../lean/Penalised/FastProfile.lean), [FastMatch](../lean/Penalised/FastMatch.lean) |
| Theorem 2: stability above $L$, and prices between $\frac12L$ and $L$ | [FastPrice](../lean/Penalised/FastPrice.lean), [FastSubMean](../lean/Penalised/FastSubMean.lean), [FastMoving](../lean/Penalised/FastMoving.lean) |
| Theorem 2: other powers $\gamma$, expectations and mixing | [FastTransfer](../lean/Penalised/FastTransfer.lean), [FastPowerMean](../lean/Penalised/FastPowerMean.lean), [FastSmoothKL](../lean/Penalised/FastSmoothKL.lean) |
| Theorem 2: prices up to $\frac12L$, and the bound for all prices | [FastEscape](../lean/Penalised/FastEscape.lean), [FastUniversal](../lean/Penalised/FastUniversal.lean), [FastOptimum](../lean/Penalised/FastOptimum.lean) |
| Section 3, sharp price and supporting estimates | [theorem](../lean/Penalised/FastSlopeSumOptimal.lean), [bins](../PENALISED-SHAPE-LEAN.md), [scan](../PENALISED-SCAN-LEAN.md), [outer fit](../PENALISED-OUTER-LEAN.md), [events](../PENALISED-EVENT-LEAN.md), [counts](../PENALISED-RAW-LEAN.md), [prices](../PENALISED-ENDPOINT-LEAN.md) |

## Open

* A proof that $K_*>r_*$ (section 1), to replace the statistical test. This would show that equal bins beat penalised best fits
  on every density where $f'^2/f$ is nearly constant.
* [The sharp price at positive stationary points](../notes/critical-optimum.md#positive-stationary-points).
* The total loss for $q>1$ in the sample model.
* For $f=\frac12+x$, at which fixed $c$ is the largest count globally best? See [the comparison](../notes/count-optimism.md#does-perfect-cic-take-the-largest-count).
* Perfect AIC for [smoothed likelihood](../notes/likelihood-count.md) for $w$ between $n^{-\beta}$ and $n^{-2}$, with $\beta$ large, and at $w=1/n$.
* Least width $1/n$ with a price per bin, or with likelihood. The counts are then not close to normal. For least squares with the best
  number of bins the answer is in section 4.

## Earlier work

Hjort (2007), *Model selection for cube root asymptotics*, has the name CIC and the likelihood version with fixed masses, according to
[an MSc thesis](https://github.com/JonasMoss/cuberoot) that treats four versions for a fixed number of bins.

*Taken from the older notes, which searched little and in part quote sources through a survey.*

That a penalty of order $D\log\frac nD$ is needed when all partitions into $D$ bins compete, and that $2D\log\frac nD$ should be about right, is known from
Birgé and Massart (2007), Durot, Lebarbier and Tocquet (2009) and Abramovich et al. (2006). The *slope heuristic* of Birgé and Massart takes twice the least price
at which the fit does not explode. Here that is $2\cdot\frac12L=L$, which is right to first order but on
the bad side of the jump. [Arlot's survey](https://arxiv.org/abs/1901.07277) covers the heuristic. Birgé and Rozenholc (2006) give the
rule for equal bins, and Rozenholc, Mildenberger and Gather (2010) the penalty for irregular ones, both in the
R package [`histogram`](https://cran.r-project.org/package=histogram). The shape in section 3 uses a limit theorem for the
largest increments of Brownian motion by [Kabluchko](https://arxiv.org/abs/1007.0312). Fixed prices for
dyadic trees go back to Donoho (1997).

The notes do not find the constant $C_\gamma$ or the factor 3 in the literature.
