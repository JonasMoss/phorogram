# Least width and price per bin

*Written by an AI agent. No human has read this. The literature check is not done, so nothing here is claimed to be new.*

## The answer

Fit a histogram by choosing the partition with the best score, least squares or
likelihood, among all partitions into bins of width at least $w$. Charge a price
$\lambda$ for each bin. How does the loss depend on $w$ and $\lambda$?

* **Width of order $n^{-1/3}$.** The loss is of the best order, $n^{-2/3}$, at any fixed
  price, even zero. The constant depends on the width and the price.
* **Smaller widths.** A raw fit finds bins that contain only noise. The loss is at least
  of order $(L/n)^{2/3}$ with $L=2\log(n^{-1/3}/w)$, so the rate $n^{-2/3}$ is lost, and no price
  fixed in advance avoids it. For $w=n^{-\beta}$ this is a power of $\log n$.
* **The price has to be about $L$.** Just above $L$ the loss has the least possible
  constant $C$. Just below, it is $3C$. At half of $L$ and lower it is of larger order.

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

* The best constant in Theorem 1 over $c$ and $\lambda$ is at least $K_*I$, with equality for some densities, such as $3x^2$. Its order is
  $I\,(\log\frac{eJ^{1/3}}I)^{2/3}$ (Paper, [proof](../notes/universal-heterogeneity.md)).
* So fitted bins win when $I/J^{1/3}$ is small, that is, when the steep part of $f$ holds little of the mass. If $K_*>r_*$, equal bins win when
  $I/J^{1/3}>r_*/K_*$, that is, when $f'^2/f$ is nearly constant. The density $\frac12+x$ has $I/J^{1/3}\approx0.99$.
* **Paper.** In the Brownian experiment
  [the minimum is attained](../notes/knot-noise.md#hindsight-over-all-widths-and-prices).
  Even choosing the width and price after seeing the true loss of
  every penalised fit gives the same limiting risk $K_*$. The proof
  uses a [stationary law for the cuts](../notes/knot-noise.md#the-original-fit-with-data-chosen-width-and-price)
  and [strict slack above the floor](../notes/noise-response.md#which-bins-can-attain-the-floor).
  The [derivative of the limiting fitting score](../notes/knot-noise.md#risk-from-the-width-and-price-derivatives)
  in the width is strictly negative. Its size enters the risk exactly
  and gives [necessary conditions at a minimum](../notes/knot-noise.md#a-test-at-a-possible-minimiser).
  The [curvature inequality](../notes/knot-noise.md#curvature-along-rays-of-prices)
  forces bias to exceed one third of risk at a minimum.
  An independent AI agent checked these proofs.
* **Computer-assisted.** The [dilation test](../notes/homogeneous-gap.md#price-and-width-exclusions)
  gives risk above $0.8255>r_*$ at every price for $\delta\le1.02$,
  at every width for $\lambda\ge1.48$, and in parts of the interior.
  At all settings the [uniform bound](../notes/homogeneous-gap.md#a-lower-bound-inside-the-unresolved-region)
  gives $K_*>0.587$, over $2.35$ times the constant for an oracle that
  places cuts by true loss. At price two the risk exceeds $0.884$.
  This [proves the equal-bin advantage](../notes/universal-heterogeneity.md#equal-bins-at-price-two)
  for $I/J^{1/3}\ge0.935$ when the price is at least two. For
  $f(x)=1/2+x$ the comparison holds at every price from $1.6$ on.
  At zero price the strict comparison with $r_*$ remains open for
  $1.17<\delta<2.539$. The [isotonic comparison](../notes/homogeneous-gap.md#isotonic-comparison-at-low-prices)
  gives risk above $0.828$ through $1.17$ at zero price and excludes
  floors through $1.16$ at prices up to $0.016$. At every price
  the [jump bound](../notes/bin-response.md#9-a-continuous-test-across-the-cuts)
  gives risk above $0.6509$ from $1.9$ and the
  [wide-bin proof](../notes/bin-response.md#8-averaging-on-the-jump-plateaux)
  gives $R>0.8256>r_*$ from $2.539$.
  By the [ordered-cut bound](../notes/homogeneous-gap.md#ordered-cuts-and-little-spare-length),
  at $d=1.9$ and price zero any risk at most $0.8255$ would require
  a limiting bin count per unit length in $(0.3647,0.97/1.9)$.
  A separate [noise bound at the selected count](../notes/knot-tilt.md#positive-excess-at-the-penalised-count)
  shows where choosing the bins by their fit increases the expected noise.
* **Lean.** The [independent refit](../notes/knot-noise.md#a-uniform-gap-for-independent-refitting)
  has a uniform strict gap, even for data-chosen prices and floors
  ([`Free.Refit.fresh_mean`](../lean/HaarRisk/KnotFresh.lean)).
  For the original fit, [`Free.exterior_mean`](../lean/HaarRisk/KnotExterior.lean)
  gives a [strict exterior risk bound](../notes/gap-analytic.md#1-a-pathwise-bound-from-adjacent-merges)
  using the same width penalty.
* **Paper.** A [comparison of the noise](../notes/knot-tilt.md#many-movable-knots-near-the-largest-count)
  covers counts close to the largest feasible count. An independent AI
  agent refereed this proof. At each prescribed count there is an
  [exact leading term for small slack](../notes/knot-tilt.md#exact-leading-term-at-each-fixed-count).
  For the free count the [switching identities](../notes/knot-stein.md#switching-between-unrestricted-partitions)
  show why conditioning on a single bridge can fail. The sign at
  general tuning remains open.
* **Lean.** For [prunings of a fixed tree](../notes/knot-stein.md#selection-from-a-fixed-tree)
  in Gaussian Haar coordinates, [`SplitTree.tree_oracle`](../lean/HaarRisk/KnotPruning.lean)
  bounds risk below by the best fixed cost among common refinements.
  On a straight line, [`SplitTree.tree_cubic`](../lean/HaarRisk/KnotPruning.lean)
  gives a [cubic lower bound](../notes/knot-stein.md#how-much-width-cost-must-remain)
  on the excess over $r_*$. The exponent is sharp even at a fixed count
  ([`midpoint_sharpness`](../lean/HaarRisk/KnotSandwich.lean)).
* **Lean.** On a single Brownian path the cubic bound survives
  [choosing among subexponentially many trees](../notes/knot-stein.md#choosing-a-tree-on-the-same-data)
  ([`Many.brownian_many`](../lean/HaarRisk/KnotBrownian.lean)).
  Even exponentially many preassigned trees
  [miss the unrestricted fitting score](../notes/knot-stein.md#why-preassigned-trees-miss-the-free-optimum)
  by at least a positive multiple of $L$ with high probability at
  fixed positive minimum width and nonnegative price
  ([`ListGap.tree_comparison`](../lean/HaarRisk/KnotListGap.lean)).
* **Simulation.** A [simultaneous statistical test](../notes/global-risk.md)
  gives $K_*\ge0.83>r_*$ at 99 percent confidence. The
  [simulated minimum](../sim/fixed_width/README.md) is above 1.
  The strict inequality for all widths and prices remains unproved.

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
* **Short-bin loss** (Lean). If $\lambda/L\to1$, the centered price
  $\lambda-L-\frac{11}3\log L$ converges to a fixed $s$ exactly when $L$ times the
  contribution to $R_n$ from widths at most $(L/n)^{1/3}/L^6$ tends to
  $e^{-s/2}\int_{\rm slopes} f^\gamma/(3\sqrt{2\pi})$
  ([`AttainedShort.profile`](../lean/Penalised/FastAttainedShort.lean),
  [proof](../notes/critical-geometry.md#expected-short-bin-loss)).
* **Interior short counts** (Lean).
  [SlopeSumOptimal.counts](../lean/Penalised/FastSlopeSumOptimal.lean)
  proves the [two interior count estimates](../notes/response-profile.md#two-tests-on-interior-short-counts)
  for both signs of tilt. They give the [long-bin risk comparison](../lean/Penalised/FastSlopeSumPriceProfile.lean)
  throughout the first-order optimal region.
* **Mixed-width geometry and scan comparison** (Lean).
  [SlopeSumRunKeep.prepare](../lean/Penalised/FastSlopeSumRunKeep.lean)
  proves [isolation and spacing](../notes/response-profile.md#geometry-with-both-short-and-long-bins).
  [SlopeSumOuterJoint.uniform](../lean/Penalised/FastSlopeSumOuterJoint.lean)
  gives the [coupled window comparison](../notes/rare-exterior.md#tilted-fits-on-an-interior-window).
* **All-long comparison** (Lean).
  [SlopeSumLongMean.estimate](../lean/Penalised/FastSlopeSumLongMean.lean)
  proves the [expected bound for both tilts](../notes/response-profile.md#count-tests-and-the-all-long-comparison).
* **Short-bin surcharge** (Lean).
  [SlopeSumTerminal.effective](../lean/Penalised/FastSlopeSumTerminal.lean)
  confines the [count tests to a logarithmic window](../notes/response-profile.md#fixed-cap-and-removal-of-short-bins).
* **Long loss on bins meeting flats** (Lean).
  [SlopeSumFlats.limit](../lean/Penalised/FastSlopeSumFlats.lean)
  proves [negligibility at price ratio one](../notes/response-profile.md#long-loss-meeting-flats),
  including crossings into slopes.
* **Clipping and tile boundaries** (Lean).
  [SlopeSumExterior.expected](../lean/Penalised/FastSlopeSumExterior.lean)
  controls the [missed loss on the slope union](../notes/response-profile.md#removing-slope-bins-from-the-missed-charge)
  even across adjacent slopes.
* **Local comparison with all bin widths** (Lean).
  [SlopeSumSupport.signed](../lean/Penalised/FastSlopeSumSupport.lean)
  bounds the [signed long loss](../notes/response-profile.md#local-comparison-with-all-bin-widths)
  with an explicit remainder only for negative tilt.
* **Regular tiles over all slopes** (Lean).
  [SlopeSumPressure.signed](../lean/Penalised/FastSlopeSumPressure.lean)
  gives the [one-sided expected pressure estimate](../notes/response-profile.md#expected-pressure-on-regular-tiles)
  with the uncapped realised loss. [SlopeSumInsertion.expected](../lean/Penalised/FastSlopeSumInsertion.lean)
  handles [prescribed cuts](../notes/response-profile.md#inserting-prescribed-cuts)
  for the original score and bounded per-bin marks.
* **Brownian pressure** (Lean). [WienerSlope.left_increment](../lean/Penalised/FastWienerSlope.lean)
  proves [condition (3)](../notes/response-profile.md#the-exact-obstruction)
  for the [continuous-cut pressure](../notes/response-dilation.md#the-compact-wiener-pool).
  The proof allows corners. [WienerPhysical.block](../lean/Penalised/FastWienerPhysical.lean)
  gives the corresponding [tilted block bounds](../notes/response-profile.md#tilted-brownian-blocks).
* **Finite Gaussian response** (Lean). The expected winning count per unit length
  has a uniformly vanishing log-noise derivative on the full dyadic grids.
  See [FlankTheorem.derivative](../lean/Penalised/FastFlankTheorem.lean)
  and the [hypotheses, rate and proof](../notes/response-tubes.md#finite-gaussian-score-bound).
* **Predicting the winning cuts** (Lean). In the finite Gaussian grid
  experiment, a pilot can cover the winning cuts with a vanishing fraction
  of the coarse cells. See the [assumptions and proof](../notes/response-tubes.md#prediction-for-coupled-gaussian-grids),
  [`CombTheorem.prediction`](../lean/Penalised/FastCombTheorem.lean)
  and [`CombCover.sparse`](../lean/Penalised/FastCombCover.lean).
  [FlankDyadic.unselected](../lean/Penalised/FastFlankDyadic.lean)
  constructs a [common rotation](../notes/response-tubes.md#dyadic-rotation)
  for which the change in total count after redrawing the unselected
  innovations tends to zero in mean square. No human has read these proofs.

### 4. An oracle for the number of bins

These results are for the **local model**: Brownian motion with slope one on $[0,T]$, bins of length at least $\delta$, $T\to\infty$ and
then $\delta\to0$. Here $\Lambda=2\log\frac1\delta$ has the role of $L$, and $\kappa=\frac1{2\sqrt[3]6}$.
Losses are per unit of length. For comparison, the best partition costs about $0.220$ and equal bins $0.825$.

* **A perfect number of bins does not help** (Paper, refereed by an AI agent). For each number of bins take the best
  least squares fit, and let an oracle choose the number. The loss is $\sim\kappa\Lambda^{2/3}$, the same as at a price
  just above critical ([proof](../notes/least-squares-count.md)).
* **An oracle that drops single cuts does help** (Paper). From the fit at any price up to $\frac12\Lambda+b\log\Lambda$, $b<\frac32$, it gets the
  constant of the best partition, because the cuts are dense there. Dropping them with a second sample brings the
  logarithm back ([proof](../notes/drop-cuts.md)).

### 5. Fewer partitions

* **Similar neighbours** (Paper). Suppose the widths are at least $a\log n/n$ and the sum of
  $|\log(|I_{i+1}|/|I_i|)|$ over neighbouring bins is at most a constant times the number of bins. If the family also has a partition into
  $O(n^{1/3})$ bins of width $O(n^{-1/3})$, a large fixed price gives $n^{-2/3}$ for
  bounded $f\in H^1$ ([proof](../notes/allowed-bins.md)). An example is trees whose splits have both parts at least a fixed fraction of
  the parent.
* **The least width is needed also for trees** (Paper). For halving with least squares, a fixed price and $w=o(\log n/n)$ fail for
  $f(x)=\frac12+x$ ([same note](../notes/allowed-bins.md)).

### 6. Usual penalties

For cuts at observations, $w=1/n$, which is outside Theorem 2. With $L\approx\frac43\log n$ as a formal
analogue, AIC has $q=0$ and BIC has $q=\frac34$, where $s^2+2/s\approx3.15$. The penalty of
Rozenholc, Mildenberger and Gather charges $L+O(\log L)$ at the margin, which has $q=1$. In the local model that
price is on the bad side of the window (Paper, [refereed](../reviews/logarithm-referee.md) by an AI agent).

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
* An oracle for the number of bins, for samples instead of the local model.
* Least width $1/n$. The counts are then not close to normal.

## Earlier work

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
