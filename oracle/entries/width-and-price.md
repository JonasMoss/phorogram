# Least width and price per bin

*Written by an AI agent. No human has read this. A [literature check](#earlier-work) is done. "Not found" there does not mean new.*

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
* **Choosing the number of bins instead** does not help at smaller widths, even with hindsight. See [section 4](#4-choosing-the-number-of-bins-aic-and-hindsight).

So a complexity penalty cannot replace a sensible least width. Equal bins with a good width have
the rate $n^{-2/3}$. The best histogram for the sample has it too, with a
smaller constant. The logarithm is what one pays for letting the data choose among
very many partitions by their fit.

![Loss against price: the constant jumps from 3C to C at the critical price.](width-and-price.svg)

*Limit of the scaled loss, divided by its least value $C$, at price $qL$ (Lean).*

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

**Theorem 1** (Lean, [`power_mise_limit`](../lean/WidthPower/Mean.lean)). *Let $f\in H^1[0,1]$ be any density,
zeros allowed. Fit with any power $\alpha\ge0$, so likelihood is included. Let $n^{1/3}w\to c>0$, with a fixed price
$\lambda\ge0$. In place of one unit allow a tolerance $\Delta_n\ge0$ with $w\Delta_n\to0$ if $\alpha\le1$ and
$\Delta_n=O(w^{\alpha-2})$ if $\alpha>1$. Then every fit with a measurable loss satisfies*
$$n^{2/3}\,\mathbb E\int(\hat f-f)^2\;\to\;\frac1c\int_0^1f\;\mathcal C\Bigl(c^{3/2}\frac{f'}{\sqrt f},\lambda\Bigr),$$
*where $\mathcal C(\theta,\lambda)$ is the loss per unit of length of the same rule for Brownian motion with slope
$\theta$ and least width 1.*

A finite-sample bound with the same rate is in [`h1_mise_bound`](../lean/Penalised/Rate.lean)
(Lean). The function $\mathcal C$ has no closed form. The fitting power does not enter the limit.

One unit, or any other fixed tolerance, is allowed for $\alpha\le2$. The Lean theorem for a rule that
sees only the sample is [`powerEstimator_mise_limit`](../lean/WidthPower/Mean.lean) (tolerance one unit), and
[`estimator_mise_limit`](../lean/Penalised/EdgeLimit.lean) for $\alpha=1$ (any fixed tolerance). For $\alpha>2$ one unit is too much
(Lean, [`one_unit_fails`](../lean/NearZero/HighPower.lean)): for the density $(m+1)x^m$ with an integer $m\ge1/(\alpha-2)$, at every such width and price, some fits within
one unit of the best score have $n^{2/3}\,\mathbb E\int(\hat f-f)^2\to\infty$. For $\alpha=3$ this covers $f=2x$. These fits merge all bins
in a short interval at zero, where the score hardly changes ([proof](../notes/h1-fixed-width.md#6-why-optimisation-accuracy-enters-for-high-powers)).

**When do equal bins win?** The best equal bins have the limit $r_*J^{1/3}$, where
$$r_*=\frac3{2\sqrt[3]6}\approx0.8255,\qquad J=\int_0^1f'^2,\qquad I=\int_0^1(f|f'|)^{2/3}\le J^{1/3}.$$
There is equality exactly when $f'^2/f$ is constant (Lean, [`equal_best_iff`](../lean/FixedPlaces/Main.lean)). Let $K_*$ be the least loss per unit of length, over all widths and prices, of the penalised fit to
Brownian motion with slope 1.

**What is proved.** The best constant in Theorem 1 over $c$ and $\lambda$ is at least $K_*I$ (Lean, [`miseConstant_ge`](../lean/Penalised/Homogeneous.lean)), with equality if $f>0$ on $(0,1]$ and
$|f'|/\sqrt f$ is a positive constant there, as for $3x^2$ (Lean, [`bestMise_eq`](../lean/Penalised/Homogeneous.lean),
[`square_best`](../lean/Penalised/Homogeneous.lean)). In Lean $K_*$ is the least value of $\mathcal C(\delta^{3/2},\lambda)/\delta$. That this is
the loss for slope 1 and least width $\delta$ is Brownian scaling (Lean, [`width_loss`](../lean/SmallClaims/WidthLoss.lean), in the mean over long intervals and for all near best fits). Also $K_*\ge C>0$, where $C$ is the constant of the
[oracle](oracle-loss.md) (Lean, [`sharp_le_bestUnitRisk`](../lean/Penalised/HomogeneousFloor.lean)). The order of the best constant is $I\,(\log\frac{eJ^{1/3}}I)^{2/3}$
for every nonconstant $f\in H^1$, zeros allowed, with absolute constants on both sides (Lean, [`bestMise_order`](../lean/WidthLog/Order.lean)). A price
of order $\log\frac{eJ^{1/3}}I$ at $c=\sqrt{I/J}$ attains it ([`order_upper`](../lean/WidthLog/Order.lean)). So fitted bins win when $I/J^{1/3}$ is small, that is, when the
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

**The minimum itself.** Some width and price attain $K_*$
(**Lean**, [`best_attained`](../lean/BestWidth/Attained.lean)), because the loss is
[continuous](../lean/BestWidth/Continuous.lean) and large at extreme widths and prices. So for
$f=3x^2$ the penalised rule reaches its best limiting risk at some width $cn^{-1/3}$ and price
(**Lean**, [`square_attained`](../lean/BestWidth/Density.lean)).

Let $P(d,\lambda)$ be the best mean score per unit of length at slope one, least width $d$ and price $\lambda$.
Let $R$ be the loss and $\mu$ the limiting mean number of bins per unit of length.

*For $d>0$ and $\lambda\ge0$, $P$ has a derivative in the width, continuous in $(d,\lambda)$ down to price zero, and*
$$2d\,\partial_dP=P-3R+3\lambda\mu.$$
*For $\lambda>0$ also $\partial_\lambda P=-\mu$, which is continuous in $(d,\lambda)$, and every choice of exact fits
has $\mu$ bins per unit of length on average in the limit.* **Lean**
([`width_deriv`](../lean/BestWidth/WidthDeriv.lean), [`width_deriv_continuous`](../lean/BestWidth/WidthDeriv.lean),
[`price_deriv`](../lean/BestWidth/WidthDeriv.lean), [`binRate_continuous`](../lean/BestWidth/WidthDeriv.lean), [`binRate_limit`](../lean/BestWidth/WidthDeriv.lean)).
The idea: on a bounded interval all exact fits at a positive price have the same fitted heights, so the same number of bins.
That number is the price derivative there. Cuts forced by large peaks separate the two ends of a long interval, uniformly in the
price, so the derivative survives the limit. Brownian scaling gives the loss as the derivative of $P$ along
one curve in $(d,\lambda)$ ([`risk_curve`](../lean/BestWidth/Identity.lean)), and the price derivative turns it into the one in the
width ([proof](../notes/knot-noise.md#risk-from-the-width-and-price-derivatives)).

**Two strict inequalities** (**Lean**). At every width and price some $c>0$ has
$P(d,\lambda)-P((1+h)d,\lambda)\ge ch$ for all small $h>0$ ([`width_gain`](../lean/BestWidth/WidthStrict.lean)). So the width
derivative is strictly negative ([`width_deriv_neg`](../lean/BestWidth/WidthStrict.lean)), and
$P+3\lambda\mu<3R$ ([`score_lt_risk`](../lean/BestWidth/WidthDeriv.lean)). At a best width and price the bias is strictly
more than one third of the loss ([`bias_strict`](../lean/BestWidth/BiasStrict.lean)).
The idea for both: with positive probability a block of the path holds two sharp peaks that every best fit must cut, and
a shape between them that gains from the change of width or slope ([proofs](../notes/knot-noise.md#strict-response-to-the-floor-and-the-price)).

**Hindsight does not help** (**Lean**, [`hindsight_limit`](../lean/BestWidth/HindsightMain.lean)).
*On a path of length $L$ at slope one, take the least loss per unit of length over all widths in $(0,L]$, all prices
$\lambda\ge0$ and all partitions within $s_L$ of the best score at that width and price. If $s_L\ge0$ and $s_L=o(L)$, it converges to
$K_*$ in $L^1$.* So choosing the width and price after seeing the true loss of every penalised fit gives the same limit as one
fixed pair. The idea: on each path, best scores at two nearby pairs and two tilts bound the loss of every
fit between them from below. Finitely many such pairs cover all widths and prices with a small loss
([proof](../notes/knot-noise.md#hindsight-over-all-widths-and-prices)).

The rest is **Paper**, checked by an independent AI agent. No human has read this.
The number of bins and the loss have [derivatives of every order in the width](../notes/knot-noise.md#smoothness-in-the-floor). This gives
[necessary conditions at a minimum](../notes/knot-noise.md#a-test-at-a-possible-minimiser). The one condition in Lean is
$P+3\lambda\mu<3K_*$.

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

**With flat pieces** (Lean, [`price_jump_pieces`](../lean/Penalised/FastFlatExample.lean)). Theorem 2 also holds for every $f\in H^1[0,1]$
that is bounded away from zero and has finitely many pieces, each flat or $C^{1,\eta}$ with $|f'|$ bounded away from zero. At least one piece must have a slope.
Flat pieces add nothing to $C_\gamma$. [`flat_jump`](../lean/Penalised/FastFlatExample.lean) (Lean) is the case
$f=\frac34$ on $[0,\frac12]$ and $f(x)=2x-\frac14$ on $[\frac12,1]$, with the same width, loss and prices as `linear_jump`. It has no hypotheses left.

For all densities in `Model`, which includes both classes above (Lean):

* The number of bins, divided by $(n/L)^{1/3}$, tends to $6^{-1/3}\int(f'^2/f)^{1/3}$ just above $L$
  ([`Model.bin_count`](../lean/Penalised/FastTransfer.lean)).
* The bound from below is the best possible, and is attained at the explicit price $(1+\sqrt{e_n})L$, where $e_n$ is
  the sum of roots in Theorem 2 ([`Model.sharp_floor`](../lean/Penalised/FastOptimum.lean),
  [`Model.sqrt_attains`](../lean/Penalised/FastOptimum.lean)).
* At any price with $\limsup\lambda/L\le\frac12$ the scaled loss tends to infinity
  ([`Model.expected_escape`](../lean/Penalised/FastUniversal.lean)). This does not mean that the histogram is inconsistent.
* If $\lambda/L\to q\ge1$, the bias part tends to $q^{2/3}C_\gamma$ ([`Model.bias_fixed`](../lean/Penalised/FastOptimal.lean)).
  For $q>1$ this is the limit of $R_n(\lambda)$ itself, since the noise is of smaller order (Lean, [`price_above`](../lean/PriceSides/AboveMain.lean),
  with flat pieces [`price_above_pieces`](../lean/PriceSides/AboveMain.lean)). For $f(x)=\frac12+x$, $w=n^{-1/2}$ and squared error,
  the price $8L$ costs $4C_1$ ([`linear_above`](../lean/PriceSides/AboveMain.lean), no hypotheses left). No human has read this proof.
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
* **Below the jump** (Lean, [`price_below_pieces`](../lean/PriceSides/BelowMain.lean), for positive $f\in C^2$ with $f'\ne0$
  [`price_below`](../lean/PriceSides/BelowMain.lean)). The limit is $3C_\gamma$ if $\lambda-B\to-\infty$
  and $\lambda/L\to1$, including $\lambda=L$. The Lean theorems are for a fixed choice of the fit with heights mixed as above.
  [`below_full`](../lean/PriceSides/BelowMass.lean) (Lean) is the same for every observable family of near-maximisers, with mixing only at $\gamma=0$.
  Every cut between long bins on a slope gets one short bin. The proof is not
  the one in the notes ([in short](../notes/critical-tight.md#the-lower-side-in-lean)). No human has read it.
* **In probability, with the number of bins** (Lean, [`abs_below`](../lean/PriceSides/InProb.lean),
  [`abs_above`](../lean/PriceSides/InProb.lean)). Let $\lambda/L\to1$ and $d=(n/L)^{1/3}$. If $\lambda-B\to-\infty$, the number of bins divided by $d$
  tends to $4C_0$ and $d^2$ times the realised loss to $3C_\gamma$. If $\lambda-B\to+\infty$, the limits are $2C_0$ and $C_\gamma$.
  Both hold in mean absolute error, so in probability, for every observable family of near-maximisers, with mixing only at $\gamma=0$.
  [`below_prob`](../lean/PriceSides/InProbMain.lean) and [`above_prob`](../lean/PriceSides/InProbMain.lean) are the short statements for positive $f\in C^2$ with $f'\ne0$.
  For $f(x)=\frac12+x$, $w=n^{-1/2}$ and least squares, the price $L$ gives twice as many bins as $L+2\log L$ and three times its loss
  ([`linear_prob`](../lean/PriceSides/InProbMain.lean), no hypotheses left). No human has read this proof ([in short](../notes/critical-tight.md#the-lower-side-in-lean)).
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
* **Why the positive floor matters** (Lean, [`stated_price_fails`](../lean/NearZero/Price.lean)).
  The stated price fails for $f(x)=2x$. Take $w=n^{-1/2}$, least-squares fitting and the mixed KL loss.
  For every constant $s$ there is a family of fits within one unit of the best score, one fit for each price, such that
  the scaled expected loss at $L+\frac{11}3\log L+s$ exceeds its infimum over the prices by more than any multiple of $1/L$.
  The same holds for every price sequence between $0$ and a multiple of $\log n$
  ([`price_fails`](../lean/NearZero/Price.lean)). The reason is that near zero one can merge two bins of length about
  $\frac12n^{-1/3}L^{-1/12}$ at almost no cost in score, and this changes the loss by much more than $1/L$.
  No human has read this proof. For [other polynomial densities and powers](../notes/critical-optimum.md#counterexample-for-polynomial-densities)
  the claim is Paper. One AI agent checked that proof for $2x$ only and found no error.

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

Instead of a price one can choose the number of bins $k$, taking the best fit for each $k$. This has an entry of its own,
[Choosing the number of fitted bins with a corrected AIC](bin-number.md). In short, for least squares (Paper, AI-refereed, except where marked):

* AIC corrects the score as if the cuts were fixed in advance. That is the price $\lambda=2$ above, and too little for fitted cuts.
* With the exact expected gap between test and training score as correction, AIC [does as well as hindsight over $k$](bin-number.md#2-when-does-the-perfect-correction-match-hindsight)
  to first order, if $w\to0$ and $n^2w\to\infty$ (Lean if also $\liminf n^{1/3}w>0$). [One sample can replace the exact correction](bin-number.md#3-can-one-sample-estimate-the-correction).
* If $w$ is much smaller than $n^{-1/3}$, [hindsight over $k$ itself](bin-number.md#5-when-is-hindsight-itself-poor) loses to equal bins by a diverging factor.

**A number is a price.** The best fit at an ordinary price $p$ per bin is also the best fit for its own number of bins. Conversely, in the limit every
number below the largest possible one has a price, which is negative for numbers above the one that the best fit without a price has.
Let $n^{1/3}w\to c>0$ and $kw\to z\in(0,1]$, let the scores be within $o(\frac1{nw})$ of the best, let $f$ be positive, $C^1$ and not constant, and let $\ell(p)$ be the limit of the least score plus price, called $h$ in
[the proof](../notes/count-optimism.md#the-count-curve). A price for $z$ is any real $p$ that maximises $\ell(p)-pz$. With such a $p$, the expected squared error of the best fit with $k$ bins, times $n^{2/3}$, tends to
$$\frac1c\int_0^1f\;\mathcal C\Bigl(c^{3/2}\frac{f'}{\sqrt f},\frac pf\Bigr)$$
(Lean, [`number_is_price`](../lean/NumberPrice/Main.lean)). This is Theorem 1 with the price $p/f(x)$ in place of $\lambda$, and with $\mathcal C$ extended to negative prices.
For $p\ne0$ the best fit at the price $p$ has the same limit, and its number of bins times $w$ tends to $\ell'(p)$ in probability (Lean, [`price_is_number`](../lean/NumberPrice/Main.lean)). At $z=1$ a finite price need not exist, but the loss still has a limit
(Lean, [`number_top`](../lean/NumberPrice/Main.lean)). For every $z\in(0,1)$ some $p$ maximises $\ell(p)-pz$, with $\ell$ given by its formula in the proof ([`Profile.support`](../lean/CountCurve/CurveEnds.lean)), and $\mathcal C$ is the derivative of the optimal score at
prices of both signs ([`brownian_deriv_signed`](../lean/Penalised/BrownianPeak.lean)).

**In the local model** (Brownian motion with slope one, bins of length at least $\delta$) the best number, chosen with the truth known, has loss $\sim\kappa\Lambda^{2/3}$ per unit of length, with
$\Lambda=2\log\frac1\delta$ and $\kappa=\frac1{2\sqrt[3]6}$. Precisely, for every $\varepsilon>0$, all small $\delta$ and then all large lengths, the ratio of the loss per unit of length to $\Lambda^{2/3}$ is within
$\varepsilon$ of $\kappa$ with probability at least $1-\varepsilon$ (Lean, [`best_count`](../lean/BestCount/Main.lean), [idea](../notes/least-squares-count.md)). That is the loss just above the critical price. An oracle that
drops single cuts does better: from the exact fit at any price up to $\frac12\Lambda+b\log\Lambda$, $b<\frac32$, it gets the constant of the best partition, because the cuts are dense there. Precisely, the
least loss per unit of length after dropping tends to that constant, in the mean and in probability, as first the length grows and then $\delta\to0$ (Lean, [`drop_cuts`](../lean/DropCuts/Main.lean),
[`drop_cuts_prob`](../lean/DropCuts/Main.lean), [idea](../notes/drop-cuts.md)).
Dropping them with a second sample brings the logarithm back. Fit the first sample at the price $\lambda=\rho\Lambda$ with $0\le\rho<\frac12$, and for each $m$ take the $m$ bins from these cuts that fit the second sample best. With
probability at least $1-\varepsilon$, for small $\delta$ and then large lengths, the loss per unit of length is at least $\frac1{40}\bigl((\frac12-\rho)\Lambda\bigr)^{2/3}$ for every $m$ at once (Lean, [`second_sample_ratio`](../lean/SecondSample/Main.lean)).
For $\lambda\le\frac12\Lambda+b\log\Lambda$ with $b<\frac32$ it still exceeds every fixed bound (Lean, [`second_sample_unbounded`](../lean/SecondSample/Main.lean)).
The first sample leaves so many cuts that some pair of them has much new noise between it, near almost every place. The best fit takes these pairs. The exact constant is $\kappa|2\rho-1|^{2/3}$ for $0\le\rho\le1$ (Paper, checked by a second AI agent, [Theorem 2](../notes/drop-cuts.md#1-statements)).

### 5. Fewer partitions

Here every bin costs the same. The rule minimises $-n\int\hat f^2+\lambda|D|$, or for likelihood
the score in the Setting. The least squares price in the Setting is different, since it is proportional to the height.
Both results are **Lean**. The [note](../notes/allowed-bins.md) has the proofs on paper, [refereed](../reviews/allowed-bins-referee.md) by an AI agent.

* **Similar neighbours** (Lean, [`price_rate`](../lean/AllowedBins/Main.lean)). Suppose every allowed partition has widths at least $a\log n/n$, and that the sum of
  $|\log(|I_{i+1}|/|I_i|)|$ over neighbouring bins is at most a constant times its number of bins. Suppose also
  that some allowed partition has $O(n^{1/3})$ bins, all of width $O(n^{-1/3})$. Then a large fixed $\lambda$ gives
  expected squared error $O(n^{-2/3})$ for every density $f\in H^1$. The same holds for likelihood, still with squared error as the loss, if $f$ is bounded away
  from zero. The allowed partitions may depend on the sample. The loss and the number of bins of the chosen partition must be measurable. An example (Lean, [`balanced_rate`](../lean/AllowedBins/Menus.lean)) is trees whose splits leave both parts at least a fixed fraction of
  the parent, if they may grow until every width is at most $n^{-1/3}$.
* **The least width is needed also for trees** (Lean, [`sparse_mean`](../lean/AllowedBins/SparseMain.lean)). Let $f\in H^1$ be bounded away from zero, for example $f(x)=\frac12+x$. For trees whose splits leave both parts at least a fixed
  fraction of the parent, for example halving, least squares fails at every fixed price when $w=o(\log n/n)$. The mean loss is then at least $n^{-\delta}$ for every $\delta>0$ and all large $n$. This holds for the price in the Setting too.

### 6. Usual penalties

For cuts at observations, $w=1/n$, which is outside Theorem 2. With $L\approx\frac43\log n$ as a formal
analogue, AIC has $q=0$ and BIC has $q=\frac34$, where $s^2+2/s\approx3.15$. The penalty of
Rozenholc, Mildenberger and Gather charges $L+O(\log L)$ at the margin, which has $q=1$. For fast widths that price is on the bad side of the window
(Lean, [`rmg_below`](../lean/PriceSides/BelowMain.lean)): let $f\in C^2$ be positive with $f'\ne0$ and $nw/(\log n)^3\to\infty$.
Then for every constant $c>0$ the price $2\log(l/w)+2=L+\frac23\log L+O(1)$ with $l=c(L/n)^{1/3}$, the order of a good bin length, costs $3C_\gamma$ in the limit.
[`linear_rmg`](../lean/PriceSides/BelowMain.lean) (Lean) is the case $f(x)=\frac12+x$, $w=n^{-1/2}$ with squared error, and has no hypotheses left.
No human has read this proof. The same holds in the local model
(Paper, [refereed](../reviews/logarithm-referee.md) by an AI agent). For $w=1/n$ itself it is open.

That comparison is for squared error. For forward KL at $w=1/n$ and $f(x)=\frac12+x$, the same penalty matches the best number of bins
(Computer-assisted, AI-refereed), as does a rule that corrects the score with a fitted line (Lean). See [likelihood](bin-number.md#4-likelihood) in the entry on the number of bins.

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
Comparing scores then forces both the bias and the counts to their limits. Above $L$, a short bin at price $qL$ loses at least $(q-1)L$,
so the comparison also bounds the noise. The mean needs a bound for the loss that can be integrated. A fit at a higher price is nearly best
at the price $L$, up to a multiple of the size of one fixed good partition, so the bound at the price $L$ is enough. For Theorem 1, the score is
tilted by a small multiple of the loss, whose mean is the derivative of the optimal score. Long blocks share cuts with high
probability, so the score is a sum of nearly independent terms, and a coupling replaces the sample by Brownian motion.
Crude interval bounds handle the edges and zeros of $f$. Other fitting powers are compared with least squares.
Where $f$ is nearly constant, the score with power $\alpha$ is nearly $f^{\alpha-1}$ times the least squares score, price included.
So on a fine mesh the bins of a fit with power $\alpha$ can replace those of a least squares fit at a small cost in score,
and the limit for least squares applies to them.

### Where the steps are in Lean

| Step | Files |
|:--|:--|
| Theorem 1: finite-sample bound, and a rate from both sides | [Rate](../lean/Penalised/Rate.lean), [Order](../lean/Penalised/Order.lean) |
| Theorem 1: the limit for Brownian motion exists and has a derivative at tilt 0 | [Tilt](../lean/Penalised/Tilt.lean), [BrownianPeak](../lean/Penalised/BrownianPeak.lean) |
| Theorem 1: blocks can share cuts at a small cost | [BoundaryInsert](../lean/Penalised/BoundaryInsert.lean), [BoundaryBlocks](../lean/Penalised/BoundaryBlocks.lean) |
| Theorem 1: from the sample to Brownian motion | [ClockLimit](../lean/Penalised/ClockLimit.lean), [SumCoupled](../lean/Penalised/SumCoupled.lean), [ErrorGrid](../lean/Penalised/ErrorGrid.lean) |
| Theorem 1: any interval where $f>0$, then all of $[0,1]$ | [GlueExpected](../lean/Penalised/GlueExpected.lean), [EdgeLimit](../lean/Penalised/EdgeLimit.lean) |
| Theorem 1: other fitting powers, by exchange with least squares, zeros of $f$, and the mean | [Splice](../lean/WidthPower/Splice.lean), [Good](../lean/WidthPower/Good.lean), [LowZone](../lean/WidthPower/LowZone.lean), [Mean](../lean/WidthPower/Mean.lean) |
| Theorem 2: noise of single bins, touching pairs and all short bins | [FastShort](../lean/Penalised/FastShort.lean), [FastPair](../lean/Penalised/FastPair.lean), [FastRate](../lean/Penalised/FastRate.lean) |
| Section 1, order of the best constant | [bounds for all tilings](../lean/WidthLog/Bounds.lean), [score, price and loss](../lean/WidthLog/Key.lean), [cost of price and noise](../lean/WidthLog/Profile.lean), [theorem](../lean/WidthLog/Order.lean) |
| Theorem 2: long bins, the price term and the expansion of the score | [FastLong](../lean/Penalised/FastLong.lean), [FastPenalty](../lean/Penalised/FastPenalty.lean), [FastExpansion](../lean/Penalised/FastExpansion.lean) |
| Theorem 2: bias from below, and a partition that attains it | [FastProfile](../lean/Penalised/FastProfile.lean), [FastMatch](../lean/Penalised/FastMatch.lean) |
| Theorem 2: stability above $L$, and prices between $\frac12L$ and $L$ | [FastPrice](../lean/Penalised/FastPrice.lean), [FastSubMean](../lean/Penalised/FastSubMean.lean), [FastMoving](../lean/Penalised/FastMoving.lean) |
| Section 3, below the jump | [a short bin is found with probability tending to 1](../lean/PriceSides/BelowScan.lean), [selection](../lean/PriceSides/BelowSelect.lean), [tiles](../lean/PriceSides/BelowTile.lean), [one slope](../lean/PriceSides/BelowLaw.lean), [short bins start at long ones](../lean/PriceSides/BelowOwn.lean), [all pieces](../lean/PriceSides/BelowMass.lean), [theorem](../lean/PriceSides/BelowMain.lean) |
| Section 2, prices $qL$ with $q>1$ | [limit in probability](../lean/PriceSides/Above.lean), [mean](../lean/PriceSides/AboveMean.lean), [theorem](../lean/PriceSides/AboveMain.lean), [local model](../lean/PriceSides/AboveLocal.lean) |
| Theorem 2: other powers $\gamma$, expectations and mixing | [FastTransfer](../lean/Penalised/FastTransfer.lean), [FastPowerMean](../lean/Penalised/FastPowerMean.lean), [FastSmoothKL](../lean/Penalised/FastSmoothKL.lean) |
| Theorem 2: prices up to $\frac12L$, and the bound for all prices | [FastEscape](../lean/Penalised/FastEscape.lean), [FastUniversal](../lean/Penalised/FastUniversal.lean), [FastOptimum](../lean/Penalised/FastOptimum.lean) |
| Section 3, sharp price and supporting estimates | [theorem](../lean/Penalised/FastSlopeSumOptimal.lean), [bins](../PENALISED-SHAPE-LEAN.md), [scan](../PENALISED-SCAN-LEAN.md), [outer fit](../PENALISED-OUTER-LEAN.md), [events](../PENALISED-EVENT-LEAN.md), [counts](../PENALISED-RAW-LEAN.md), [prices](../PENALISED-ENDPOINT-LEAN.md) |

## Open

* A proof that $K_*>r_*$ (section 1), to replace the statistical test. This would show that equal bins beat penalised best fits
  on every density where $f'^2/f$ is nearly constant.
* [The sharp price at positive stationary points](../notes/critical-optimum.md#positive-stationary-points).
* Least width $1/n$ with a price per bin, or with likelihood. The counts are then not close to normal. For least squares with the best
  number of bins see [the table there](bin-number.md#5-when-is-hindsight-itself-poor).

## Earlier work

*From the older notes and a [literature check](../../literature/bins-and-penalties.md#all-partitions-with-a-price-per-bin) by an AI agent.*

**The lower price $\frac12L$ is known for regression.** Take all partitions of a grid, Gaussian noise and any signal. [Sorba (2017)](https://theses.hal.science/tel-01515957), Proposition 8.7, p. 54, proves that the loss is too large if the price of $l$ bins on a grid of $N$ cells is below $\rho\cdot2\log\frac Nl$ each, for some $\rho<\frac12$.
His reason is the one here: to isolate a noise bin takes two new cuts (p. 50). He leaves the prices between $\frac12L$ and $L$ open. Theorem 2 describes them.

**The price $L$** is known for another problem. For choosing among all subsets of $N$ variables, [Birgé and Massart (2007)](https://doi.org/10.1007/s00440-006-0011-8), Proposition 2 and (34), pp. 45–47, find the borderline penalty $D(1+2\log\frac ND)$: below it the loss can be of larger order.
With $N=1/w$ and $D=n^{1/3}$ that is a price $L$. For partitions they show only that a price of this order suffices. Lebarbier found the price $2\log\frac nD+5$ in [simulations](https://inria.hal.science/inria-00071847), p. 9.

**The slope heuristic** of Birgé and Massart takes twice the least price at which the fit does not explode. For few models it is a theorem (2007, Proposition 1 and Corollary 1). Here it gives $2\cdot\frac12L=L$, which is right to first order but on
the bad side of the jump. Their general formula for the least penalty would give $L$, and so advise $2L$. [Arlot's survey](https://arxiv.org/abs/1901.07277) covers the heuristic. For change points it conjectures (p. 70) that the best price is between one and two times the price where the number of pieces jumps, and calls a sharp result open. Our result does not settle this: our lower price is where the loss diverges, and we assume a least width.

**Rules in use.** Birgé and Rozenholc (2006) give the
rule for equal bins, and Rozenholc, Mildenberger and Gather (2010) the penalty for irregular ones, both in the
R package [`histogram`](https://cran.r-project.org/package=histogram). The shape in section 3 uses a limit theorem for the
largest increments of Brownian motion by [Kabluchko](https://arxiv.org/abs/1007.0312). Fixed prices for
dyadic trees go back to Donoho (1997).

We did not find the constant $C_\gamma$ or the factor 3 in the literature.
