# Plan for the next five tasks

Notation: $T=n^{1/3}$, $f\in H^1[0,1]$ is a density that is not uniform, $L_*$ is the least loss of a histogram of the sample and $L_K$ the least loss with at most $K$ bins. $I=\int|f'|^{2/3}$, $J=\int f^{1/3}|f'|^{2/3}$. A *menu* is a set of allowed knots that is fixed before the sample is seen. Nothing here is in Lean unless a Lean name is given.

| Order | Task | Paper | Lean | Can start |
|---|---|---|---|---|
| 1 | A. Few knots: commitment is free | proof below | **done** (`few_knots` in [FewKnots](../lean/FewKnots.lean)) | |
| 2 | B. The cross-validated spline, almost surely | [yes](../lean/SplineSure/Plan.md) | **done** (`cvSpline_close_ae`, `data_driven_ae` in [SplineSure](../lean/SplineSure.lean)) | |
| 3 | C. The best menu from the same sample | [yes](score-knots.md), refereed by a second agent | **done**, [SampleMenu](../lean/SampleMenu.lean) | |
| 4 | D. Number of bins within a tolerance | [written](tolerance-general.md), [refereed](../reviews/tolerance-general-referee.md) by a second agent | **done**: $\tau=\delta n^{-2/3}$ (`needed_sure`, `needL_order`), $\tau\ll n^{-2/3}$ (`needed_small`, `needed_small_order` in [Tolerance](../lean/Tolerance.lean)). In the upper bound the constant depends on the probability | |
| 5 | E. No uniformity over balls | [written](uniformity.md), [refereed](../reviews/uniformity-referee.md) by a second agent | part 2 **done** (`uniform_compact`, `uniform_holder` in [Uniform](../lean/Uniform.lean)). For Lipschitz classes **done** (`no_uniform_lipschitz` in [NoUniform](../lean/NoUniform.lean)). Balls around a given density are on paper only | |

## A. Few knots: commitment is free

*Verified in Lean.* `few_knots` takes the best menu of $K$ cells for each $n$, not only menus given by a density. The Lean proof of the lower bound uses Fatou's lemma in place of steps 1 to 3 below. A second agent read the proof below. One step was too short: the scaled cell lengths of a menu converge to $1/\rho$ only almost everywhere, and the limit of the bias follows by dominated convergence, since they are at most $1/c$ for $\rho\ge c$.

**Theorem A.** Let $K_n\to\infty$ and $K_n/T\to0$. Then $K_n^2L_{K_n}\to I^3/12$ in the mean and in probability. For the menu with $K_n$ cells and a density $\rho$ that is bounded below, $K_n^2L\to\frac1{12}\int f'^2/\rho^2$. The infimum over $\rho$ is $I^3/12$, with $\rho\propto|f'|^{2/3}$. So with few knots, knots chosen after seeing the sample are no better to first order than knots fixed before.

*Proof.* Let $A_K$ be the least $\int(f-H)^2$ over all step functions $H$ with at most $K$ steps. Always $L_K\ge A_K$.

*Lower bound, $\liminf K^2A_K\ge I^3/12$.* Let $\varepsilon,\delta>0$. Take $g$ piecewise linear with $M$ pieces and $\|f'-g'\|_2\le\varepsilon$. For a partition $B$ let $b_f(B)$ be the least $\int(f-H)^2$ over step functions $H$ on $B$.

1. Let $B$ have $K$ bins. Add the nodes of $g$ and $\lceil\delta K\rceil$ equally spaced points. The new partition $B'$ has at most $K'=(1+\delta)K+M+2$ bins, all of length at most $1/(\delta K)$, and $b_f(B)\ge b_f(B')$.
2. By Poincaré's inequality on each bin, $\sqrt{b_f(B')}\ge\sqrt{b_g(B')}-\varepsilon/(\pi\delta K)$.
3. $g$ is linear on each bin of $B'$. So a bin $i$ costs $g'^2|i|^3/12=(\int_i|g'|^{2/3})^3/12$. By Hölder's inequality $b_g(B')\ge(\int|g'|^{2/3})^3/(12K'^2)$.

Let $K\to\infty$, then $\varepsilon\to0$, then $\delta\to0$. $\square$

*Menus.* The loss with one bin per cell of the menu is the squared bias plus noise. The noise has mean at most $\sum p_i/(n|I_i|)\le\sup f\cdot K/n$ if the cells have comparable lengths, and in general $\frac1n\sum_i\frac1{|I_i|}\int_{I_i}f\le K\sup f/n$. This is $o(K^{-2})$ since $K^3/n\to0$. The squared bias of the full menu tends to $\frac1{12K^2}\int f'^2/\rho^2$, by the same approximation. Every histogram on the menu has at least this bias. So the limit is exact. For the upper bound on $L_{K_n}$ use $\rho=(1-\eta)|f'|^{2/3}/I+\eta$. $\int f'^2/\rho^2\to I^3$ as $\eta\to0$ by dominated convergence, since $f'^2/\rho^2\le(1-\eta)^{-2}I^2|f'|^{2/3}$. $\square$

*Check.* For $f\propto1+0.9\sin5x$ and $K=400$ the ratio of the bias to its limit is $0.998$ for $\rho\propto|f'|^{2/3}$ and $1.000$ for the uniform menu.

**The picture with C and M5.** Let the budget be $\lambda T$ knots. The table is for the linear model with $r$ knots per natural unit of length: cost per unit length for a menu, $\varphi(r)$, and for free knots, from [the simulation](../sim/fewbins/fit.txt). Simulation, not a proof.

| $r$ | menu | free knots | ratio |
|--:|--:|--:|--:|
| 0.375 | 0.966 | 0.704 | 1.4 |
| 0.53 | 0.775 | 0.426 | 1.8 |
| 0.75 | 0.647 | 0.298 | 2.2 |
| 1.0 | 0.563 | 0.251 | 2.2 |
| 1.7 | 0.458 | 0.224 | 2.0 |
| 2.1 | 0.427 | 0.221 | 1.9 |

The ratio tends to one at both ends. For few knots both losses are the same bias. For many knots both tend to the oracle, the free ones like $r^{-5}$ and the menu like $r^{-1/2}$. Seeing the sample first matters most near one knot per natural unit.

**Lean.** `best_steps_lower` (steps 1 to 3, no probability), `menu_bias_limit`, `menu_noise`, `few_knots_limit`. Piecewise linear approximation of $f'$ in $L^2$ is in the repository in the form of nodal interpolation. Statement: one theorem with both limits.

## B. The cross-validated spline, almost surely

*Verified in Lean, by a simpler route* ([Plan.md](../lean/SplineSure/Plan.md)). The centered sums and the degenerate pair sums are martingales in $n$ along the sequence. Doob's inequality bounds them for all $n\in[2^m,2^{m+1}]$ at once, with failure probability $C(m+2)2^{-m/3}$, which is summable. So second moments are enough. The sketch below is not used.

**Target.** $n^{2/3}\|\hat g-f\|^2\to0$ almost surely for the spline of `cvSpline_risk`. Then `cvSpline_ae` gives the count and the contents almost surely with no condition, and with `oracle_loss_ae` the sharp loss too. The final theorem is `data_driven_count` with almost sure limits.

**Route.** Let $\hat g_j$ have $J=2^j\le T$ cells, $f_j=\mathbb E\hat g_j$, $B_j=\|f_j-f\|$. There are $O(\log n)$ candidates. For each $j$, outside an event of small probability:

* *Loss.* $\|\hat g_j-f\|^2=B_j^2+\|\hat g_j-f_j\|^2$. The second term has mean at most $CJ/n$ and is within $\varepsilon T/n$ of its mean.
* *Score.* The score minus $\|\hat g_j-f\|^2$ is a term that does not depend on $j$, plus $-2(P_n-P)(f_j-f)$, plus a degenerate quadratic term. Bernstein's inequality with variance at most $CB_j^2/n$ bounds the linear term by $\varepsilon(B_j^2+T/n)$ outside probability $2e^{-c\varepsilon^2T}$. The degenerate term is at most $\varepsilon T/n$ by the same tool as for the loss.
* *Conclusion.* The chosen spline has loss at most $(1+C\varepsilon)\min_j\|\hat g_j-f\|^2+C\varepsilon T/n$. The minimum is $o(T/n)$: take $J\asymp\eta T$, with squared bias $o(1)/(\eta T)^2$ and noise at most $C\eta T/n$.

*The tool.* A quadratic form of local cell counts with $J\le T$ cells deviates by $\varepsilon T$ from its mean, where the sum of the squared terms has mean of order $T$. The central moment of order $2k$ gives probability $O(T^{-k})=O(n^{-k/3})$, so $k=4$ is enough for Borel and Cantelli. Alternatively use `concentrate` (`AlmostSure/Concentrate.lean`), which already treats sums of local block functionals and gives $C/n^2$. *First step:* check if `concentrate` applies as it is. The blocks have length $1/J$ instead of order $1/T$, so small $J$ may need the moment bound.

*To check.* The exact form of `cvScore` and its factor $n/(n-1)$, and the projection onto densities, if any.

## C. The best menu from the same sample

**Target.** One rule from the sample: a cross-validated spline $\hat g$ gives $\hat\rho=(1-\eta)\hat h/\int\hat h+\eta$ with $\hat h=\hat g_+^{1/3}|\hat g'|^{2/3}$. The best histogram for $f$ with knots at the $\lambda T$ quantiles of $\hat\rho$ has the limit that belongs to the true $\rho$. With $\eta=\lambda^{-1/2}$ and `menu_order` its excess over the free oracle is at most of order $J^{3/2}\lambda^{-1/2}$, and by M7 no menu of $\lambda T$ knots has a smaller order, even if it uses $f$. In words: **you can estimate where to allow knots, at no cost to first order.**

The sample is used twice. So the loss must converge uniformly over all menus whose local spacing is close to $\rho$ (Theorem 5 of [score-knots.md](score-knots.md)).

| | Lemma | Lines | Risk |
|---|---|--:|---|
| C1 | Uniform upper bound: move the knots of the best partition for the menu of $\rho$ to the nearest knots of the other menu, block by block | 300 | medium |
| C2 | Uniform lower bound: in each block round the menu to a fine mesh. Finitely many patterns, so a union bound inside one block | 350 | medium |
| C3 | The spline gives $\|\hat\rho-\rho\|_1\to0$ in probability (Lemma 10, Corollary 8) | 150 | low |
| C4 | The final theorem, also with the histogram fitted to $\hat g$ instead of $f$ | 200 | medium |

C4 with the fit to $\hat g$ is a complete procedure from one sample. `any_knots_sharp` and `cvSpline_fitsWell` have the comparison of a fit to $\hat g$ with a fit to $f$.

## D. The number of bins within a tolerance

*Part 1 is verified in Lean. Part 2 is proved on paper in [tolerance-general.md](tolerance-general.md), under review.* The lower bound there uses a union bound over all partitions with few bins in place of new observations in one cell. The text below is the plan from before.

$K_\tau$ is the least number of bins of a histogram with $L\le L_*+\tau$. So far the table in [tolerance.md](tolerance.md) is for linear $f$ only.

**Part 1, $\tau=\delta n^{-2/3}$: exact, for every $f$.** By `budget_tendsto`, $K_\tau/T\to G^{-1}(G(\infty)+\delta)$ in probability. $G$ is convex, nonincreasing and above its limit $G(\infty)$ by `priceP_order`, so it is strictly decreasing and continuous, and the inverse is well defined. By (4) in [bin-budget.md](bin-budget.md) this limit has order $Q^{6/5}\delta^{-1/5}$ for small $\delta$, if $Q<\infty$. This is a corollary.

**Part 2, $n^{-7/3}\ll\tau\ll n^{-2/3}$.** Conjecture: $K_\tau$ has order $(n/\tau)^{1/5}$ for every $f$ with $\inf f>0$, with the lower bound for every $f$. The proof of (3) in bin-budget.md should give it with cells whose width in natural units, $w\asymp(\tau n^{2/3})^{2/5}$, tends to zero with $n$.

* *Upper bound.* Thin out the knots to two per visited cell. `curve_cells_all` has one constant for all depths. *To check:* the depth may grow with $n$.
* *Lower bound.* Redraw the observations of one cell. It holds as long as a cell still has many observations, $w\gg T^{-2}$, and this is exactly $\tau\gg n^{-7/3}$. *To check:* `ups_lower`, `unit_shift` and `grid_sum` with an error of order $wT^2$ instead of $\varepsilon T^2$.

Together with `count_many` and the case $K\ll T$ from A this gives the full table for the least number of bins:

| $\tau$ | $K_\tau$ |
|---|---|
| $\lesssim n^{-7/3}$ | order $n^{2/3}$ |
| $n^{-7/3}\ll\tau\ll n^{-2/3}$ | order $(n/\tau)^{1/5}$ |
| $\delta n^{-2/3}$ | exact, $T\,G^{-1}(G(\infty)+\delta)$ |
| $n^{-2/3}\ll\tau\ll1$ | exact, $\sim(I^3/12\tau)^{1/2}$, from A |

## E. No uniformity over balls

*Both parts are proved on paper in [uniformity.md](uniformity.md) and [refereed](../reviews/uniformity-referee.md). Part 2 is also in Lean ([Uniform](../lean/Uniform.lean)).* Positivity of $f_0$ is not needed. The constant $c$ in part 1 is at least $c_0\min(\delta^2,1)$ and at most of order $\delta^{1/3}$ for small $\delta$. The lower bound is better if $f_0$ has small slopes: $\delta^{10/9}$ for a $C^2$ density with a mode inside, $\delta^{2/3}$ if $f_0$ is constant on an interval (no second reader yet). The text below is the plan from before.

The old question (a) in [handoff-parallel.md](handoff-parallel.md) asks for the ratio of the risk of a rule to the oracle's risk, over a ball in $H^1$. It is badly posed. If the ball contains densities close to the uniform one, the oracle's risk is close to zero there and the ratio is unbounded for a trivial reason. A local version has content.

**Conjecture E.** Let $f_0\in H^1[0,1]$ be a density that is not uniform and positive on $[0,1]$.

1. For every $\delta>0$ there is $c>0$ such that every histogram rule $\hat H$ from the sample has
$$\liminf_{n\to\infty}\ \sup_{\|f-f_0\|_{H^1}\le\delta}\frac{\mathbb E\|\hat H-f\|^2}{\mathbb EL_*(f)}\ge1+c .$$
2. If $\mathcal K\subset H^1[0,1]$ is a compact set of densities that are not uniform, then the ratio tends to one uniformly over $\mathcal K$ for the fit to the cross-validated spline.

So the sharp theorem is uniform over compact sets and fails uniformly on every ball. For a fixed $f$ there is no contradiction.

*Route for 1.* Add to $f_0$ bumps of random sign, with width $b/T$ and height of order $1/T$. The sum of their squared derivatives is a small constant. The sample does not determine the signs. A rule must use the same histogram for both signs of a bump that it cannot tell apart, while the oracle uses the better partition for each sign. *Missing:* a lower bound for the gain of the oracle per bump that is bounded below in the local Gaussian model. Its partition is random, so one needs an event of positive probability on which the two signs have clearly different best partitions.

*Route for 2.* Let $f_n\to f$ in $H^1$. The proofs of the limits use $f$ only through its integrals over blocks. So they should hold along such a sequence. Compactness then gives uniformity.

Start with 1 on paper, then a simulation of the local model.

## Order and load

A and B are independent of all running work. C can start with C1 to C3. D waits for `priceP_order`. E needs no Lean yet. The machine has four cores, so at most three agents should run Lean at the same time.
