# The best partition for the sample

*Written by an AI agent. No human has read this. The [literature check](../../literature/trees-and-hindsight.md) was a limited search, so nothing here is claimed to be new.*

## The answer

Suppose the density $f$ and the sample are both known, and a histogram may have its bin edges
anywhere. The heights are still the usual ones, computed from the counts. How small can the squared error be, and
what does it take to get there?

**Hindsight gains a constant factor.** Hindsight means choosing the bins after seeing the sample, with $f$ known. The error is of order $n^{-2/3}$ in both cases. Hindsight divides it by nearly four.

**One curve describes what is allowed.** Measure length in [natural lengths](#natural-lengths), the distance over which the change in $f$ stands out from the noise. Then every density looks the same. The curve is the least loss per natural length, with $r$ bins or allowed edges per natural length.

| Fixed before the data | Least loss per natural length | How fast it is reached |
|:--|:--|:--|
| All bins | $0.825$ | at $r\approx0.55$. More bins make it worse |
| **Allowed edges**, a list made before the data | $C\approx0.220$ | slowly, the excess is of order $r^{-1/2}$ |
| Only the number of bins | $C$ | fast, the excess is of order $r^{-5}$ |
| Nothing | $C$ | |

* **In observations.** For nonuniform densities in $H^1[0,1]$, hindsight is asymptotically worth more than 4.046 times the sample size (Lean), and more than 6.45 times (Computer-assisted). Simulations suggest about 7 times.
* **Hindsight needs few edges, in precise places.** Two freely placed bins per natural length are within one percent of the best. Four allowed edges per natural length cost 61 percent, and 1000 still about 2 percent (Simulation).
* **The curve says where the edges should go:** with density $|f'|^{2/3}$ times a power of $f$. The power depends on how fast the curve falls.

**Three general theorems carry the rest.** [Theorem A](#one-formula) turns a curve into the loss for a given $f$. [Theorem B](#from-a-price-to-a-budget) turns a price per bin into a limit on their number.
[Theorem C](#where-the-edges-go) says what happens when the budget is large. Most other results are a row in a table, or a corollary.

![Loss per unit of length against the number of bins or allowed edges.](oracle-loss.svg)

*Loss per natural length, in the local model of [Why](#why). Simulation, except the curve for bins fixed before the data.
Data and code: [fewbins](../sim/fewbins/entry_figure.py), [placement](../sim/placement/README.txt).*

## Setting

Names after *short:* are readable restatements of the theorems in Lean, collected in [one folder](../lean/Survey/README.md).

A sample of size $n$ comes from a density $f$ on $[0,1]$. A histogram $H$ has a finite partition into
bins $I$ and heights $N_I/(n|I|)$, where $N_I$ is the number of observations in $I$. Its loss is $L(H)=\int_0^1(H-f)^2$.

* $L_*$ is the infimum of $L$ over all partitions, which may depend on $f$ and on the sample. A best one need not exist.
* $L_K$ is the infimum over those with at most $K$ bins.
* $L_S$ is the infimum over those with all edges in a set $S\ni0,1$. Unless we say otherwise, these **allowed edges** are fixed before the data.

Always $f\in H^1[0,1]$: it is absolutely continuous with $\int f'^2<\infty$. Zeros and flat pieces are allowed. *Not uniform* means
that $f$ is not constant on $[0,1]$. For the uniform density $L_*=0$, with one bin.

Write $\theta=(f'^2/f)^{1/3}$, with $\theta=0$ where $f'=0$ or $f=0$. These integrals appear below:
$$J=\int_0^1\theta f=\int_0^1(f|f'|)^{2/3},\qquad I_p=\int_0^1\theta f^{1/(1+p)}\ \ (p>0),\qquad \Theta=\int_0^1\theta.$$
$J$ sets the size of the loss, and $I_p$ the price of having few edges. $J$ and $\Theta$ are the ends $p=0$ and $p=\infty$ of one family.

**Edges with density $\rho$.** Let $\rho\ge0$ with $\int_0^1\rho=1$. A *cell* is the interval between two neighbouring allowed edges. Then $m$ cells *placed with density $\rho$* each hold the share $\frac1m$ of $\int\rho$. We call $\rho$ *bounded below* if $\rho\ge\rho_0$ almost everywhere for a constant $\rho_0>0$.

The [table of symbols](../README.md#symbols) is the same for all entries. Every theorem below that is marked Lean, and asks that $f$ is not uniform, applies to $f(x)=\frac12+x$. Lean has that it is in $H^1[0,1]$
([`density_h1`](../lean/H1Counts/Public.lean)) and not uniform ([`linear_nonuniform`](../lean/StatementAudit.lean)).

## Natural lengths

A **natural length** is how far one must walk along the axis before the change in $f$ stands out from the noise.

Over a bin of width $h$ the density changes by about $|f'|h$, and the height of the bar has the standard error $(f/(nh))^{1/2}$. They are equal at
$$\ell(x)=\Bigl(\frac{f}{nf'^2}\Bigr)^{1/3}=\frac1{\theta(x)\,n^{1/3}}=\bigl(4n\,(\sqrt f)'^2\bigr)^{-1/3}.$$
So there are $\theta(x)n^{1/3}$ natural lengths per unit of $x$, and $\Theta\,n^{1/3}$ on $[0,1]$.

*Example.* Let $f(x)=2x$ and $n=1185$, so there are 20 natural lengths. In a bin of width $0.05$ the density rises by $0.10$. Near $x=0.1$ the bin expects 12 observations, the standard error is $0.06$ and $\ell=0.035$. Near $x=0.9$
it expects 107, but the standard error is $0.17$ and $\ell=0.072$. All natural lengths are equal if $\sqrt f$ is linear, as for $3x^2$. Where $f$ is flat they are infinite, and one bin is enough.

**Bins per natural length.** If $\nu n^{1/3}$ bins, or allowed edges, have density $\rho$, there are
$$r(x)=\nu\rho(x)/\theta(x)$$
of them per natural length at $x$. The theorems use the budget $\nu$, which can be set without knowing $f$. The same $\nu$ is generous for a flat density and stingy for a steep one: $\Theta=1.02$, $1.89$ and $2.29$ for $\frac12+x$, $2x$ and $3x^2$.

## One formula

**Every natural length weighs $f/n$.** The noise of a bin of width $h$ is $\frac f{nh}\cdot h=\frac fn$, whatever its width. So if the least loss per natural length is $\psi(r)$, in units of $f/n$, then
$$n^{2/3}L\approx\int_0^1\theta f\,\psi(r(x))\,dx.\tag{1}$$
What may be chosen after seeing the data matters only through the curve $\psi$. To make this exact, let a local problem cost $c(a,b,s)$ per unit of $x$, at slope $a$, density $b$ and with $s$ of some resource per unit of $x$. It *has the curve* $\psi$ if
$c(a,b,s)=\theta b\,\psi(s/\theta)$ with $\theta=(a^2/b)^{1/3}$, for all $a,b,s>0$.

**Theorem A (one formula)** (Lean, [`one_formula`](../lean/OneFormula/Basic.lean); short: [`one_formula`](../lean/Survey/Formula.lean)). *Let $f\in H^1[0,1]$ be a density, let $c$ have the curve $\psi$, let $s(x)>0$ for almost every $x$, and let $c(|f'|,f,s)$ be integrable. Then*
$$\int_0^1c(|f'|,f,s)=\int_0^1\theta f\,\psi(s/\theta)+\int_{f'=0}c(0,f,s).$$

The last term is what a rule loses where $f$ is flat and there are no natural lengths. The proof is a change of units. That the loss for a sample tends to such an integral is a separate theorem for each rule. Theorem A gives these limits, of $n^{2/3}$ times the mean loss, one form (Lean):

| Rule | Curve $\psi$ | At $x$ it is taken at | Flat pieces add | Lean |
|:--|:--|:--|:--|:--|
| Best partition for the sample ([Theorem 1](#1-the-least-loss)) | $C$ | | 0 | [`free_oracle`](../lean/OneFormula/Main.lean) |
| [Best bins fixed before the data](#1-the-least-loss) | $C_{\rm fix}$ | | 0 | [`best_fixed`](../lean/OneFormula/Main.lean) |
| About $\nu n^{1/3}$ fixed bins, $\rho$ bounded below | $r+\frac1{12r^2}$ | $r=\nu\rho/\theta$ | $\nu\int_{f'=0}f\rho$ | [`fixed_bins`](../lean/OneFormula/Main.lean) |
| About $\nu n^{1/3}$ cells between allowed edges, $\rho$ bounded below ([Theorem 5](#3-allowed-edges-fixed-before-the-data)) | $\varphi(r)$ | $r=\nu\rho/\theta$ | 0 | [`allowed_edges`](../lean/OneFormula/Main.lean) |
| A price $t/n$ per bin, or per [run](freedom.md#2-runs), a longest group of neighbouring bins of equal width. The loss includes the price | $P(s)$, or $U(s)$ | $s=t/f$ | 0 | [`priced_bins`](../lean/OneFormula/Main.lean), [`priced_runs`](../lean/OneFormula/Main.lean) |
| At most $\nu n^{1/3}$ bins ([Theorem 3](#2-how-many-bins-are-needed)) | $E(r)$ | the best $r\ge0$ with $\int\theta r\le\nu$ | 0 | [`bin_budget`](../lean/OneFormula/Main.lean) |
| [Least width](width-and-price.md#1-width-of-order-n-13) $cn^{-1/3}$ and a price $\lambda$, conditions there | $R(\delta,\lambda)$ | $\delta=c\,\theta$ | $\frac{\mathcal C(0,\lambda)}c\int_{f'=0}f$ | [`least_width`](../lean/OneFormula/Main.lean) |
| [Taut string](taut-string.md#1-the-constant), $f$ piecewise monotone, conditions there | $G$ | | 0 | [`taut_string`](../lean/OneFormula/Main.lean) |

* *The curves* belong to the [local model](#why), where neither $f$ nor $n$ is left. $\varphi(r)$ is the least cost with $r$ equally spaced allowed edges per unit of length, and $P(s)$ the least cost when each bin costs $s$ extra, so $P(0)=C$. $U$ is the same for runs. For a number of bins, $E(r)=\sup_{s\ge0}(P(s)-rs)$, so $E(0)=\infty$. $C_{\rm fix}=\frac32\,6^{-1/3}\approx0.8255$ is the least value of $r+\frac1{12r^2}$. The entries linked in the table define $R$, $\mathcal C$ and $G$.
* *What really uses Theorem A:* the two rows with a density $\rho$, and the least width. If $\psi$ is one number $K$, the formula is $KJ$. A price has the natural unit $f$, not $\theta$.
* *Not covered:* [greedy splitting](greedy.md#2-the-constant), where no limit is proved.

**Few edges.** $\frac1{12r^2}\le\psi(r)\le r+\frac1{12r^2}$ for $\psi=\varphi$ and $\psi=E$ (Lean, [`phi_ge`](../lean/GridGeneral/BestPhi.lean), [`phi_le`](../lean/GridGeneral/BestPhi.lean), [`curve_bounds`](../lean/SmallClaims/Curve.lean); short: [`curves`](../lean/Survey/Edges.lean)). The upper bound is the curve for fixed bins. So with few edges the bias decides alone, and seeing the data does not help.

**What hindsight buys, step by step** (Simulation, except the first number). The best bins fixed before the data cost $C_{\rm fix}\approx0.825$. They have $r=6^{-1/3}\approx0.55$. If some of the edges may be dropped after seeing the data, the cost is [$0.76$](../notes/placement.md#1-placement).
If the same number of bins may move freely, it is about $0.41$. With more bins it is $0.220$. So most of the gain comes from moving edges. The curve for freely placed bins is

| $r$ | 0.39 | 0.53 | 0.76 | 1.0 | 1.33 | 1.7 | 2.2 | $\infty$ |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|
| $E(r)$ | 0.664 | 0.425 | 0.296 | 0.250 | 0.231 | 0.224 | 0.221 | $C\approx0.220$ |

*Simulation, [note](../notes/string-budget.md#4-the-trade-off-curve).* The [taut string](taut-string.md#3-compared-with-other-histograms) has $r\approx1.33$ and costs $0.664$. It has enough bins, in bad places.

![Natural lengths, bins per natural length and their cost](../notes/bins-per-length.png)

*For $f(x)=2x$. The bins are drawn evenly, but the best ones are irregular. The curve is $E(r)$ and joins simulated values. Code: [picture.py](../sim/string-budget/picture.py).*

### From a price to a budget

A price per bin is easier to handle than a limit on their number, because the total splits over the places. The next theorem goes from one to the other. It uses nothing about bins.

**Theorem B (from a price to a budget)** (Lean, [`budget_of_prices`](../lean/Budget/Duality.lean)). *Let each candidate $i$ have a loss $a(i)\ge0$ and a count $N(i)\ge0$, which may be random. Suppose that for every price $t\ge0$ the infimum of $a+tN$ tends to a number $G(t)$, and that for every $l>0$ some $t_l\ge0$ maximizes $G(t)-lt$, with $G'(t_l)=l$ if $t_l>0$. If $\kappa\to\nu>0$, then*
$$\inf\{a(i):N(i)\le\kappa\}\to\sup_{t\ge0}\bigl(G(t)-\nu t\bigr).$$

* *The convergence* can be at each point, in probability, or outside events of probability $O(n^{-2})$, the same in the hypothesis and in the conclusion.
* *When does $t_l$ exist?* If $G$ is continuous on $[0,\infty)$, differentiable on $(0,\infty)$, and $G(t)-lt$ is bounded above for every $l>0$ (Lean, [`bestPrice_of_smooth`](../lean/Budget/Duality.lean)). Without the condition on $G'$ the theorem fails (Lean, [`corner`](../lean/Budget/Duality.lean)).
* *Idea.* Below, $a\ge(a+tN)-t\kappa$. Above, a candidate that is nearly best at the price $t_l$ has $N\approx l$, because $G$ has the slope $l$ there. [Proof](../notes/bin-budget.md#for-any-loss-and-any-count).

*Cases* (Lean, [`count_budget`](../lean/PseudoRegular/BudgetCases.lean), in probability). Take $a=n^{2/3}L$ and let $N$ be any whole number that each partition has, divided by $n^{1/3}$. For the number of bins $G(t)=\int\theta f\,P(t/f)$ ([`bins_case`](../lean/PseudoRegular/BudgetCases.lean)), and this is [Theorem 3](#2-how-many-bins-are-needed). For the number of [runs](freedom.md#2-runs) $G(t)=\int\theta f\,U(t/f)$ ([`runs_case`](../lean/PseudoRegular/BudgetCases.lean), in mean [`run_budget`](../lean/OneFormula/Main.lean)).

For bins and runs the new limit has the form (1) again. If $f$ is not uniform, it is the least value of $\int\theta f\,\psi(\nu\rho/\theta)$ over all $\rho\ge0$ with $\int\rho=1$. For bins $\psi=E$, and for runs $\psi(r)=\sup_{s\ge0}(U(s)-rs)$
(Lean, [`bins_leastLoss`](../lean/EdgePlaces/BinsEnd.lean), [`runs_leastLoss`](../lean/EdgePlaces/RunsEnd.lean)).

### Where the edges go

The last edge must be worth the same everywhere, so $f\,|\psi'(r)|$ is constant. If $\psi$ is a power of $r$, one inequality gives the whole answer.

**Lemma (best places)** (Lean, [`edges_lower`](../lean/EdgePlaces/Power.lean) and [`best_edges`](../lean/EdgePlaces/Power.lean); short: [`best_density`](../lean/Survey/Edges.lean)). *Let $f\in H^1[0,1]$ be a density that is not uniform, $p>0$, $\nu>0$ and $I_p<\infty$. Among all $\rho\ge0$ on $[0,1]$ with $\int\rho=1$, the least value of $\int\theta f\,r^{-p}$ with $r=\nu\rho/\theta$ is*
$$\nu^{-p}I_p^{1+p},\qquad\text{at}\quad\rho_p=\frac1{I_p}\,\theta f^{1/(1+p)}=\frac1{I_p}\,|f'|^{2/3}\,f^{\frac1{1+p}-\frac13}.$$
*Every other $\rho$, up to sets of measure zero, has a larger value.*

Where $\theta=0$ there is no loss, whatever $\rho$ is. Where $\theta>0$ and $\rho=0$ the loss is infinite. $I_p$ is finite if $p\le2$ or if $f$ is bounded below by a positive number ([`edgeInt_le_two`](../lean/EdgePlaces/Power.lean), [`edgeInt_of_pos`](../lean/EdgePlaces/Power.lean)). If $I_p=\infty$, every $\rho$ has infinite loss. The [proof](../notes/placement.md#4-proofs-for-a-general-curve) is Hölder's inequality.

**Theorem C (large budgets)** (Lean, [`ends_limit`](../lean/EdgePlaces/Ends.lean)). *Let $C\ge0$, $c>0$, $p>0$, and let $\psi$ satisfy*

* *$r^p(\psi(r)-C)\to c$ as $r\to\infty$,*
* *$\inf_{r\le R}\psi>C$ for every $R$, and*
* *$\psi(r)-C\le A(r^{-p}+r^{-2})$ for all $r>0$ and some $A$.*

*Let $f\in H^1[0,1]$ be a density with $I_p<\infty$. Then, with $r=\nu\rho/\theta$ and the infimum over all $\rho\ge0$ with $\int\rho=1$,*
$$\nu^p\Bigl(\inf_\rho\int\theta f\,\psi(r)-CJ\Bigr)\to c\,I_p^{1+p}\qquad(\nu\to\infty).$$
*If $I_p=\infty$, the excess over $CJ$ is of larger order than $\nu^{-p}$* ([`ends_slow`](../lean/EdgePlaces/Ends.lean)).

*Idea.* Below, charge the right price for each edge and minimize at each $x$. Above, use $\rho_p$, mixed with a little of the uniform density if $p<2$. [Proof](../notes/placement.md#4-proofs-for-a-general-curve).

| Situation | $p$ | Best density of edges | Least excess, or loss if few | Lean |
|:--|--:|:--|:--|:--|
| Many allowed edges, $\psi=\varphi$ ([Theorem 7](#3-allowed-edges-fixed-before-the-data)) | $\frac12$ | $\lvert f'\rvert^{2/3}f^{1/3}$ | $c_\varphi\,\nu^{-1/2}I_{1/2}^{3/2}$ | [`menus_least`](../lean/EdgePlaces/EndMenus.lean) |
| Many bins, placed freely, $\psi=E$ ([Theorem 4](#2-how-many-bins-are-needed)) | $5$ | $\lvert f'\rvert^{2/3}f^{-1/6}$ | $\frac{5^5}{6^6}c_P^6\,\nu^{-5}I_5^6$ | [`bins_end`](../lean/EdgePlaces/EndBudgets.lean) |
| Many runs ([Theorem 6 on freedom](freedom.md#2-runs)) | $5$ | $\lvert f'\rvert^{2/3}f^{-1/6}$ | $\frac{5^5}{6^6}c_U^6\,\nu^{-5}I_5^6$ | [`runs_end`](../lean/EdgePlaces/EndBudgets.lean) |
| Few bins, or few allowed edges ([not a case of C](#2-how-many-bins-are-needed), but the value of the lemma) | $2$ | $\lvert f'\rvert^{2/3}$ | $\frac1{12}\,\nu^{-2}I_2^3$ | [`few_knots`](../lean/FewKnots/Main.lean), the value |

The constants $c_\varphi$, $c_P$ and $c_U$ belong to the local model. If all bins are fixed and their number is free, every place takes the same best $r$, so $\rho\propto\theta=|f'|^{2/3}f^{-1/3}$, as for $p\to\infty$. A [script](../sim/placement/one_formula.py) checks the powers for $f=2x$.

* *The power of $f$ says how quickly extra edges stop being useful.* Allowed edges stay useful for long, and are best spent where $f$ is large, since the loss weighs more there. Extra free bins soon stop being useful, so every place gets about as many as it can use.
* *For free bins the placement hardly matters.* If $f$ doubles, $r$ grows by 12 percent. At $r=1.33$ the best sharing lowers the loss by at most about 2 percent for the three densities above (Simulation, [table](../notes/string-budget.md#6-why-the-places-are-bad)).

### Other weights in the loss

The powers of $f$ come from the loss. With $\int(H-f)^2/f$ all natural lengths weigh the same, and the same $r$ everywhere is best.

**Theorem (other weights)** (Lean, declarations in the table). *Let $f\in H^1[0,1]$ be a density, $v$ continuous and positive on $[0,1]$, and $\nu>0$. Then $n^{2/3}\int_0^1v\,(H-f)^2$ has these limits. The first two are in mean and almost surely, the third is for the mean.*

| $H$ | Limit | Limit for $v=1/f$, if $f>0$ on $[0,1]$ |
|:--|:--|:--|
| Best for the sample | $C\int_0^1v\,(f\lvert f'\rvert)^{2/3}$ ([`oracle_weighted`](../lean/LossWeight/Main.lean); short: [`weighted_loss`](../lean/Survey/Formula.lean)) | $C\,\Theta$ ([`chi_oracle`](../lean/LossWeight/Main.lean)) |
| Best with at most $\nu n^{1/3}$ bins | $\sup_{t\ge0}\bigl(\int_0^1v\,(f\lvert f'\rvert)^{2/3}P(\frac t{vf})-\nu t\bigr)$ ([`budget_weighted`](../lean/LossWeight/Main.lean)) | $\Theta\,E(\nu/\Theta)$ if $f$ is not uniform ([`chi_budget`](../lean/LossWeight/Main.lean), [`chi_budget_value`](../lean/LossWeight/Main.lean), [`theta_pos`](../lean/LossWeight/Main.lean)) |
| $K$ bins fixed before the data with density $\rho$ bounded below, $K/n^{1/3}\to\nu$ | $\int_0^1v\,\bigl(\frac{f'^2}{12\,\nu^2\rho^2}+\nu f\rho\bigr)$ ([`placed_weighted`](../lean/LossWeight/Placed.lean)) | $\frac1{12\nu^2}\int_0^1\theta^3\rho^{-2}+\nu$ ([`chi_placed`](../lean/LossWeight/PlacedBest.lean)) |

The case $v=1$ is Theorem 1 on $[0,1]$, Theorem 3, and the row for fixed bins under [Theorem A](#one-formula).

**The best places** (Lean).

* *Any weight, any number of fixed bins.* *The third limit is at least $C_{\rm fix}\int_0^1v\,(f|f'|)^{2/3}$, with equality exactly when $f'^2=6f\,(\nu\rho)^3$ almost everywhere* ([`placedW_ge`](../lean/LossWeight/PlacedBest.lean), [`placedW_eq_iff`](../lean/LossWeight/PlacedBest.lean)). So a number and places that attain the bound for one weight do so for every weight.
* *Weight $1/f$, a given $\nu$.* *Let $f>0$ not be uniform. The value $\Theta E(\nu/\Theta)$ is the least one of $\int\theta E(r)$ over all $r\ge0$ with $\int\theta r\le\nu$, and the constant $r=\nu/\Theta$ attains it* ([`chi_share`](../lean/LossWeight/Main.lean)). *For fixed bins the limit is at least $\frac{\Theta^3}{12\nu^2}+\nu$, with equality exactly when $\rho=\theta/\Theta$ almost everywhere* ([`chi_places_ge`](../lean/LossWeight/PlacedBest.lean), [`chi_places_eq_iff`](../lean/LossWeight/PlacedBest.lean)). *If $\theta$ is bounded below, this $\rho$ is allowed* ([`chi_theta_placed`](../lean/LossWeight/PlacedBest.lean)). *If not, some allowed $\rho$ come as close to the value as one likes* ([`chi_places_near`](../lean/LossWeight/PlacedBest.lean)).

[Ideas of the proofs](../notes/placement.md#5-other-weights-in-the-loss). The likelihood loss is not covered. The [examples](../lean/LossWeightCheck.lean) have $f=\frac12+x$.

## Results

### 1. The least loss

**Theorem 1** (Lean, [`oracle_tendsto`](../lean/SharpRisk/Main.lean) and [`oracle_loss_ae`](../lean/AlmostSure/OracleLoss.lean), [proof](../notes/sharp-risk-lean.md), [with Brownian motion](../notes/sharp-honest-oracle.md); short: [`oracle_loss`](../lean/Survey/Oracle.lean)).
*There is a universal constant $C>0$ such that for every density $f\in H^1[0,1]$*
$$n^{2/3}L_*\;\to\;CJ\qquad\text{in mean and almost surely.}$$

* *Using the sample alone* (Lean). A histogram fitted to a cross-validated linear spline has the same almost sure limit for every $f\in H^1[0,1]$ ([`data_driven_ae`](../lean/SplineSure/Rule.lean)). See [Matching the oracle from the sample](attainment.md).
* *On the line and with jumps* (Lean; short: [`jumps`](../lean/Survey/Domains.lean), [`unbounded`](../lean/Survey/Domains.lean)). The limit in mean holds for every density in $H^1(\mathbb R)$ ([`line_sharp_risk`](../lean/LineRisk/Risk.lean)), in $H^1[0,\infty)$ ([`half_sharp_risk`](../lean/HalfRisk/Risk.lean)), or of bounded variation on $\mathbb R$, where $f'$ is the derivative almost everywhere
([`lineOracleLimit`](../lean/JumpRisk/Line/Main.lean), [note](../notes/bounded-variation.md)). The integral is finite in all these cases, with no condition on the tails. A jump costs nothing to first order.
* *One third is bias* (Lean, [`near_shares`](../lean/BiasShare/Main.lean); short: [`shares`](../lean/Survey/Oracle.lean)). For $f\in H^1[0,1]$, choose bins from the sample with loss at most $L_*+\tau_n$, where $n^{2/3}\tau_n\to0$. Then $n^{2/3}$ times the mean bias tends to $\frac13CJ$, and $n^{2/3}$ times the mean noise to twice this. The bins must be chosen measurably, among countably many partitions.
  Such bins always exist ([`exists_near`](../lean/BiasShare/Main.lean)), and it is enough that the risk is least to first order ([`loss_shares`](../lean/BiasShare/Main.lean)). In the local model on a mesh, all partitions with mean cost per length tending to $C$ have the same shares ([`cost_shares`](../lean/SharpRisk/Shares.lean), [idea](../notes/brownian-constant.md#1-existence-bounded-boundary-error-and-a-scaling-identity)).

**Monotone densities** (Lean, [`closest_monotone`](../lean/Survey/Monotone.lean), [`monotone_free`](../lean/Survey/Monotone.lean). No human has read this). *Let $f$ increase on $[0,1]$. Then every best histogram for the sample increases too, and $L_*$ does not change if only increasing histograms are allowed. The same holds for decreasing $f$. This is exact, for every sample.* It also holds with at most $K$ bins, and with [allowed edges](#3-allowed-edges-fixed-before-the-data).

*Proof.* Let two neighbouring bins have widths $h_1,h_2$, heights $H_1,H_2$ and means $\bar f_1\le\bar f_2$ of $f$. One bin in their place changes the loss by
$$\frac{h_1h_2}{h_1+h_2}\,(H_2-H_1)\bigl(2(\bar f_2-\bar f_1)-(H_2-H_1)\bigr).$$
If $H_2<H_1$ this is negative. So a best histogram has no neighbours in the wrong order, and any other histogram improves until it has none. $\square$

So it is not the order that makes the [Grenander estimator](taut-string.md#1-the-constant) lose $0.66\,J$ against $0.22\,J$. That estimator is the histogram with its edges at the corners of a hull, and the best edges are elsewhere. A rule from the sample alone that gives monotone histograms with the constant $C$ is in [the next entry](attainment.md#2-one-pilot-for-many-partition-classes).

**The constant.** $C$ is the least loss per unit of length in the [local model](#why). What is known:

| Statement | Status |
|:--|:--|
| $0.11826<C<0.32509$ | Lean, [`sharpC_between`](../lean/BrownianRange/Main.lean). [Smoothing bounds](../notes/brownian-constant.md#3a-two-bounds-from-smoothing-the-path) |
| $0.172709<C<0.238192$ | Computer-assisted. Below: [moving contacts](../notes/brownian-constant.md#3i-a-second-derivative-from-moving-contacts), [bin test](../notes/brownian-constant.md#3j-a-test-using-both-ends-of-the-bin), [two times](../notes/brownian-constant.md#3k-comparing-two-times), [AI review](../reviews/histogram-constants.md#moving-contacts-and-the-bin-test). Above: [recursion](../notes/brownian-constant.md#3m-following-one-chain-of-hull-contacts), [full AI review](../reviews/upper-constant-referee.md) |
| $C$ is the limit in [Why](#why), also if the two end bins pay no noise. For every length, the mean cost per unit is at least $C$, and at most $C$ if the end bins pay no noise | Lean, [`sharpC_brownian`](../lean/BrownianC/Main.lean), [`sharpC_brownian_open`](../lean/BrownianC/Main.lean), [`sharpC_bracket`](../lean/BrownianC/Main.lean); short: [`constant`](../lean/Survey/Oracle.lean) |
| $C<C_{\rm fix}=\frac3{2\sqrt[3]6}\approx0.8255$ | Lean, [`constant_gap`](../lean/Information/Spread.lean) |
| $C\approx0.220$ | Simulation. [Cell ranges](../notes/constant-c.md#finer-grids-and-longer-windows) give $0.21993$ (sampling SE $0.000071$) with a linear extrapolation. [Point grids](../notes/brownian-constant.md) give $0.2197\pm0.0005$. Both involve judgment. |
| $C<0.237763$ at one-sided error probability $10^{-12}$ | Simulation. [Supporting slopes](../notes/brownian-constant.md#3l-integrating-the-supporting-slopes) under the independent uniform seed model. Awaiting independent review. |
| $0.21743\le C\le0.22216$ with 95 percent confidence under ideal sampling, no extrapolation | Simulation. [Paired confidence limits](../notes/brownian-constant.md#paired-confidence-limits-without-extrapolation) include grid and boundary errors. An AI agent [reviewed coverage and the slope sweep](../reviews/histogram-constants.md#paired-confidence-limits-and-slope-sweep). |

[One command](../sim/constc/README.md#verify-the-bounds) checks the computer-assisted bounds in this entry.

**Before and after the data** (Lean, [`fixed_tendsto`](../lean/Information/BestFixed.lean)). *For every density $f\in H^1[0,1]$ the least mean loss over partitions fixed before the data, times $n^{2/3}$, tends to $C_{\rm fix}J$.* Such a partition may depend on $f$ and $n$. The result is classical for smoother $f$. So for nonuniform $f$ hindsight divides the loss by $C_{\rm fix}/C$, the same for all $f$. This is about $3.75$ (Simulation, as $C$) and more than $2.5$ (Lean, from `sharpC_between`).

**In sample sizes** (Lean, [`sample_factor`](../lean/Information/SampleFactor.lean); short: [`fixed_bins`](../lean/Survey/Oracle.lean), [`more_observations`](../lean/Survey/Oracle.lean)). *Let $N(n)$ be the least $N\ge1$ at which the best partition fixed in advance has, with $N$ observations, at most the mean loss of hindsight with $n$. Then for every nonuniform $f\in H^1[0,1]$*
$$\frac{N(n)}n\to\Bigl(\frac{C_{\rm fix}}C\Bigr)^{3/2}=\frac3{4C^{3/2}}>1.$$
The limit is about $7.3$ (Simulation). It lies between $4.046$ and $18.45$, and so does $N(n)/n$ for all large $n$ (Lean, [`factor_between`](../lean/BrownianRange/Main.lean), [`hindsight_between`](../lean/BrownianRange/Main.lean)). The sharper bounds on $C$ give $6.45<3/(4C^{3/2})<10.45$ (Computer-assisted).

**The best fixed bins** have length $6^{1/3}\ell(x)$, that is $r=6^{-1/3}$ everywhere (classical, Kogure). Lean covers bins with a density
bounded below: they have the best limit exactly when they have this length almost everywhere
([`kogure_attains`](../lean/FixedPlaces/Main.lean), [`only_kogure`](../lean/FixedPlaces/Main.lean)). This needs $f'^2/f$ bounded away from zero, as for $\frac12+x$.
The best number of equal bins has the limit $C_{\rm fix}(\int f'^2)^{1/3}$ for every $f\in H^1[0,1]$ (Lean, [`equal_limit`](../lean/FixedPlaces/Main.lean); known, [Freedman and Diaconis 1981](https://doi.org/10.1007/BF01025868), Theorem 1.7). This is larger than
$C_{\rm fix}J$ unless $f'^2=af$ for a constant $a$ (Lean, [`equal_best_iff`](../lean/FixedPlaces/Main.lean)), as for $3x^2$. The limits of $n^{2/3}$ times the mean loss are

| Bins | Chosen | $\frac12+x$ | $2x$ | $6x(1-x)$ |
|:--|:--|--:|--:|--:|
| Equal, of the best width | before the data | 0.825 | 1.31 | 1.89 |
| Any (Kogure) | before the data | 0.818 | 1.25 | 1.37 |
| Any | after the data, with $C\approx0.220$ (Simulation) | 0.218 | 0.33 | 0.36 |

#### Equal bins against free widths

(Lean, [`theta_means`](../lean/Survey/EqualFree.lean), [`equal_free`](../lean/Survey/EqualFree.lean). No human has read this.) Let $R=\int f'^2$ and let $X$ have density $f$. Then $J=\mathbb E\,\theta(X)$ and $R=\mathbb E\,\theta(X)^3$, since $f'^2=f\theta^3$. So $J\le R^{1/3}$, and the ratio says how much $\theta$ varies. Suppose that $0<a\le\theta\le ta$ where $f>0$, with $t>1$. So the longest natural length is at most $t$ times the shortest. Then
$$1\le\frac{R^{1/3}}J\le\frac{2(t^2+t+1)}{3t(t+1)}\Bigl(\frac{t(t+1)}2\Bigr)^{1/3}.$$

| $t$ | $3^{1/3}$ | 2 | 5 | 10 |
|:--|--:|--:|--:|--:|
| Upper bound | 1.034 | 1.122 | 1.699 | 2.558 |

The table is rounded (Lean, [`price_values`](../lean/Survey/EqualFree.lean)). For $\frac12+x$ we have $t=3^{1/3}$, and the ratio is $1.010$ (Lean, [example](../lean/Survey/EqualFreeCheck.lean)).

*Proof.* Take $a=1$. A convex function on $[1,t]$ is below its chord, so $\theta^3\le1+(t^2+t+1)(\theta-1)$. With $p=(J-1)/(t-1)\in[0,1]$ this gives $R^{1/3}/J\le(1+p(t^3-1))^{1/3}/(1+p(t-1))$. The right side is largest at $p=\frac{t+2}{2(t^2+t+1)}$, where it is the bound. $\square$

The bound is sharp for every $t>1$ (Lean, [`equal_free_sharp`](../lean/Survey/EqualFree.lean)). Let $\sqrt f$ rise along a line and then fall along a line that is $t^{3/2}$ times as steep. Then $\theta$ has the two values $a$ and $ta$, and the ends of the lines can be chosen so that their probabilities are $1-p$ and $p$.

Without the condition on $\theta$ there is no bound, even for densities as close to $1$ as one likes (Lean, [`equal_free_unbounded`](../lean/Survey/EqualFree.lean)). If $f$ is close to $1$, with $|f'|=M$ on an interval of length $\varepsilon$ and $f'=0$ elsewhere, the ratio is about $\varepsilon^{-2/3}$.

![Equal bins against bins of free width.](equal-free.svg)

*Panels 1 and 2 show one simulated sample from the density "strongly skewed" with the bins that have the least mean loss. All other numbers are computed from formulas, without simulation (**Paper**, [code](../sim/equal-free/ratio.py)). Panels 1, 2 and the circles in panel 4 use the exact mean loss. There the free bins have equal shares of $\int\theta$, and the best number of them. Panel 4 has the normal mixtures of Marron and Wand ([1992](https://doi.org/10.1214/aos/1176348653)).*

The ratio does not change if $f$ is shifted or stretched, and the formulas hold on the whole line.

* **One smooth peak: little to gain.** The normal density has $1.12$. Student's $t$ has between $1.10$ and $1.19$ for one or more degrees of freedom.
* **Skewed: more.** The lognormal density with log-scale $0.5$, $1$, $1.5$ and $2$ has $1.27$, $1.82$, $3.2$ and $6.5$.
* **Two scales: as much as one likes.** Take two normal peaks far apart, one $s$ times as narrow as the other and with the share $q$ of the observations. The ratio is
$$1.12\,\frac{\bigl((1-q)^2+q^2s^3\bigr)^{1/3}}{(1-q)^{4/3}+q^{4/3}s}.$$
  At the worst $q$ it is $1.35$, $2.0$, $3.2$ and $5.7$ for $s=3$, $10$, $30$ and $100$. The worst $q$ gets small, $0.19$ for $s=10$ and $0.03$ for $s=100$.

Equal bins then need $(R^{1/3}/J)^{3/2}$ times as many observations for the same loss, to first order. This is $1.2$ for the normal density and $2.3$ for "strongly skewed". The limit can be far off: the "double claw" has peaks with $0.3$ percent of the observations each. No histogram sees them at $n=1000$, and the ratio is $0.99$ there and $2.4$ in the limit.

![Equal bins against bins of free width for Beta densities.](equal-free-beta.svg)

*The top row has the free bins for $n=1000$, with their mean heights, and the limit of the ratio. Panels 1 and 2 have the limit $R^{1/3}/J$ for the density Beta$(a,b)$ (**Paper**, [code](../sim/equal-free/beta.py)).*

**For a Beta density the ends decide.** Near $0$ it starts as $x^{a-1}$.

* If $a$ and $b$ are at least $5$, equal bins cost 12 to 20 percent more. Large $a$ and $b$ give the normal density, with $1.12$.
* For $a<2$ the slope at $0$ is infinite, and free bins are short there. For fixed $a$ and $b\to\infty$ the ratio tends to that of the Gamma density with shape $a$: $2.4$, $1.55$ and $1.3$ for $a=1.6$, $2$ and $3$.
* For $1<a\le\frac32$ we have $R=\infty$ and $J<\infty$. Here $f$ is not in $H^1$, so the theorem on equal bins does not apply, and they lose the rate $n^{-2/3}$. For $a<\frac32$ and $b\ge a$ the best ones have order $n^{-(2a-1)/(2a)}$, because the first bin alone has a bias of order $h^{2a-1}$. That is the usual rate for smoothness $a-\frac12$ in $L^2$. The density has bounded variation, so the oracle after the data still has the limit $CJ$ ([jumps](../lean/Survey/Domains.lean), Lean). This is slow to show: for Beta$(1.25,1.25)$ the ratio is $1.8$ at $n=10^3$ and $2.9$ at $n=10^6$.
* Beta$(3,1)$, the density $3x^2$, has ratio $1$: its natural length is the same everywhere.

### 2. How many bins are needed

**Theorem 2** (Lean, [`threshold_iff`](../lean/Threshold/Final.lean), [proof](../notes/threshold.md); short: [`bins_needed`](../lean/Survey/Edges.lean)). *Let $f$ not be uniform. Then*
$$L_{K_n}/L_*\to1\ \text{ in probability}\quad\Longleftrightarrow\quad K_n/n^{1/3}\to\infty .$$

This is far fewer bins than the best histogram has: [their number](best-partition.md#1-the-number-of-bins) is of order $n^{2/3}$.
If $K_n\le\nu n^{1/3}$ the loss is at least $(1+\eta)L_*$, with $\eta>0$ depending on $f$ and $\nu$, almost surely for all large $n$
([`bins_not_enough_ae`](../lean/Threshold/Final.lean)). The same equivalence holds on $\mathbb R$ and
$[0,\infty)$ if $f$ is in $H^1$ there and monotone far out ([`line_threshold_iff`](../lean/LineThreshold/Main.lean), [`half_threshold_iff`](../lean/LineThreshold/Main.lean)).
On $[0,1]$ it also follows from Theorems 1 and 3 (Paper, checked by a second AI agent, [derivation](../simplify/few-theorems.md#bins-needed)).

**Theorem 3 (the whole curve)** (Lean, [`budget_tendsto`](../lean/Budget/LimitBudget.lean), [`share_least`](../lean/EdgePlaces/Share.lean), [proof](../notes/bin-budget.md); short: [`bins_limit`](../lean/Survey/Edges.lean)). *Let $f\in H^1[0,1]$ be a density and $\nu>0$. Then $n^{2/3}\,L_{\lfloor\nu n^{1/3}\rfloor}\to B(\nu)$ in mean and almost surely, where*
$$B(\nu)=\sup_{t\ge0}\Bigl(\int_0^1\theta f\,P(t/f)-\nu t\Bigr)=\min\Bigl\{\int_0^1\theta f\,E(r):\ r\ge0,\ \int_0^1\theta r\le\nu\Bigr\}.$$

This is Theorem B for bins. The almost sure limit is [`budget_weighted`](../lean/LossWeight/Main.lean) with $v=1$. The minimum is attained at $r=P'(t/f)$, at the best price $t$ ([`share_attains`](../lean/EdgePlaces/Share.lean), $f$ not uniform).
With the same $r$ everywhere one gets the upper bound $B(\nu)\le E(\nu/\Theta)J$ if $0<\Theta<\infty$ (Lean, [`share_equal`](../lean/EdgePlaces/Share.lean)). It is nearly sharp (Simulation, [table](../notes/string-budget.md#6-why-the-places-are-bad)).

**Theorem 4 (many bins)** (Lean, [`few_bins`](../lean/PriceLimit/FewBins.lean), [proof](../notes/price-law-lean.md), [another proof](../notes/limit-constants.md); short: [`bins_tail`](../lean/Survey/Edges.lean)). *There is a universal $c_P>0$ such that for every $f$ that is not uniform and has $I_5<\infty$, as $\nu\to\infty$*
$$\nu^5\bigl(B(\nu)-CJ\bigr)\to\frac{5^5}{6^6}\,c_P^6\,I_5^6 .$$
*The density of the bins then tends to $\rho_5\propto|f'|^{2/3}f^{-1/6}$ in $L^1$. The least number of bins with loss at most $L_*+\tau n^{-2/3}$ is
about $\nu(\tau)\,n^{1/3}$, and $\tau^{1/5}\nu(\tau)\to5\cdot6^{-6/5}(c_PI_5)^{6/5}$ as $\tau\to0$.*

The limit is Theorem C with $p=5$. Its first condition is $r^5(E(r)-C)\to\frac{5^5}{6^6}c_P^6$ (Lean, [`curve_end`](../lean/SmallClaims/Curve.lean)), which comes from $s^{-5/6}(P(s)-C)\to c_P$ as $s\downarrow0$ (Lean, [`exists_priceLaw`](../lean/PriceLimit/Law.lean)). For $\nu(\tau)$ see [`needed_sure`](../lean/Tolerance/Needed.lean).

* *The constant.* $c_P=0.84\pm0.05$ (Simulation, [section 10](../notes/limit-constants.md)). The limit in $\nu$ is approached slowly.
* *Order of the limits.* First $n\to\infty$, then $\nu\to\infty$ or $\tau\to0$. If $K$ exceeds twice the [number of occupied bins of the best partition](best-partition.md#1-the-number-of-bins) by $\varepsilon n^{2/3}$, then $L_K=L_*$, almost surely for all large $n$ (Lean, [`enough_bins`](../lean/SmallClaims/ManyBins.lean)).
* *When is $I_5$ finite?* If $f$ is bounded below by a positive number, or $f^{3/4}$ has bounded variation, or $f$ has finitely many monotone pieces
  (Lean, [`budgetQ_of_pos`](../lean/Budget/OrderFinite.lean), [`budgetQ_of_variation`](../lean/Budget/OrderFinite.lean),
  [`budgetQ_of_pieces`](../lean/Budget/OrderFinite.lean)). Some $f\in H^1$ have $I_5=\infty$ ([`exists_budgetQ_top`](../lean/Budget/OrderWave.lean)), and
  then $\nu^5(B(\nu)-CJ)\to\infty$ ([`budget_slow`](../lean/Budget/Main.lean)).
* *An upper bound for every $\nu$.* $B(\nu)-CJ$ is at most a universal constant times $I_5^6\nu^{-5}$ ([`budget_order`](../lean/Budget/Main.lean)).
* *Where the bins are at a fixed $\nu$.* Every nearly best histogram with $\nu n^{1/3}$ bins has the same density of bins,
  given by a formula in $P'$ ([`bins_place`](../lean/Budget/OrderPlace.lean), [note](../notes/bin-budget.md#7-where-the-bins-are-6)).

**Very few bins** (Lean, [`few_knots`](../lean/FewKnots/Main.lean); short: [`few_edges`](../lean/Survey/Edges.lean)). *If $K\to\infty$ and $K/n^{1/3}\to0$, then* $K^2\,\mathbb E L_K\to\frac1{12}I_2^3$, *where* $I_2=\int|f'|^{2/3}$. *The best list of allowed edges with $K$ cells, fixed before the data, has the same limit.* The limit is joint in $n$ and $K$, so this is not a case of Theorem C. Without noise the formula is [known](#earlier-work).

### 3. Allowed edges fixed before the data

For cells with density $\rho$, about $\nu n^{1/3}$ of them, formula (1) is
$$B_{\rm edge}(\nu,\rho)=\int_0^1\theta f\,\varphi\bigl(\nu\rho/\theta\bigr).$$

**Theorem 5** (Lean, [`placed_critical_risk`](../lean/GridGeneral/PlacedLimit.lean), [`allowed_edges`](../lean/OneFormula/Main.lean), [note with numbers](../notes/placement.md); short: [`menu_limit`](../lean/Survey/Edges.lean)). *Let $f\in H^1[0,1]$ be a density, let $\rho$ be bounded below, and let $S$ be the ends of $m$ cells placed with density $\rho$, where $m/n^{1/3}\to\nu>0$. Then
$n^{2/3}\,\mathbb E L_S\to B_{\rm edge}(\nu,\rho)$.*

With $\rho=1$ this is the equal grid. If $f$ is not uniform the limit is above $CJ$, since $\varphi(r)>\varphi(2r)>C$ for every $r$
([`phi_double`](../lean/GridGeneral/BestStrict.lean), [`sharpC_lt_phi`](../lean/GridGeneral/BestStrict.lean)). Then exactly one $\rho$ minimizes $B_{\rm edge}$ ([`best_placement`](../lean/GridGeneral/BestMain.lean); short: [`best_menu`](../lean/Survey/Edges.lean)). It need not itself be bounded below.

**Theorem 6** (Lean, [`phi_limit`](../lean/PhiFinite/LawFinal.lean), [`lawC_pos`](../lean/PhiFinite/LawFinal.lean), [proof](../notes/phi-law-finite.md); short: [`menus_tail`](../lean/Survey/Edges.lean)).
*$\sqrt r\,(\varphi(r)-C)\to c_\varphi$ as $r\to\infty$, with $c_\varphi>0$.* The [order alone](../notes/mesh-excess.md) has shorter proofs, [below](../notes/wip/mesh-lower.md) and [above](../notes/wip/mesh-upper.md).

**Theorem 7** (Lean, [`menu_score_lower`](../lean/PhiFinite/LawFinal.lean), [`menu_score_attains`](../lean/PhiFinite/LawFinal.lean),
[`menu_score_unique`](../lean/PhiFinite/LawFinal.lean), [proof](../notes/score-knots.md)). *Let $f$ not be uniform. As $\nu\to\infty$, the least of $B_{\rm edge}(\nu,\rho)$ over all densities $\rho$ is*
$$CJ+c_\varphi I_{1/2}^{3/2}\nu^{-1/2}+o(\nu^{-1/2}).$$
*It is attained to this order by $\rho=(1-\nu^{-1/2})\rho_{1/2}+\nu^{-1/2}$, with $\rho_{1/2}\propto|f'|^{2/3}f^{1/3}$. Every fixed density other than $\rho_{1/2}$ has a strictly larger constant.*

The value is Theorem C with $p=\frac12$, and Theorem 6 is its first condition.

* *All sets of allowed edges.* No set of at most $\nu n^{1/3}$ points fixed before the data does better to this order, however uneven (Lean, [`menu_sharp`](../lean/MenuSharp/Main.lean), [proof](../notes/uneven-menus.md)). First $\nu$ is large, then $n$, for all sets at once.
  In the local model on a fine mesh, nearly best sets use nearly all the points that they may have (Lean, [`menu_count`](../lean/SmallClaims/MenuCount.lean)).
  They also have nearly equal gaps (Paper, [Corollary 2](../notes/uneven-menus.md#1-results), refereed by an AI agent).
* *Any number of allowed edges.* Equal $r$ is never best. If $f$ is not uniform and $\rho$ has the same $r$ wherever $f'\ne0$, then some $\rho'$ bounded below has $B_{\rm edge}(\nu,\rho')<B_{\rm edge}(\nu,\rho)$ (Lean, [`equal_not_best`](../lean/EdgePlaces/Short.lean), [idea](../notes/placement.md#4-proofs-for-a-general-curve)). So the edges of Kogure's bins are not the best allowed edges, for any $\nu$ (Lean, [`kogure_not_best`](../lean/EdgePlaces/Short.lean), if $\Theta<\infty$).
* *Unknown $f$.* The density of the edges can be estimated from the same sample at no cost to this order
  ([`menu_sample_sharp`](../lean/PhiFinite/LawFinal.lean)).
* *The constant.* $c_\varphi=2\beta\,\dfrac{-\zeta(1/2)}{\sqrt{2\pi}}\approx1.165\,\beta$, where $\beta$ measures how much the heights of neighbouring bins differ in the
  local model (Lean, [`lawC_eq_zeta`](../lean/PhiFinite/ConstZeta.lean)). [Cell ranges](../notes/constant-c.md#finer-grids-and-longer-windows) give $c_\varphi\approx0.153$, consistent with $0.152\pm0.005$ from point grids (Simulation). The bounds are
  $0.01005<c_\varphi<1.1652$ (Lean, [`lawC_between`](../lean/SmallConstant/Main.lean), [proof](../notes/constant-c.md#a-lower-bound-by-charging-every-change-of-slope)). The [averaged test](../notes/constant-c.md#averaging-the-bounded-test) and [Proposition 12](../notes/constant-c.md#an-explicit-gap-below-the-upper-bound) give $0.034318<c_\varphi<1.16475$ (Computer-assisted, [AI review](../reviews/histogram-constants.md#grid-correction-and-tracking)).

**More than $n^{1/3}$ edges.** With $m$ allowed edges the excess $\mathbb E(L_S-L_*)$ is at best of the order $(nm)^{-1/2}$ for $n^{1/3}\le m\le n$, and $m^{-1}$ for $m\ge n$. Equal grids have this order, and so has every set with gaps of order $\frac1m$. In detail, let $f\in H^1[0,1]$ be a density. There are $a,A>0$ and $n_0$, depending on $f$, such that for all sets $S\ni0,1$ fixed before the data:

* *Below* (Lean, [`menu_excess`](../lean/MenuOrder/Main.lean), [proof](../notes/many-knots-rate.md#55-the-proof-in-lean)). *If $f$ is not uniform, $n\ge n_0$, $m\ge n^{1/3}$, and $S$ has at most $m$ points besides $0,1$, then $\mathbb E(L_S-L_*)\ge a\min\{(nm)^{-1/2},m^{-1}\}$.*
* *Above* (Lean, [`menu_upper`](../lean/MenuOrder/Menus.lean), [proof](../notes/many-knots-rate.md#45-the-proof-in-lean)). *If $n\ge1$, $0<d\le n^{-1/3}$, and $S$ meets every closed interval of length $d$ in $[0,1]$, then $\mathbb E(L_S-L_*)\le A\min\{(d/n)^{1/2},d\}$.* The gaps may be uneven, and $f$ may be uniform.
  For an infinite $S$ the mean in Lean is 0 if $L_S$ is not integrable. That $L_S$ is measurable then is **Paper** ([proof](../notes/grid-excess-upper.md#6-uneven-deterministic-menus)).
* *Cases.* Both bounds for a finite set are [`menu_order`](../lean/MenuOrder/Menus.lean). The grid with $m$ equal cells is $d=\frac1m$ ([`grid_from_menu`](../lean/MenuOrder/Menus.lean), both bounds [`grid_order`](../lean/MenuOrder/Upper.lean)). The examples have $f=\frac12+x$.

### 4. Allowed edges chosen from the data

**Theorem 8** (Lean, [`knots_uniform`](../lean/SharpRisk/KnotRisk.lean), [proof](../notes/any-knots.md); short: [`any_fine_edges`](../lean/Survey/Oracle.lean)). *Let $f\in H^1[0,1]$ and let $d$ depend on $n$ with $d=o(n^{-1/3})$. There are $\varepsilon_n\ge0$, which may depend on the sample, with $n^{2/3}\,\mathbb E\varepsilon_n\to0$
such that, for all large $n$ and almost every sample, $L_S\le L_*+\varepsilon_n$ for **every** set $S\ni0,1$ that meets each interval of length $d$ in $[0,1]$.*

So the origin, spacing and range of a fine grid do not matter to first order, even if they are computed from the data. On the line the same holds if the gaps are $o(n^{-1/3})$ in the middle and
$O(n^{-1/3})$ in the tails ([`line_knots_uniform`](../lean/LineRisk/Risk.lean)). The number of bins, unlike the loss, does depend on the grid
([Theorem 6 there](best-partition.md#5-edges-on-a-grid)).

## Why

**The local model.** Near $x$ the density is almost a line with slope $f'$, and the counts behave like a Brownian motion $W$. A bin $I$ adds
$f'^2|I|^3/12$ of bias and $f(\Delta_IW)^2/(n|I|)$ of noise. Measure length in natural lengths $\ell(x)$. Then both constants disappear, and
each stretch of length one costs, on average, the same number
$$C=\lim_{T\to\infty}\frac1T\,\mathbb E\min_{\text{partitions of }[0,T]}\sum_I\Bigl(\frac{|I|^3}{12}+\frac{(\Delta_IW)^2}{|I|}\Bigr).$$
Changing back gives the factor $\theta f\,n^{-2/3}$. Bins fixed before the data have $\mathbb E(\Delta_IW)^2/|I|=1$, so a bin of length $h$ costs $h^2/12+1/h$ per unit, with minimum $C_{\rm fix}$ at
$h=\sqrt[3]6$. Hindsight picks bins where $\Delta_IW$ happens to be small.

**Why few bins do.** Fitting $W$ by its chords leaves a curve that $W$ crosses many times, as a Brownian path crosses a level. Adding
edges at the crossings lowers the bias and adds no noise. About $x^{-1/2}$ gaps between crossings, per unit of length, are longer than $x$, and a gap of length $x$ saves about $x^3$. At a price $s$ per bin we drop those shorter than $s^{1/3}$, and keep $r\approx s^{-1/6}$ bins per unit. So the excess without the price is of order $r\,s=r^{-5}$.

**Why many edges are needed.** At a few of the edges the fitted curve has a kink, and $W$ only touches it there. An edge that is
off by $x\approx1/r$ misses $W$ by about $\sqrt x$, and the cost grows in proportion. This is the order $r^{-1/2}$. The factor $-\zeta(1/2)/\sqrt{2\pi}$ is the mean amount by which the maximum of a Brownian motion exceeds its maximum over whole times.
A budget for the bins drops only small bins. A list of allowed edges moves every edge, the important ones too.

**From the model to samples.** The Lean proof of Theorem 1 cuts $[0,1]$ into blocks of a few natural lengths and uses the central limit theorem in each ([route](../notes/sharp-risk-lean.md#1-the-route)). It defines $C$ without Brownian motion. That $C$ is the limit above is [`sharpC_brownian`](../lean/BrownianC/Main.lean).

## Open

* A rate in Theorem 1, and the next term. See [the open problems](../open-problems.md#8-how-large-must-n-be).
* **Free bins fixed before the data, on $[0,\infty)$ and $\mathbb R$.** Is the limit again $0.8255J$, for $H^1$ and for bounded variation? On $[0,1]$ it is proved. An AI agent's sketch says yes (**Conjecture**, not written out). *Lower bound:* the local bound of the proof on $[0,1]$ is pointwise, and $(f|f'|)^{2/3}$ is integrable on the line. *Upper bound:* use the theorem for $[0,1]$ on $[-A,A]$, rescaled. From $A$ outwards, cut a new bin $I$ when the squared bias $\int_I(f-\bar f_I)^2$ reaches $\bar f_I/n$. By Hölder's inequality these bins cost at most a constant times $n^{-2/3}$, and the constant tends to $0$ as $A\to\infty$.
* The constant when $n$ and the number $m$ of edges grow together, $n^{1/3}\ll m$. Only the order is known.
* Is equal spacing of the allowed edges best in the local model at every $r$, and not only as $r\to\infty$? Then $\varphi$ would be convex and decreasing ([more](../open-problems.md#6-are-equally-spaced-edges-best)).
* Is $\varphi$ decreasing in any case? Only $\varphi(2r)<\varphi(r)$ is known (Lean, [`phi_double`](../lean/GridGeneral/BestStrict.lean)).

The values of $C$, $c_\varphi$, $c_P$ and the constant $\kappa$ of the [number of bins](best-partition.md#1-the-number-of-bins) come from simulation. For $C$ there are [proved bounds](#1-the-least-loss). Shorter proved intervals are [not planned](../../THREADS.md#drop).

## Earlier work

*Taken from the older notes and the [reading list](../../literature/README.md), which come from targeted searches.*

The classical results fix the bins before averaging over samples. For equal bins Freedman and Diaconis (1981), Theorem 1.7, have our limit under our condition, $f$ absolutely continuous with $f$ and $f'$ square integrable. Scott (1979) derives it for two bounded derivatives.
Kogure (1987) has partitions that vary with $x$, for smoother $f$. Birgé (1989) has $4^{1/3}\ell(x)$ as the best bin width for [$L^1$ loss](../../literature/taut-string.md). The density $|f'|^{2/3}$ for few edges is that of best approximation by step functions.
Barrow and Smith ([1978](https://doi.org/10.1090/qam/508773)) have it (Theorem 3, p. 302) and the error $\frac1{12}I_2^3$ (Theorem 2, p. 300) for splines of any order $k$ and $f\in C^k[0,1]$. Step functions are $k=1$. For them [Burchard and Hale (1975)](https://doi.org/10.1016/0021-9045%2875%2990084-2) have the error for every absolutely continuous $f$ (Theorem 1.1, p. 129, with $n=1$ and $p=2$ there). An oracle for the loss of each sample is common in model selection, see
Celisse (2014), Lerasle (2012) and Arlot and Lerasle (2016), over families of polynomial size. Birgé allows all subsets of a grid, and
bounds the risk without a sharp constant. A [separate check](../../literature/irregular-count/README.md) covers the number of bins.

**Free knots for a Brownian path** are the closest problem to the one behind $C$. [Creutzig, Müller-Gronbach and Ritter (2007)](https://arxiv.org/abs/math/0612313) approximate the path by $k$ polynomial pieces, with knots chosen from the path. In the sup norm they have a sharp constant, in $L_p$ with $p<\infty$ two bounds.
[Kon and Plaskota (2005)](https://doi.org/10.1016/j.jco.2004.11.001) have the order in the sup norm, and [Creutzig and Lifshits (2008)](https://doi.org/10.1007/978-3-540-74496-2_10) have it for fractional Brownian motion ([theorems and pages](../../literature/trees-and-hindsight.md)).
There the path is the target and $k$ is given. Here the path is the noise, and the number of bins is free. No change of units turns one into the other.
[Kabluchko and Lifshits (2015)](https://arxiv.org/abs/1506.08369), Theorem 3.1, solve the smoothing problem from which our [bounds on $C$](../notes/brownian-constant.md#3a-two-bounds-from-smoothing-the-path) start. They have no partitions.

A [targeted check](../../literature/trees-and-hindsight.md) found no source for $C$, for the threshold $n^{1/3}$ over all partitions, or for the exponents $5$ and $\frac12$. That does not show that they are new.
