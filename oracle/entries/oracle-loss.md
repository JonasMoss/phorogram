# The best partition for the sample

*Written by an AI agent. No human has read this. The literature check is not done, so nothing here is claimed to be new.*

## The answer

Suppose the density $f$ and the sample are both known, and a histogram may have its bin edges
anywhere. The heights are still the usual ones, computed from the counts. How small can the squared error be, and
what does it take to get there?

**All the answers have one form.** Measure length in [natural lengths](#natural-lengths), the distance over which the change in $f$ stands out from the noise. Then every density looks the same,
and an oracle is described by one curve: its least loss per natural length, when it has $r$ bins, or allowed edges, per natural length. The curves differ only in what must be fixed before the data.

| Fixed before the data | Least loss per natural length | How fast it is reached |
|:--|:--|:--|
| All bins | $0.826$ | at $r\approx0.55$. More bins make it worse |
| **Allowed edges**, a list made before the data | $C\approx0.220$ | slowly, the excess is of order $r^{-1/2}$ |
| Only the number of bins | $C$ | fast, the excess is of order $r^{-5}$ |
| Nothing | $C$ | |

* **The gain is a constant factor.** The rate is $n^{-2/3}$ in all four rows. For nonuniform densities in $H^1[0,1]$,
  hindsight is worth more than 4.046 times the sample size asymptotically (Lean), and more than 6.45 times (Computer-assisted). Simulations suggest about 7 times.
* **Hindsight needs few edges, in precise places.** Two freely placed bins per natural length are within one percent of the best. Four allowed edges per natural length cost 61 percent, and 1000 still cost about 2 percent (Simulation).
* **The curve also says where the edges should go.** The best density of edges is $|f'|^{2/3}$ times a power of $f$, and [one lemma](#where-the-edges-go) finds the power from how fast the curve falls.

![Loss per unit of length against the number of bins or allowed edges.](oracle-loss.svg)

*Loss per natural length, in the local model of [Why](#why). Simulation, except the curve for bins fixed before the data.
Data and code: [fewbins](../sim/fewbins/entry_figure.py), [placement](../sim/placement/README.txt).*

## Setting

Names after *short:* are readable restatements of the theorems in Lean, collected in [one folder](../lean/Survey/README.md).

A sample of size $n$ comes from a density $f$ on $[0,1]$. A histogram $H$ has a finite partition into
bins $I$ and heights $N_I/(n|I|)$, where $N_I$ is the number of observations in $I$. Its loss is $L(H)=\int_0^1(H-f)^2$.

* $L_*$ is the infimum of $L$ over all partitions. The partition may depend on $f$ and on the sample. A best one need not exist.
* $L_K$ is the infimum over partitions with at most $K$ bins, also chosen after the data.
* $L_S$ is the infimum over partitions with all edges in a set $S\ni0,1$. Unless we say otherwise, these **allowed edges** are fixed before the data.

Always $f\in H^1[0,1]$: it is absolutely continuous with $\int f'^2<\infty$. Zeros and flat pieces are allowed. *Not uniform* means
that $f$ is not constant on $[0,1]$. For the uniform density $L_*=0$, with one bin.

Write $\theta=(f'^2/f)^{1/3}$, with $\theta=0$ where $f'=0$ or $f=0$. One family of integrals does all the work:
$$J=\int_0^1(f|f'|)^{2/3}=\int_0^1\theta f,\qquad I_p=\int_0^1\theta f^{1/(1+p)},\qquad \Theta=\int_0^1\theta.$$
$CJ$ is the limit of $n^{2/3}L_*$. [The lemma below](#where-the-edges-go) shows that $I_p$ is the price of having few edges when the excess loss falls like $r^{-p}$. $J$ and $\Theta$ are the ends of the family, $p=0$ and $p=\infty$.
The [table of symbols](../README.md#symbols) is the same for all entries.

Every theorem below that is marked Lean, and asks that $f$ is not uniform, applies to $f(x)=\frac12+x$. Lean has that it is in $H^1[0,1]$
([`density_h1`](../lean/H1Counts/Public.lean)) and not uniform ([`linear_nonuniform`](../lean/StatementAudit.lean)).

## Natural lengths

*How to think about the numbers of bins below.* A **natural length** is how far one must walk along the axis before the change in $f$ stands out from the noise. In a much shorter bin the data cannot
tell that $f$ has moved. In a much longer one a flat bar is clearly a bad fit. It is the resolution of the sample at that place.

**The formula.** Over a bin of width $h$ the density rises by about $|f'|h$, and the height of the bar has the standard error $(f/(nh))^{1/2}$. They are equal at
$$\ell(x)=\Bigl(\frac{f}{nf'^2}\Bigr)^{1/3}=\frac1{\theta(x)\,n^{1/3}}=\bigl(4n\,(\sqrt f)'^2\bigr)^{-1/3}.$$
So there are $\theta(x)n^{1/3}$ natural lengths per unit of $x$, and $\Theta\,n^{1/3}$ on $[0,1]$.

**Why they are not equal.** They depend on the slope and on the noise. For $f(x)=2x$ the slope is the same everywhere, but the noise is not. Take $n=1185$, so that there are 20 natural lengths, and bins of width $0.05$:

| Near | $f$ | Expected observations | Rise of $f$ | Standard error of the height | Natural length |
|:--|--:|--:|--:|--:|--:|
| $x=0.1$ | 0.2 | 12 | 0.10 | 0.06 | 0.035 |
| $x=0.9$ | 1.8 | 107 | 0.10 | 0.17 | 0.072 |

The bar on the right has more observations and still a larger error. A count of 107 varies by about $\sqrt{107}$, a count of 12 only by about $\sqrt{12}$. So on the right one needs a longer bin to see the same rise.

* The natural length measures how fast $\sqrt f$ changes. They are all equal if $\sqrt f$ is linear, as for $3x^2$.
* Where $f$ is flat the natural length is infinite. There is nothing to resolve, and one bin is enough.

**Bins per natural length.** If $\nu n^{1/3}$ bins, or allowed edges, have density $\rho$ on $[0,1]$, there are
$$r(x)=\nu\rho(x)/\theta(x)$$
of them per natural length at $x$. The budget $\nu$ can be set without knowing $f$, so the theorems use it. $r$ makes densities comparable. The same $\nu$ is generous for a flat density and
stingy for a steep one: $\Theta=1.02$, $1.89$ and $2.29$ for $\frac12+x$, $2x$ and $3x^2$.

## One formula

**Every natural length weighs $f/n$.** The noise of a bin of width $h$ is $\frac f{nh}\cdot h=\frac fn$, whatever its width. So if an oracle has the least loss $\psi(r)$ per natural length, measured in units of $f/n$, then
$$n^{2/3}L\approx\int_0^1\theta f\,\psi(r(x))\,dx,\qquad\theta f=(f|f'|)^{2/3}.\tag{1}$$
What the oracle may do after seeing the data decides $\psi$, and nothing else depends on it. $\psi$ comes from the [local model](#why), where neither $f$ nor $n$ is left.

| Oracle | Curve $\psi$ | Few edges | Many edges | (1) as a theorem |
|:--|:--|:--|:--|:--|
| All bins fixed before the data | $r+\frac1{12r^2}$ | $\frac1{12r^2}$ | grows like $r$, best at $r=6^{-1/3}$ | [the best such bins](#1-the-least-loss) |
| Allowed edges | $\varphi(r)$ | $\frac1{12r^2}$ | $C+c_\varphi\,r^{-1/2}$ | [Theorems 5 and 6](#3-allowed-edges-fixed-before-the-data) |
| At most so many bins | $E(r)$ | $\frac1{12r^2}$ | $C$ plus order $r^{-5}$ | [Theorems 3 and 4](#2-how-many-bins-are-needed) |
| No restriction | $C$ | | | [Theorem 1](#1-the-least-loss) |

(1) is a summary. The theorems have the exact statements, with their conditions and the order of the limits.

**Why it is always the same formula.** Let a local problem cost $c(a,b,s)$ per unit of $x$, at slope $a$, density $b$ and with $s$ of some resource per unit of $x$. Say that it *has the curve* $\psi$ if, for $a,b,s>0$ and with $\theta=(a^2/b)^{1/3}$, $c(a,b,s)=\theta b\,\psi(s/\theta)$.

**Lemma** (Lean, [`one_formula`](../lean/OneFormula/Basic.lean)). *Let $f\in H^1[0,1]$ be a density, let $c$ have the curve $\psi$, let $s(x)>0$ for almost every $x$, and let $c(|f'|,f,s)$ be integrable. Then*
$$\int_0^1c(|f'|,f,s)=\int_0^1\theta f\,\psi(s/\theta)+\int_{f'=0}c(0,f,s).$$

The last term is what a rule loses where $f$ is flat and there are no natural lengths. The proof is a change of units. So the limits below are one statement with different curves
(Lean, all in [OneFormula](../lean/OneFormula/Main.lean), each from the theorem with its limit).

| Rule | Curve | At $x$ it is taken at | Flat pieces add | Lean |
|:--|:--|:--|:--|:--|
| Best partition for the sample | $C$ | | 0 | [`free_oracle`](../lean/OneFormula/Main.lean) |
| Best bins fixed before the data | $C_{\rm fix}$ | | 0 | [`best_fixed`](../lean/OneFormula/Main.lean) |
| $\nu n^{1/3}$ fixed bins with a density $\rho\ge\rho_0>0$ | $r+\frac1{12r^2}$ | $r=\nu\rho/\theta$ | $\nu\int_{f'=0}f\rho$ | [`fixed_bins`](../lean/OneFormula/Main.lean) |
| Allowed edges, $\nu n^{1/3}$ cells with a density $\rho\ge\rho_0>0$ | $\varphi(r)$ | $r=\nu\rho/\theta$ | 0 | [`allowed_edges`](../lean/OneFormula/Main.lean) |
| A price $t$ per bin, or per [run](freedom.md#2-runs) | $P(s)$, or $U(s)$ | $s=t/f$ | 0 | [`priced_bins`](../lean/OneFormula/Main.lean), [`priced_runs`](../lean/OneFormula/Main.lean) |
| At most $\nu n^{1/3}$ bins | $E(r)$ | the best $r$ with $\int\theta r\le\nu$ | 0 | [`bin_budget`](../lean/OneFormula/Main.lean) |
| [Least width](width-and-price.md#1-width-of-order-n-13) $cn^{-1/3}$ and a price $\lambda$ | $R(\delta,\lambda)$ | $\delta=c\,\theta$ | $\frac{\mathcal C(0,\lambda)}c\int_{f'=0}f$ | [`least_width`](../lean/OneFormula/Main.lean) |
| [Taut string](taut-string.md#1-the-constant), $f$ piecewise monotone | $G$ | | 0 | [`taut_string`](../lean/OneFormula/Main.lean) |

* *What really uses the lemma:* the two rows with a density $\rho$, and the least width. For one number $\psi=K$ the formula is $KJ$ and there is nothing to prove. With a price the loss includes the price, and the natural unit of the price is $f$, not $\theta$.
* *A budget of $\nu n^{1/3}$ runs* has the limit $\sup_{t\ge0}\bigl(\int\theta f\,U(t/f)-\nu t\bigr)$ ([`run_budget`](../lean/OneFormula/Main.lean)). For $f$ not uniform this is again the row for bins, with the curve $\sup_{s\ge0}(U(s)-rs)$ in place of $E(r)$ (Lean, [`runs_leastLoss`](../lean/EdgePlaces/EndBudgets.lean)).
* *Not covered:* [greedy splitting](greedy.md#2-the-constant), where no limit is proved.

With few edges the bias decides alone, and seeing the data does not help. So the three curves start together. For $\psi=\varphi$ and $\psi=E$, $\frac1{12r^2}\le\psi(r)\le r+\frac1{12r^2}$ (Lean, [`phi_ge`](../lean/GridGeneral/BestPhi.lean), [`phi_le`](../lean/GridGeneral/BestPhi.lean), [`curve_bounds`](../lean/SmallClaims/Curve.lean); short: [`curves`](../lean/Survey/Edges.lean)).
With many bins $r^5(E(r)-C)\to\frac{5^5}{6^6}c_P^6$ (Lean, [`curve_end`](../lean/SmallClaims/Curve.lean)), with $c_P$ from [Theorem 4](#2-how-many-bins-are-needed).

**What hindsight buys, step by step.** Start with the best bins fixed before the data, $r=6^{-1/3}\approx0.55$.

| Allowed after seeing the data | Loss per natural length | |
|:--|--:|:--|
| Nothing | 0.826 | exact |
| Drop some of the edges | 0.76 | Simulation, [placement](../notes/placement.md#1-placement) |
| Move the edges freely, same number of bins | about 0.41 | Simulation, between the values below |
| Also use more bins | 0.220 | Simulation |

Most of the gain comes from moving edges. In numbers, the curve for freely placed bins is

| $r$ | 0.39 | 0.53 | 0.76 | 1.0 | 1.33 | 1.7 | 2.2 | $\infty$ |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|
| $E(r)$ | 0.664 | 0.425 | 0.296 | 0.250 | 0.231 | 0.224 | 0.221 | $C\approx0.220$ |

*Simulation, [note](../notes/string-budget.md#4-the-trade-off-curve).* The [taut string](taut-string.md#3-compared-with-other-histograms) has $r\approx1.33$ and costs $0.664$. It has enough bins, in bad places.

![Natural lengths, bins per natural length and their cost](../notes/bins-per-length.png)

*For $f(x)=2x$. The bins are drawn evenly, but the best ones are irregular, and that is where the gain comes from. The curve is $E(r)$ and joins simulated values. Code: [picture.py](../sim/string-budget/picture.py).*

### Where the edges go

With a limited number of edges, where should they be? The last edge must be worth the same everywhere, so $f\,|\psi'(r)|$ is constant. If the excess is a power of $r$, one inequality gives the whole answer.

**Lemma** (Lean, [`edges_lower`](../lean/EdgePlaces/Power.lean) and [`best_edges`](../lean/EdgePlaces/Power.lean); short: [`best_density`](../lean/Survey/Edges.lean)). *Let $f\in H^1[0,1]$ be a density that is not uniform, $p>0$, $\nu>0$ and $I_p<\infty$. Among all $\rho\ge0$ on $[0,1]$ with $\int\rho=1$, the least value of $\int\theta f\,r^{-p}$ with $r=\nu\rho/\theta$ is*
$$\nu^{-p}I_p^{1+p},\qquad\text{at}\quad\rho_p=\frac1{I_p}\,\theta f^{1/(1+p)}=\frac1{I_p}\,|f'|^{2/3}\,f^{\frac1{1+p}-\frac13}.$$
*Every other $\rho$, up to sets of measure zero, has a larger value.*

Where $\theta=0$ there is no loss, whatever $\rho$ is. Where $\theta>0$ and $\rho=0$ the loss is infinite. $I_p$ is finite if $p\le2$ or if $f$ is bounded below by a positive number ([`edgeInt_le_two`](../lean/EdgePlaces/Power.lean), [`edgeInt_of_pos`](../lean/EdgePlaces/Power.lean)). If $I_p=\infty$, every $\rho$ has infinite loss.

*Proof.* Hölder's inequality with the exponents $1+p$ and $(1+p)/p$ gives
$$I_p=\int(\theta f\,r^{-p})^{\frac1{1+p}}\,(\theta r)^{\frac p{1+p}}\le\Bigl(\int\theta f\,r^{-p}\Bigr)^{\frac1{1+p}}\nu^{\frac p{1+p}},$$
since $\int\theta r\le\nu$. There is equality only when $r\propto f^{1/(1+p)}$. $\square$

| Situation | $p$ | Best density of edges | Least excess, or loss if few | Theorem |
|:--|--:|:--|:--|:--|
| Few bins, any oracle | $2$ | $\lvert f'\rvert^{2/3}$ | $\frac1{12}\,\nu^{-2}I_2^3$ | [Very few bins](#2-how-many-bins-are-needed) |
| Many allowed edges | $\frac12$ | $\lvert f'\rvert^{2/3}f^{1/3}$ | $c_\varphi\,\nu^{-1/2}I_{1/2}^{3/2}$ | [Theorem 7](#3-allowed-edges-fixed-before-the-data) |
| Many bins, placed freely | $5$ | $\lvert f'\rvert^{2/3}f^{-1/6}$ | $\frac{5^5}{6^6}c_P^6\,\nu^{-5}I_5^6$ | [Theorem 4](#2-how-many-bins-are-needed) |
| All bins fixed, any number | | $\lvert f'\rvert^{2/3}f^{-1/3}$ | none | [the best such bins](#1-the-least-loss) |

The second and third rows are one theorem.

**Theorem (long budgets)** (Lean, [`ends_limit`](../lean/EdgePlaces/Ends.lean)). *Let $C\ge0$, $c>0$, $p>0$, and let $\psi$ satisfy*

* *$r^p(\psi(r)-C)\to c$ as $r\to\infty$,*
* *$\inf_{r\le R}\psi>C$ for every $R$, and*
* *$\psi(r)-C\le A(r^{-p}+r^{-2})$ for all $r>0$ and some $A$.*

*Let $f\in H^1[0,1]$ be a density with $I_p<\infty$. Then, with the infimum over all $\rho\ge0$ with $\int\rho=1$,*
$$\nu^p\Bigl(\inf_\rho\int\theta f\,\psi(r)-CJ\Bigr)\to c\,I_p^{1+p}\qquad(\nu\to\infty).$$
*If $I_p=\infty$, the excess over $CJ$ is of larger order than $\nu^{-p}$* ([`ends_slow`](../lean/EdgePlaces/Ends.lean)).

*Idea.* Below, charge the right price for each edge and minimize at each $x$. Above, use $\rho_p$, mixed with a little of the uniform density if $p<2$. [Proof](../simplify/few-theorems.md#few-edges-one-computation). The cases in Lean are [menus](../lean/EdgePlaces/EndMenus.lean) (`menus_least`), [bins](../lean/EdgePlaces/EndBudgets.lean) (`bins_end`) and [runs](../lean/EdgePlaces/EndBudgets.lean) (`runs_end`, [Theorem 6 on freedom](freedom.md)). For bins and runs $\psi(r)=\sup_{s\ge0}(P(s)-rs)$, where $P(s)$ is the least loss when each costs $s$. No human has read this.

In the last row edges are not scarce. Each place takes the same best $r$, so $\rho\propto\theta$, as for $p\to\infty$. A [script](../sim/placement/one_formula.py) checks the other rows for $f=2x$.

* *The power of $f$ says how quickly extra edges stop being useful.* Allowed edges stay useful for long, and are best spent where $f$ is large, since the loss weighs more there. Extra free bins soon stop being useful, so every place gets about as many as it can use.
* *For free bins the placement hardly matters.* If $f$ doubles, $r$ grows by 12 percent. At $r=1.33$ the best sharing lowers the loss by at most about 2 percent for the three densities above (Simulation, [table](../notes/string-budget.md#6-why-the-places-are-bad)).
* *The powers of $f$ come from the loss.* With $\int(H-f)^2/f$ all natural lengths weigh the same, and the same $r$ everywhere is best. The next theorem makes this exact.

**Theorem (other weights)** (Lean, [`oracle_weighted`](../lean/LossWeight/Main.lean) and [`budget_weighted`](../lean/LossWeight/Main.lean)). *Let $f\in H^1[0,1]$ be a density, and let $v$ be continuous and positive on $[0,1]$. Then the least value over all histograms satisfies*
$$n^{2/3}\inf_H\int_0^1v\,(H-f)^2\;\to\;C\int_0^1v\,(f|f'|)^{2/3}\qquad\text{in mean and almost surely.}$$
*With at most $\nu n^{1/3}$ bins, $\nu>0$, the limit is $\sup_{t\ge0}\bigl(\int_0^1v\,(f|f'|)^{2/3}P(\frac t{vf})\,dx-\nu t\bigr)$, in the same two senses.*

**The weight $1/f$** (Lean, [`chi_oracle`](../lean/LossWeight/Main.lean), [`chi_budget`](../lean/LossWeight/Main.lean), [`chi_budget_value`](../lean/LossWeight/Main.lean) and [`chi_share`](../lean/LossWeight/Main.lean)). *Let also $f>0$ on $[0,1]$. For $\int(H-f)^2/f$ the first limit is $C\,\Theta$. If $f$ is not uniform, then $\Theta>0$ ([`theta_pos`](../lean/LossWeight/Main.lean)) and the second is $\Theta\,E(\nu/\Theta)$. This is the least value of $\int\theta E(r)$ over all $r\ge0$ with $\int\theta r\le\nu$, and the constant $r=\nu/\Theta$ attains it.*

*Idea.* On a short block $v$ is nearly a constant $w$. There $w$ times the loss plus $t$ for each bin is $w$ times the squared error with the price $t/w$. So the proof for $v=1$ works on each block, and the blocks add up. The limit with a price may have corners in $t$ when $vf$ is constant on a set, as for $v=1/f$. Then $v$ is replaced by $v(1+ax)$ with a small $a$, for which there are none. No human has read this. The likelihood loss is not covered.

**Theorem (other weights, bins fixed before the data)** (Lean, [`placed_weighted`](../lean/LossWeight/Placed.lean), [`placedW_ge`](../lean/LossWeight/PlacedBest.lean) and [`placedW_eq_iff`](../lean/LossWeight/PlacedBest.lean)). *Let $f$ and $v$ be as in the theorem above. Let $\rho$ be a density on $[0,1]$ with $\rho\ge c>0$ almost everywhere. Place $K$ bins so that each holds the share $\frac1K$ of $\int\rho$, and let $K/n^{1/3}\to x>0$. Then*
$$n^{2/3}\,\mathbb E\int_0^1v\,(H-f)^2\;\to\;\int_0^1v\,\Bigl(\frac{f'^2}{12\,x^2\rho^2}+x f\rho\Bigr)\;\ge\;\frac3{2\cdot6^{1/3}}\int_0^1v\,(f|f'|)^{2/3}.$$
*There is equality exactly when $f'^2=6f\,(x\rho)^3$ almost everywhere. This condition does not contain $v$: a number and places that attain the bound for one weight do so for every weight.*

**The weight $1/f$ and a given number of bins** (Lean, [`chi_placed`](../lean/LossWeight/PlacedBest.lean), [`chi_places_ge`](../lean/LossWeight/PlacedBest.lean), [`chi_places_eq_iff`](../lean/LossWeight/PlacedBest.lean), [`chi_theta_placed`](../lean/LossWeight/PlacedBest.lean) and [`chi_places_near`](../lean/LossWeight/PlacedBest.lean)). *Let also $f>0$ on $[0,1]$, and let $f$ not be uniform. For $\int(H-f)^2/f$ the limit is $\frac1{12x^2}\int\theta^3\rho^{-2}+x$. For each $x$ this is at least $\frac{\Theta^3}{12x^2}+x$, with equality exactly when $\rho=\theta/\Theta$ almost everywhere. If $\theta\ge c>0$ almost everywhere, this $\rho$ is allowed and attains the value. If not, some allowed $\rho$ come as close to it as one likes.*

*Idea.* The bins are short, so on each one $v$ is within a factor $1+\delta$ of its value at the left end. That leaves the bias and the noise of each bin, with these values as weights. For $1/f$ the noise is $x$ wherever the bins are, so only the bias depends on $\rho$, and $\theta^3\rho^{-2}\ge3\Theta^2\theta-2\Theta^3\rho$. For $v=1$ the noise does depend on $\rho$, and $\theta/\Theta$ is best only at the best number $x=6^{-1/3}\Theta$ (Paper, by Lagrange multipliers, not refereed). No human has read this. The [examples](../lean/LossWeightCheck.lean) for both theorems have $f=\frac12+x$.

## Results

### 1. The least loss

**Theorem 1** (Lean, [`oracle_tendsto`](../lean/SharpRisk/Main.lean) and [`oracle_loss_ae`](../lean/AlmostSure/OracleLoss.lean); short: [`oracle_loss`](../lean/Survey/Oracle.lean)).
*There is a universal constant $C>0$ such that for every density $f\in H^1[0,1]$*
$$n^{2/3}L_*\;\to\;CJ\qquad\text{in mean and almost surely.}$$

**Using the sample alone** (Lean). A histogram fitted to a cross-validated linear spline has the same almost sure limit for every $f\in H^1[0,1]$ ([`data_driven_ae`](../lean/SplineSure/Rule.lean)). See [Matching the oracle from the sample](attainment.md).

**On the line and with jumps** (Lean; short: [`jumps`](../lean/Survey/Domains.lean), [`unbounded`](../lean/Survey/Domains.lean)). The limit in mean holds for every density in $H^1(\mathbb R)$
([`line_sharp_risk`](../lean/LineRisk/Risk.lean)) and in $H^1[0,\infty)$ ([`half_sharp_risk`](../lean/HalfRisk/Risk.lean)). It also holds for every
density of bounded variation on $\mathbb R$, where $f'$ is the derivative almost everywhere
([`lineOracleLimit`](../lean/JumpRisk/Line/Main.lean), [note](../notes/bounded-variation.md)). So a jump costs nothing to first order. There is no
condition on the tails, and the integral is finite in all these cases.

**The constant.** $C$ is the least loss per unit of length in the local model below. What is known:

| Statement | Status |
|:--|:--|
| $0.11826<C<0.32509$ | Lean, [`sharpC_between`](../lean/BrownianRange/Main.lean). [Smoothing bounds](../notes/brownian-constant.md#3a-two-bounds-from-smoothing-the-path) |
| $0.172709<C<0.238192$ | Computer-assisted. [Moving contacts](../notes/brownian-constant.md#3i-a-second-derivative-from-moving-contacts), the [bin test](../notes/brownian-constant.md#3j-a-test-using-both-ends-of-the-bin) and the [two-time comparison](../notes/brownian-constant.md#3k-comparing-two-times) have an [independent AI review](../reviews/histogram-constants.md#moving-contacts-and-the-bin-test). The [recursive upper bound](../notes/brownian-constant.md#3m-following-one-chain-of-hull-contacts) has a [full AI review](../reviews/upper-constant-referee.md) of the proof, the rounding and the numbers |
| $C$ is the limit for Brownian motion in [Why](#why), also when the first and the last bin pay no noise. For every length, the mean cost per unit is at least $C$, and at most $C$ if the two end bins pay no noise | Lean, [`sharpC_brownian`](../lean/BrownianC/Main.lean), [`sharpC_brownian_open`](../lean/BrownianC/Main.lean), [`sharpC_bracket`](../lean/BrownianC/Main.lean); short: [`constant`](../lean/Survey/Oracle.lean) |
| $C<C_{\rm fix}=\frac3{2\sqrt[3]6}\approx0.8255$, the constant of the best bins fixed before the data | Lean, [`constant_gap`](../lean/Information/Spread.lean) |
| $C\approx0.220$ | Simulation. [Cell ranges](../notes/constant-c.md#finer-grids-and-longer-windows) give $0.21993$ (sampling SE $0.000071$) with a linear extrapolation. [Point grids](../notes/brownian-constant.md) give $0.2197\pm0.0005$. Both involve judgment. |
| $C<0.237763$ at one-sided error probability $10^{-12}$ | Simulation. [Supporting slopes](../notes/brownian-constant.md#3l-integrating-the-supporting-slopes) under the independent uniform seed model. Awaiting independent review. |
| $0.21743\le C\le0.22216$ with 95 percent confidence under ideal sampling, no extrapolation | Simulation. [Paired confidence limits](../notes/brownian-constant.md#paired-confidence-limits-without-extrapolation) include grid and boundary errors. An AI agent [reviewed coverage and the slope sweep](../reviews/histogram-constants.md#paired-confidence-limits-and-slope-sweep). |
| The bias is $\frac13$ of $C$ and the noise $\frac23$, for all partitions of long intervals with mean cost per length tending to $C$ | Lean, [`cost_shares`](../lean/SharpRisk/Shares.lean), in the local model on a mesh. Idea: [scaling argument](../notes/brownian-constant.md#1-existence-bounded-boundary-error-and-a-scaling-identity) |
| The same shares for a sample. Let $f\in H^1[0,1]$, and choose bins from the sample with loss at most $L_*+\tau_n$, where $n^{2/3}\tau_n\to0$. Then $n^{2/3}$ times the mean bias tends to $\frac13CJ$, and $n^{2/3}$ times the mean noise to twice this. The bins must be chosen measurably, among countably many partitions | Lean, [`near_shares`](../lean/BiasShare/Main.lean); short: [`shares`](../lean/Survey/Oracle.lean). Such bins exist for every such $f$ ([`exists_near`](../lean/BiasShare/Main.lean)). It is enough that the risk is least to first order ([`loss_shares`](../lean/BiasShare/Main.lean)) |

[One command](../sim/constc/README.md#verify-the-bounds) checks the numerical
certificates for $C$, the grid correction $c_\varphi$ and the sample-size comparison below.

**Before and after the data** (Lean, [`fixed_tendsto`](../lean/Information/BestFixed.lean), [`sample_factor`](../lean/Information/SampleFactor.lean); short: [`fixed_bins`](../lean/Survey/Oracle.lean), [`more_observations`](../lean/Survey/Oracle.lean)). Let the partition depend on $f$ and $n$ but not on the sample, with any number of bins.
*For every density $f\in H^1[0,1]$, $n^{2/3}\inf_\pi\mathbb E\,L(H_\pi)\to C_{\rm fix}J$* (classical for smoother $f$). For nonuniform $f$ the ratio of the two limits is $C/C_{\rm fix}$, the same for all $f$, and
about $0.27$ (Simulation, as $C$). In terms of sample size, let $N(n)$ be the least $N\ge1$ at which the best partition fixed in advance does as well with $N$
observations as hindsight does with $n$:
$$N(n)=\min\Bigl\{N:\ \inf_{\pi\text{ fixed}}\mathbb E_N\,L(H_\pi)\le\mathbb E_n\,L_*\Bigr\},\qquad \frac{N(n)}n\to\Bigl(\frac{C_{\rm fix}}C\Bigr)^{3/2}\approx7.3 .$$
Here $\mathbb E_n$ is the mean over samples of size $n$, and $f$ is known in both cases. The limit holds for every nonuniform $f\in H^1[0,1]$, since the integral cancels, and it equals $3/(4C^{3/2})>1$ (Lean).
The bounds on $C$ give $4.046<3/(4C^{3/2})<18.45$ for this factor, so $N(n)/n$ lies in this range for all large $n$ (Lean, [`factor_between`](../lean/BrownianRange/Main.lean), [`hindsight_between`](../lean/BrownianRange/Main.lean)). The sharper bounds on $C$ give $6.45<3/(4C^{3/2})<10.45$ (Computer-assisted). The value 7.3 is a simulation estimate.

*The best fixed bins* have length $6^{1/3}\ell(x)$, that is $r=6^{-1/3}$ everywhere (classical, Kogure). Lean covers bins placed by a density
$\rho\ge c>0$, about $xn^{1/3}$ of them with $x$ fixed. They have the best limit exactly when $f'^2=6f(x\rho)^3$ almost everywhere, which is this length
([`kogure_attains`](../lean/FixedPlaces/Main.lean), [`only_kogure`](../lean/FixedPlaces/Main.lean)). So Lean has these bins when $f'^2/f$ is bounded away from zero, as for $\frac12+x$.
The best number of equal bins has the limit $C_{\rm fix}(\int f'^2)^{1/3}$ for every $f\in H^1[0,1]$ (Lean, [`equal_limit`](../lean/FixedPlaces/Main.lean)). This is larger than
$C_{\rm fix}J$ unless $f'^2=af$ for a constant $a$ (Lean, [`equal_best_iff`](../lean/FixedPlaces/Main.lean)), as for $3x^2$. In numbers, the limit of $n^{2/3}$ times the mean loss is

| Bins | Chosen | $\frac12+x$ | $2x$ | $6x(1-x)$ |
|:--|:--|--:|--:|--:|
| Equal, of the best width | before the data | 0.825 | 1.31 | 1.89 |
| Any (Kogure) | before the data | 0.818 | 1.25 | 1.37 |
| Any | after the data, with $C\approx0.220$ (Simulation) | 0.218 | 0.33 | 0.36 |

The gain from unequal bins depends on $f$. The gain from hindsight is the factor $C_{\rm fix}/C\approx3.75$ (Simulation) for every nonuniform $f$, and more than $2.5$ (Lean, from `sharpC_between`).

### 2. How many bins are needed

**Theorem 2** (Lean, [`threshold_iff`](../lean/Threshold/Final.lean); short: [`bins_needed`](../lean/Survey/Edges.lean)). *Let $f$ not be uniform. Then*
$$L_{K_n}/L_*\to1\ \text{ in probability}\quad\Longleftrightarrow\quad K_n/n^{1/3}\to\infty .$$

If $K_n\le\nu n^{1/3}$ the loss is at least $(1+\eta)L_*$, with $\eta>0$ depending on $f$ and $\nu$, almost surely for all large $n$
([`bins_not_enough_ae`](../lean/Threshold/Final.lean)). The same equivalence holds on $\mathbb R$ and
$[0,\infty)$ if $f$ is monotone far out ([`line_threshold_iff`](../lean/LineThreshold/Main.lean), [`half_threshold_iff`](../lean/LineThreshold/Main.lean)).

The equivalence also follows from Theorems 1 and 3, because $B(\nu)>CJ$ for every $\nu$ and $B(\nu)\to CJ$ (Paper, checked by a second AI agent, [derivation](../simplify/few-theorems.md#bins-needed)).

This is far fewer bins than the best histogram has. [Its number of bins](best-partition.md#1-the-number-of-bins) is of order $n^{2/3}$.

**The whole curve.** Let $P(s)$ be the least cost per unit of length in the local model when each bin costs $s$ extra, the same for each bin, so $P(0)=C$. For a sample this is a price $tn^{-1}$ for each bin, which is $s=t/f$ in the units of the local model. Define
$$B^*(t)=\int_0^1(f|f'|)^{2/3}\,P(t/f),\qquad B(\nu)=\sup_{t\ge0}\bigl(B^*(t)-\nu t\bigr).$$

**Theorem 3** (Lean, [`budget_tendsto`](../lean/Budget/LimitBudget.lean); short: [`bins_limit`](../lean/Survey/Edges.lean)). *For every $\nu>0$, $\;n^{2/3}\,L_{\lfloor\nu n^{1/3}\rfloor}\to B(\nu)$,
in mean and in probability.*

The step from a price per bin to a limit on their number uses nothing about bins. The same [theorem](../simplify/few-theorems.md#from-prices-to-budgets) (Lean, [`budget_of_prices`](../lean/Budget/Duality.lean)) gives the limit for [runs](freedom.md).

This is (1) for the best sharing of the bins. Put $E(r)=\sup_{s\ge0}(P(s)-rs)$, so $E(0)=\infty$. This is the least loss per natural length with $r$ bins. *For every density $f\in H^1[0,1]$ and $\nu>0$, $B(\nu)$ is the least value of $\int\theta f\,E(r)$ over all $r\ge0$ with $\int\theta r\le\nu$* (Lean, [`share_least`](../lean/EdgePlaces/Share.lean)). It is attained at $r=P'(t/f)$, where $t$ is the price with $B(\nu)=B^*(t)-\nu t$ ([`share_attains`](../lean/EdgePlaces/Share.lean), $f$ not uniform).
With the same $r$ everywhere one gets the upper bound $B(\nu)\le E(\nu/\Theta)J$ if $\Theta<\infty$ (Lean, [`share_equal`](../lean/EdgePlaces/Share.lean)). It is nearly sharp (Simulation, [table](../notes/string-budget.md#6-why-the-places-are-bad)).

**Theorem 4** (Lean, [`few_bins`](../lean/PriceLimit/FewBins.lean); short: [`bins_tail`](../lean/Survey/Edges.lean)). *There is a universal $c_P>0$ such that for every $f$ that is not uniform and has $I_5<\infty$, as $\nu\to\infty$*
$$\nu^5\bigl(B(\nu)-CJ\bigr)\to\frac{5^5}{6^6}\,c_P^6\,I_5^6 .$$
*The bins then have the density $\rho_5\propto|f'|^{2/3}f^{-1/6}$ of [the lemma](#where-the-edges-go). The least number of bins with loss at most $L_*+\tau n^{-2/3}$ is
about $\nu(\tau)\,n^{1/3}$, and $\tau^{1/5}\nu(\tau)\to5\cdot6^{-6/5}(c_PI_5)^{6/5}$ as $\tau\to0$.*

* *The constant.* $c_P=0.84\pm0.05$ (Simulation, [section 10](../notes/limit-constants.md)). The limit in $\nu$ is approached slowly.
* *Order of the limits.* First $n\to\infty$, then $\nu\to\infty$ or $\tau\to0$. With more bins than twice the [number of occupied bins of the best partition](best-partition.md#1-the-number-of-bins) by $\varepsilon n^{2/3}$, the excess is exactly zero almost surely for all large $n$ (Lean, [`enough_bins`](../lean/SmallClaims/ManyBins.lean)).
* *When is $I_5$ finite?* If $f$ is bounded below by a positive number, or $f^{3/4}$ has bounded variation, or $f$ has finitely many monotone pieces
  (Lean, [`budgetQ_of_pos`](../lean/Budget/OrderFinite.lean), [`budgetQ_of_variation`](../lean/Budget/OrderFinite.lean),
  [`budgetQ_of_pieces`](../lean/Budget/OrderFinite.lean)). Some $f\in H^1$ have $I_5=\infty$ ([`exists_budgetQ_top`](../lean/Budget/OrderWave.lean)), and
  then $\nu^5(B(\nu)-CJ)\to\infty$ ([`budget_slow`](../lean/Budget/Main.lean)).
* *An upper bound for every $\nu$.* $B(\nu)-CJ$ is at most a universal constant times $I_5^6\nu^{-5}$ ([`budget_order`](../lean/Budget/Main.lean)).
* *Where the bins are at a fixed $\nu$.* Every nearly best histogram with $\nu n^{1/3}$ bins has the same density of bins,
  given by a formula in $P'$ ([`bins_place`](../lean/Budget/OrderPlace.lean), [note](../notes/bin-budget.md)).

**Very few bins** (the lemma with $p=2$). *If $K\to\infty$ and $K/n^{1/3}\to0$, then* $K^2\,\mathbb E L_K\to\frac1{12}I_2^3$, *where* $I_2=\int|f'|^{2/3}$ (Lean,
[`few_knots`](../lean/FewKnots/Main.lean); short: [`few_edges`](../lean/Survey/Edges.lean)). Here the bias decides alone, and edges fixed before the data do as well as hindsight.

### 3. Allowed edges fixed before the data

Let $\varphi(r)$ be the least cost per unit of length in the local model when the edges must lie on a grid with $r$ cells per unit. For allowed edges
that form $\nu n^{1/3}$ cells and have density $\rho$ on $[0,1]$, formula (1) is
$$B_{\rm edge}(\nu,\rho)=\int_0^1\theta f\,\varphi\bigl(\nu\rho/\theta\bigr).$$

**Theorem 5** (Lean, [`placed_critical_risk`](../lean/GridGeneral/PlacedLimit.lean); short: [`menu_limit`](../lean/Survey/Edges.lean)). *If $\rho$ is bounded below by a positive number, then
$n^{2/3}\,\mathbb E L_S\to B_{\rm edge}(\nu,\rho)$ for these sets $S$ of allowed edges.*

With $\rho=1$ this is the equally spaced grid. The limit is always above $CJ$ if $f$ is not uniform, since $\varphi(r)>\varphi(2r)>C$ for every $r$
([`phi_double`](../lean/GridGeneral/BestStrict.lean), [`sharpC_lt_phi`](../lean/GridGeneral/BestStrict.lean)). For each $\nu$ there is exactly one
$\rho$ that minimizes $B_{\rm edge}$ ([`best_placement`](../lean/GridGeneral/BestMain.lean); short: [`best_menu`](../lean/Survey/Edges.lean)). It is one for the formula, and need not itself be bounded below.

**Theorem 6** (Lean, [`phi_limit`](../lean/PhiFinite/LawFinal.lean), [`lawC_pos`](../lean/PhiFinite/LawFinal.lean); short: [`menus_tail`](../lean/Survey/Edges.lean)).
*$\sqrt r\,(\varphi(r)-C)\to c_\varphi$ as $r\to\infty$, with $c_\varphi>0$.*

**Theorem 7** (Lean, [`menu_score_lower`](../lean/PhiFinite/LawFinal.lean), [`menu_score_attains`](../lean/PhiFinite/LawFinal.lean),
[`menu_score_unique`](../lean/PhiFinite/LawFinal.lean); short: [`menus_tail`](../lean/Survey/Edges.lean)). *Let $f$ not be uniform. As $\nu\to\infty$, the least of $B_{\rm edge}(\nu,\rho)$ over all densities $\rho$ is*
$$CJ+c_\varphi I_{1/2}^{3/2}\nu^{-1/2}+o(\nu^{-1/2}).$$
*It is attained by $\rho=(1-\nu^{-1/2})\rho_{1/2}+\nu^{-1/2}$, with $\rho_{1/2}\propto|f'|^{2/3}f^{1/3}$ from [the lemma](#where-the-edges-go). Every fixed density other than $\rho_{1/2}$ has a strictly larger constant.*

This is Theorem 6 and the lemma with $p=\frac12$. The limit in Theorem 4 comes from the law of $P$ and the lemma with $p=5$ in the same way ([one computation for both](../simplify/few-theorems.md#few-edges-one-computation), Paper, checked by a second AI agent).

* *All sets of allowed edges.* The formula is also the lower bound for all sets of $\nu n^{1/3}$ points fixed before the data, with or without a density. So no uneven or
  clustered pattern does better to this order (Lean, [`menu_sharp`](../lean/MenuSharp/Main.lean)). First $\nu$ is large, then $n$, for all these sets at once.
  In the local model on a fine mesh, nearly best sets use nearly all the points that they may have (Lean, [`menu_count`](../lean/SmallClaims/MenuCount.lean)).
  They also have nearly equal gaps (Paper, [Corollary 2](../notes/uneven-menus.md#1-results), refereed by an AI agent).
* *Few allowed edges.* Equal $r$ everywhere is never best. If $f$ is not uniform and $\rho$ has the same $r$ wherever $f'\ne0$, then for each $\nu$ some $\rho'$, bounded below by a positive number, has $B_{\rm edge}(\nu,\rho')<B_{\rm edge}(\nu,\rho)$ (Lean, [`equal_not_best`](../lean/EdgePlaces/Short.lean)). So the edges of Kogure's bins are not the best allowed edges of their number, or of any number (Lean, [`kogure_not_best`](../lean/EdgePlaces/Short.lean), if $\Theta<\infty$).
  The idea: the best density $r$ of allowed edges minimizes $f\varphi(r)+\mu r$ at almost every $x$ with $f'\ne0$, for some $\mu>0$. If one $r$ did so for two values of $f$, then $\varphi$ would have a corner there where the slope jumps up. It has none ([`best_once`](../lean/EdgePlaces/Short.lean)), because the least cost per cell is a concave function of the cube of the cell width.
* *Unknown $f$.* The density of the edges can be estimated from the same sample at no cost to this order
  ([`menu_sample_sharp`](../lean/PhiFinite/LawFinal.lean)).
* *The constant.* $c_\varphi=2\beta\,\dfrac{-\zeta(1/2)}{\sqrt{2\pi}}\approx1.165\,\beta$, where $\beta$ measures how much the heights of neighbouring bins differ in the
  local model (Lean, [`lawC_eq_zeta`](../lean/PhiFinite/ConstZeta.lean)). [Cell ranges](../notes/constant-c.md#finer-grids-and-longer-windows) give $c_\varphi\approx0.153$, consistent with $0.152\pm0.005$ from point grids (Simulation). The bounds are
  $0.01005<c_\varphi<1.1652$ (Lean, [`lawC_between`](../lean/SmallConstant/Main.lean), [proof](../notes/constant-c.md#a-lower-bound-by-charging-every-change-of-slope)). The [averaged test](../notes/constant-c.md#averaging-the-bounded-test) and [Proposition 12](../notes/constant-c.md#an-explicit-gap-below-the-upper-bound) give $0.034318<c_\varphi<1.16475$ (Computer-assisted, [AI review](../reviews/histogram-constants.md#grid-correction-and-tracking)).

**More edges than that.** Let $S$ be a grid with $m$ equal cells and let $f$ not be uniform. For large $n$ the excess $\mathbb E(L_S-L_*)$ is of the order
$$(nm)^{-1/2}\ \text{ for }n^{1/3}\le m\le n,\qquad m^{-1}\ \text{ for }m\ge n,$$
and no other set of as many allowed edges has a smaller order. Both bounds together are [`grid_order`](../lean/MenuOrder/Upper.lean) (Lean; short: [`menu_order`](../lean/Survey/Edges.lean)), with $f=\frac12+x$ as an example.

* *Lower bound, for every set of allowed edges* (Lean, [`menu_excess`](../lean/MenuOrder/Main.lean)). There are $a>0$ and $n_0$, depending on $f$, such that for all $n\ge n_0$, all $m\ge n^{1/3}$ and all sets $S$
  of at most $m$ points besides $0,1$ that are fixed before the data, $\mathbb E(L_S-L_*)\ge a\min\{(nm)^{-1/2},m^{-1}\}$. The [proof](../notes/many-knots-rate.md#55-the-proof-in-lean) counts the points of $S$ that are nearly as good as the best place in their neighbourhood.
* *Upper bound, for the grid* (Lean, [`grid_upper`](../lean/MenuOrder/Upper.lean)). There is $A$, depending on $f$, such that for all $n\ge1$ and all $m\ge n^{1/3}$ the excess is at most $A\min\{(nm)^{-1/2},m^{-1}\}$. Here $f$ may be uniform.
  The [proof](../notes/many-knots-rate.md#45-the-proof-in-lean) halves the number of cells again and again and shows that knots with much noise next to them are rare.

* *Upper bound, for every set* (Lean, [`menu_upper`](../lean/MenuOrder/Menus.lean)). There is $A$, depending on $f$, such that for all $n\ge1$, all $0<d\le n^{-1/3}$ and all sets $S\ni0,1$ that are fixed before the data and meet every closed interval of length $d$ in $[0,1]$,
  $$\mathbb E(L_S-L_*)\le A\min\{(d/n)^{1/2},d\}.$$
  The gaps may be uneven, and $f$ may be uniform. The equal grid is the case $d=\frac1m$ ([`grid_from_menu`](../lean/MenuOrder/Menus.lean)). So a set of at most $m$ points with gaps of order $\frac1m$ has the same order of excess as the grid. Both bounds for a finite set are [`menu_order`](../lean/MenuOrder/Menus.lean), with $f=\frac12+x$ as an example.
  The [proof](../notes/many-knots-rate.md#45-the-proof-in-lean) moves the edges of the best histogram on a grid to allowed places nearby. For an infinite $S$ the Lean statement uses Lean's integral, which is 0 if $L_S$ is not integrable. That $L_S$ is measurable then is **Paper** ([proof](../notes/grid-excess-upper.md#6-uneven-deterministic-menus)).

### 4. Allowed edges chosen from the data

**Theorem 8** (Lean, [`knots_uniform`](../lean/SharpRisk/KnotRisk.lean); short: [`any_fine_edges`](../lean/Survey/Oracle.lean)). *Let $f\in H^1[0,1]$ and let $d$ depend on $n$ with $d=o(n^{-1/3})$. There are $\varepsilon_n\ge0$, which may depend on the sample, with $n^{2/3}\,\mathbb E\varepsilon_n\to0$
such that, for almost every sample, $L_S\le L_*+\varepsilon_n$ for **every** set $S\ni0,1$ that meets each interval of length $d$ in $[0,1]$.*

The set may depend on the sample in any way, since $\varepsilon_n$ does not depend on $S$. So the origin, spacing and range of a fine grid
do not matter to first order, even if they are computed from the data. On the line the same holds if the gaps are $o(n^{-1/3})$ in the middle and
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
edges at the crossings lowers the bias and adds no noise. The number of gaps longer than $x$ between crossings is of order $x^{-1/2}$, so most of them are tiny. A gap of
length $x$ saves about $x^3$. At a price $s$ per bin we drop those shorter than $s^{1/3}$, and keep about $s^{-1/6}$ bins per unit at a cost of
$s\cdot s^{-1/6}=s^{5/6}$. With $r$ bins per unit, $s\approx r^{-6}$, and the excess without the price is of order $r\,s=r^{-5}$. The Lean proof makes
$P(s)-C\sim c_Ps^{5/6}$ precise ([`exists_priceLaw`](../lean/PriceLimit/Law.lean)).

**Why many edges are needed.** At a few of the edges the fitted curve has a kink, and $W$ only touches it there. An edge that is
off by $x$ misses $W$ by about $\sqrt x$. The cost then grows in proportion to $\sqrt x$ and to the size of the kink. With $x\approx1/r$
this is the order $r^{-1/2}$. The factor $-\zeta(1/2)/\sqrt{2\pi}$ is the mean amount by which the maximum of a Brownian motion exceeds its maximum over whole times.
A budget for the bins drops only small bins. A list of allowed edges moves every edge, the important ones too.

**From the model to samples, in Lean.** Cut $[0,1]$ into blocks of length $qn^{-1/3}$ and each block into $q^2$ cells. For fixed $q$ only
finitely many counts per block matter, and the central limit theorem applies. The upper bound glues blocks together. For the lower bound, a single inequality
that holds for all partitions at once moves every edge to a cell boundary, after merging very short bins. Then $q\to\infty$. No Brownian motion
is needed: in Lean $C$ is defined as an infimum over finite Gaussian chains. The limit for $W$ above is the same number
(**Lean**, [`sharpC_brownian`](../lean/BrownianC/Main.lean), for the infimum over all finite partitions). For a fixed length, partitions on finer and finer
meshes reach the infimum on each path. The numerical upper bounds on $C$ let the two end bins pay no noise. This has the same limit: lengthen the interval by $S$ on
each side and stretch the two end bins. They then have length at least $S$, so for an interval of length $T$ their noise is of order $T/S$ on average.

### Where the steps are

| Step | Lean | Text |
|:--|:--|:--|
| Theorem 1, $[0,1]$ | [SharpRisk](../lean/SharpRisk.lean), [AlmostSure](../lean/AlmostSure.lean) | [proof](../notes/sharp-risk-lean.md), [with Brownian motion](../notes/sharp-honest-oracle.md) |
| $C$ as the limit for Brownian motion | [BrownianC](../lean/BrownianC/Main.lean) | [older proof, with a rate](../notes/brownian-constant.md#1-existence-bounded-boundary-error-and-a-scaling-identity) |
| Theorem 1, line and jumps | [LineRisk](../lean/LineRisk.lean), [HalfRisk](../lean/HalfRisk.lean), [JumpRisk](../lean/JumpRisk.lean) | [jumps](../notes/bounded-variation.md) |
| Theorem 2 | [Threshold](../lean/Threshold.lean), [LineThreshold](../lean/LineThreshold.lean) | [proof](../notes/threshold.md) |
| Other weights, such as $1/f$ | [LossWeight](../lean/LossWeight/Main.lean) | in the Lean files |
| Theorem 3, and the orders in Theorem 4 | [Budget](../lean/Budget.lean), [FewKnots](../lean/FewKnots.lean) | [proof](../notes/bin-budget.md) |
| Theorem 4, the limits | [PriceLimit](../lean/PriceLimit.lean), [Tolerance](../lean/Tolerance.lean) | [proof](../notes/price-law-lean.md), [another proof and the constant](../notes/limit-constants.md) |
| Theorem 5, best placement | [GridGeneral](../lean/GridGeneral.lean) | [note with numbers](../notes/placement.md) |
| One formula | [OneFormula](../lean/OneFormulaCheck.lean) | in the text above |
| The lemma on edges, sharing of the bins, few allowed edges | [EdgePlaces](../lean/EdgePlacesCheck.lean) | in the text above |
| Theorem 6, the order | [MeshExcess](../lean/MeshExcess.lean) | [proof](../notes/mesh-excess.md), shorter [lower](../notes/wip/mesh-lower.md) and [upper](../notes/wip/mesh-upper.md) bounds |
| Theorem 6, the limit | [PhiFinite](../lean/PhiFinite.lean) | [proof](../notes/phi-law-finite.md) |
| Theorem 7 | [ScoreWeight](../lean/ScoreWeight.lean), [MenuLower](../lean/MenuLower.lean), [SampleMenu](../lean/SampleMenu.lean) | [proof](../notes/score-knots.md) |
| Theorem 7, all sets of allowed edges | [MenuSharp](../lean/MenuSharp/Main.lean) | [proof](../notes/uneven-menus.md), [the finite proof in Lean](../notes/uneven-menus.md#11-theorem-1-in-lean) |
| Theorem 8 | [KnotRisk](../lean/SharpRisk/KnotRisk.lean), [LineRisk](../lean/LineRisk.lean) | [proof](../notes/any-knots.md) |

## Open

* Short proved intervals for $C$, $c_\varphi$, $c_P$ and $\kappa$.
* A rate in Theorem 1.
* The constant when $n$ and the number $m$ of edges grow together, $n^{1/3}\ll m$. Only the order is known.
* Is equal spacing of the allowed edges best in the local model at every $r$, and not only as $r\to\infty$?
* Is $\varphi$ decreasing? Only $\varphi(2r)<\varphi(r)$ is known.

## Earlier work

*Taken from the older notes and the [reading list](../../literature/README.md), which come from targeted searches.*

The classical results fix the bins before averaging over samples: Scott (1979) and Freedman and Diaconis (1981) for equal bins,
Kogure (1987) for partitions that vary with $x$. Birgé (1989) has $4^{1/3}\ell(x)$ as the best bin width for [$L^1$ loss](../../literature/taut-string.md). The density $|f'|^{2/3}$ for few edges is that of best approximation by step functions,
see Barrow and Smith (1978) for splines in general. An oracle that minimizes the loss of each sample is common in model selection, see
Celisse (2014), Lerasle (2012) and Arlot and Lerasle (2016), but over families of polynomial size. Birgé allows all subsets of a grid, and
bounds the risk without a sharp constant. A [separate check](../../literature/irregular-count/README.md) covers the number of bins.

**Free knots for a Brownian path** are the closest problem to the one behind $C$. [Creutzig, Müller-Gronbach and Ritter (2007)](https://arxiv.org/abs/math/0612313) approximate the path by $k$ polynomial pieces, with knots chosen from the path.
In the sup norm the error is asymptotic to $(\mathbb E\tau)^{-1/2}k^{-1/2}$ for an explicit stopping time $\tau$ (Theorem 2, p. 3 of the arXiv version). In $L_p$ with $p<\infty$ they have an upper and a lower bound with different constants.
[Kon and Plaskota (2005)](https://doi.org/10.1016/j.jco.2004.11.001) have the order in the sup norm (Theorem 4, p. 223), and [Creutzig and Lifshits (2008)](https://doi.org/10.1007/978-3-540-74496-2_10) have it for fractional Brownian motion (Theorem 1, p. 196).
That is another problem. There the path is the target, nothing is noisy and $k$ is given. Here the path is the noise, the target is a line and the number of bins is free. No change of units turns one into the other.

A [targeted check](../../literature/trees-and-hindsight.md) found no source for $C$, for the threshold $n^{1/3}$ over all partitions, or for the exponents $5$ and $\frac12$. That does not show that they are new.
