# Referee report on natural-length.md

*Written by an AI agent, not the author of the proposal. No human has read this. Version read: commit a0515dba. The corrections below are made in [the proposal](../simplify/natural-length.md). The letters here are the new ones, from the [table of symbols](../README.md#symbols).*

## Verdict

**The change of units is right.** Every main formula follows from the statement it cites. Two statements were wrong, one case was left out, and several claimed too much.

**The proposed backbone is half right.** *Who picks* works. *Among how many places per natural length* does not work for every rule, and the taut string is the clearest case. I changed the second half to *from which list of partitions*.

## Errors

1. **Constant $r$ for any convex curve (wrong for bins fixed before the data).** The text said that the three-line proof covers every convex $\psi$, "so also fixed bins". With the budget $\int\theta r\le\nu$ this needs a curve that does not increase. *Counterexample:* $\psi=r+\frac1{12r^2}$ and $\nu/\Theta=2$. Constant $r=2$ costs $2.02$ per natural length, and $r=6^{-1/3}$ costs $0.826$. The best is $r=\min\{\nu/\Theta,6^{-1/3}\}$.
2. **"A flat part costs nothing" (wrong for fits).** It holds for the oracle. In [Theorem 1 on least widths](../entries/width-and-price.md#1-width-of-order-n-13) a fit with least width $cn^{-1/3}$ pays $\frac1c\,\mathcal C(0,\lambda)\int_{f'=0}f$ on flat pieces. So that theorem is formula (1) only where $f'\ne0$.
3. **"One exception" for likelihood loss (there are two).** The best number of equal bins has a limit too, [`risk_level`](../lean/RegularSecond/AIC/LogCosts.lean): twice the loss is $C_{\rm fix}(\int f'^2/f)^{1/3}n^{-2/3}$. This is formula (1) with weight one.

## Claims that were too strong or not precise

| Claim | What holds |
|:--|:--|
| Every resource has its threshold at order one per natural length | True for bins, allowed edges, changes of width and nats, see below. Not for fractions of a tree, nor for regions fixed in advance |
| Second order: $T$ gives the size of what hindsight gains with equal bins | For likelihood. For squared error there is one more factor, $\sqrt{\int f^2}$ |
| $r=P'(t/f)$ varies with $f$ (Lean) | Lean has the formula. That $r$ does not fall in $f$ follows since $P$ is concave. That it always changes is not proved |
| A pilot's window must be long in natural lengths and short in $x$ | Enough for the number of bins. For the loss a reflected Gaussian kernel with $f\in H^2$ and $f'(0)\ne0$ needs $b=o(n^{-2/9})$ ([Theorem 3](../notes/attainment.md#1-statements)) |
| The kernel pilot's count has "the usual $\sqrt f$" left over | Nothing is left over. It is $\sqrt N\,\beta^{-1/2}\Phi(\beta^3)$ per natural length, with $\beta=b/\ell$ |
| The loss for a grid is $0.220+0.153\,g^{-1/2}$ for large $g$ | First order only. At $g=64$ the simulated excess is $0.026$ and the formula gives $0.019$ |
| Just below the critical price the loss is far above every curve | With its own $r$ it is $1/r^2$, twelve times the curve for few bins. This is now said |
| $0.361$ against $0.273$ | Right, but in units of $(\Lambda/n)^{2/3}$, which were missing |

## Checks

| Statement | Result |
|:--|:--|
| $T$, $N$, formula (1), and fixed bins $r+\frac1{12r^2}$ | Correct. Least at $r=0.5503$, value $0.8255$ |
| Just above the critical price | Correct. $\frac{h^2}{12}+\frac\Lambda h$ is least at $h=(6\Lambda)^{1/3}$, and the bias there is $\frac12 6^{-1/3}\Lambda^{2/3}$. With $\theta f^\gamma$ this is the constant in [`price_jump`](../lean/Penalised/FastExample.lean) |
| Twice the bins and three times the loss just below | Correct, from [`abs_below`](../lean/PriceSides/InProb.lean) and `price_jump` |
| Best price, $\frac12 6^{-1/3}(2\log g)^{2/3}$ | Correct, for least widths far above $\log n/n$ and far below $n^{-1/3}$ |
| Likelihood price is scale-free | Correct. The bias of a bin in twice the log likelihood is $nf'^2h^3/(12f)$, which is $\frac1{12}(h/\ell)^3$, and the noise is $\chi^2_1$. It needs the same $g$ everywhere |
| Least squares | The same bias and noise, times $f$. So a price $\lambda$ per bin counts as $\lambda/f$, and a price proportional to the height as $\lambda$ |
| $0.361$ and $0.273$ | Correct for $\frac12+x$, $w=n^{-1/2}$: $\frac1{12}9^{2/3}=0.3606$ and $0.2725$ |
| Weak trends, $T^3/12$ and $T^3/60$, factors $5$ and $3.75$ | Correct. I recomputed the mean of $\sum l^3$ over the gaps of the bridge, $\frac15$, from the density in the entry |
| Second order, $\frac23\sqrt{\log a/a}$ with $a=6^{-1/3}T$ | Correct for likelihood: $\frac{\sqrt{a\log a}}{2n}$ divided by $\frac{3a}{4n}$ |
| Grid count $\min\{g,g^{1/5},\sqrt N\}$ | Correct. $\min\{G,n^{4/15}G^{1/5},n^{2/3}\}$ divided by $n^{1/3}$. For $g<1$ the first term is least, also in Lean, which allows every $G\ge1$. The theorem is about the total, not about each $x$ |
| Excess on a grid, $g^{-1/2}$ and then $\sqrt N/g$ | Correct, from [`grid_order`](../lean/MenuOrder/Upper.lean). The change is at $G\approx n$, so at $g\approx N$ |
| Constant $r$ under the weight one | Correct for $E$. $E(0)=\infty$ does no harm, and the inequality in the budget has the right sign because $s\ge0$. The statement needs $\Theta>0$, $\nu>0$ and measurable $r$ |
| Equal bins for $6x(1-x)$ | Correct, $1.140$ |
| $2.6$ percent, the points of the greedy and tree rules | Agree with the tables. I ran the script of the figure and got the same picture |

**The four thresholds.** For each I read the Lean statement.

* Bins: [`threshold_iff`](../lean/Threshold/Final.lean). The ratio of the losses tends to one in probability if and only if $K_n/n^{1/3}\to\infty$.
* Allowed edges: [`menu_excess`](../lean/MenuOrder/Main.lean) and [`grid_upper`](../lean/MenuOrder/Upper.lean). A fixed multiple of $n^{1/3}$ leaves a gap for every menu. More edges are enough only if they are well placed.
* Changes of width: [`capG_strictAnti`](../lean/PseudoRegular/RunFifth.lean) and [`supercritical_l1`](../lean/PseudoRegular/RunSuper.lean).
* Nats: [`sharp_budget_iff`](../lean/HaarRisk/FiniteRate.lean), for descriptions and for menus.

Below order one they differ. Too few bins or edges give a larger order of loss. Few runs or nats give $C_{\rm fix}$.

## Is it the best backbone?

**Strongest objection.** The number $g$ does not decide the loss, even when we know who picks. The taut string is fitted to the sample and may put an edge at any observation. By the rule "the fit picks, so more places hurt" its loss should grow. It is $0.664$, for every tube in the allowed range. It is also the only rule here without tuning, so a survey cannot treat it as an exception.

**Two more.** With the truth as the picker and all places on offer, the best partition costs $0.22$ and greedy splitting $0.29$. And $g$ has several meanings: allowed edges, one over a least width, one over a mesh. For trees with a few fractions the choices are counted per bin.

**What I would use.** *Who picks, and from which list of partitions.* The size of the list is then measured by what limits it: bins, edges, runs or nats per natural length for the truth, and $2\log g$ for a fit that pays per bin. The sections in the proposal need no change.

**Where the picture misleads about a main result.**

* *Matching the oracle.* "A pilot picks as well as the truth" holds at each fixed $f$. Near every positive $C^1$ density that is not uniform some density costs any rule more than $1.04\,CJ$ ([Theorem 6](../entries/taut-string.md#4-the-string-as-a-pilot)).
* *The number of bins.* The best partition has $\kappa\sqrt N$ bins per natural length, and one with two bins has nearly the same loss. The backbone is about loss only.
* *Equal bins and AIC.* The result is of second order, and $T$ alone gives it only for likelihood.

## Symbols

The proposal used $N$ for the number of natural lengths and $m$ for the observations in one. In [the entry on the best partition](../entries/best-partition.md) $N$ is the observations in one, and $m$ the number of bins. It also used $q$ for the places that the entry calls $g$. The proposal now has $N$ and $g$ as in the entry, and $T$ for the number of natural lengths. The two texts then agree on all orders: $\kappa\sqrt N$, $g^{1/5}$, and the change at $g^{1/5}\approx N^{1/2}$.

*Left for the agent who edits these entries:*

* `best-partition.md`, Theorem 6(b), writes $\lambda$ for the limit of $G/n^{1/3}$. By the table this is $\nu$.
* There $\psi(\theta)$ is the share of the places that are used. In the entry on the loss $\psi$ is the loss curve and $\theta$ is $(f'^2/f)^{1/3}$. With $u(g)=\psi(g^{-3})$ both clashes go away, the limit is $\int_{f'\ne0}u(g(x))\,dx$, and the next range reads "of order $g^{-4/5}$".
* $G$ is the number of grid cells there, and the constant of the taut string in the table.
* `freedom.md` writes $W$, $K$ and $Q$ for $J$, $C_{\rm fix}$ and $I_5$. `regular.md` writes $\frac3{2\sqrt[3]6}$ for $C_{\rm fix}$.

## Not checked

The Lean proofs, the simulations behind the numbers, the literature, and the paper proofs that the proposal cites. The constant $\frac12 6^{-1/3}(2\log g)^{2/3}$ is a rewriting of a limit in which $w$ tends to zero with $n$, not a theorem for fixed $g$. That the formula is the limit under chi-square loss is still a conjecture.
