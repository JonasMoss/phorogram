# Histogram trees grown from the data

*Written by an AI agent. No human has read this. A [limited literature check](../../literature/trees-and-hindsight.md) found earlier results close to ours,
see [below](#earlier-work). Nothing here is claimed to be new.*

## The answer

CART builds a histogram by splitting. Start with one bin, make the cut that improves the fit most, and go on in the two parts. Then *prune*:
undo cuts that were not worth it. Equal bins of a good width have expected squared error of order $n^{-2/3}$. When does CART reach that rate?

**If it may search every cut, only when each bin is forced to be large.** Each bin must have width of order $n^{-1/3}$, or hold of order $n^{2/3}$
observations. With a smaller least size the loss is of larger order, and no pruning repairs it, not even one that knows the density.

**Why.** The noise is wildest near the ends of a bin, and the signal is weakest there. Left alone, CART finds the noise. Pruning can only drop
a cut or keep it. It cannot move it.

**What else works.** Make every cut leave a fixed share of its parent on both sides, or offer only finitely many fixed fractions. Then the bins may
be much smaller during growth, if pruning is strict enough, for example with a high enough price per bin.

Two warnings:

* **This is about the exact rate, for smooth densities and the total loss.** The unavoidable extra factor is only $(\log\log n)^{2/3}$, and its proof says nothing at
  ordinary sample sizes. It is not advice to prefer a least width. [Xu, Cai and Tan](https://arxiv.org/abs/2608.15649) show for regression that
  stopping when the gain is small reaches the rate up to logarithms at every point, under a condition on the cells, and that one least leaf size cannot adapt when the
  roughness of the function varies.
* **The rate is not the whole story.** With least width $n^{-1/3}$ the best pruning is only about as good as the best equal bins in our [simulations](#at-real-sample-sizes).

## Setting

Draw $X_1,\dots,X_n$ independently from a density $f$ on $[0,1]$. A bin $I$ with $N_I$ observations has height $N_I/(n|I|)$, and the loss of a
histogram $H$ is $\int(H-f)^2$. The fit is measured by one of two scores:
$$\text{least squares: } n\int H^2,\qquad\text{likelihood: } 2\sum_i\log H(X_i).$$

* **Growing.** From the bin $[0,1]$, always make the allowed cut that raises the score most, until no cut is allowed.
* **Pruning.** Stop earlier on some branches. The cuts that remain stay where they were, and heights come from the same sample.
* **Price pruning** picks the pruning with the largest score minus $\lambda$ per bin. The **best pruning** has the least true loss. One pass from the leaves up finds it (Lean, [`best_pruning`](../lean/Patterns/Pruning.lean)). It needs $f$,
  so it is a benchmark: no pruning rule does better on this tree.

Write $a\asymp b$ if $a/b$ stays between two positive constants. A *floor* is a least width $w$ or least count $k$ for every bin, fixed before the data are seen.

**The local picture.** On the scale $n^{-1/3}$ the density is a straight line and the sampling noise is Brownian motion. Rescale so that the slope is one. A bin
of length $l$ then costs $\frac1{12}l^3$ for being flat, plus noise. A cut at fraction $p$ has signal $s=\frac12l^{3/2}\sqrt{p(1-p)}$ and noise $Z$, a standard normal variable for each fixed $p$.
It changes the true cost by $Z^2-s^2$. The data show the gain $(s-Z)^2$. A cost of $C$ per unit of length corresponds to the loss $C\,n^{-2/3}\int(f|f'|)^{2/3}$.
Equal bins of the best length have $C\approx0.8255$.

## The rules compared

| How cuts are chosen | Needed for the rate $n^{-2/3}$ | Pruning | Status |
|:--|:--|:--|:--|
| Best cut among all | Least width $\asymp n^{-1/3}$ or least count $\asymp n^{2/3}$ | Any fixed price, or none | Lean ([1](#1-all-cuts)) |
| Best cut that leaves a share $\eta$ of the count on each side | Nothing more | Stop at $n^{2/3}$ observations | Lean ([2](#2-balance-instead-of-a-floor)) |
| Any cut that leaves a share $\eta$ of the width on each side | Least width at least $a\log n/n$ | A large fixed price | Lean ([2](#2-balance-instead-of-a-floor)) |
| Best among finitely many fractions | Least width at least $a\log n/n$. None with likelihood | A high enough price | Lean, with and without the least width ([3](#3-a-finite-menu-of-fractions)) |
| Best cut for a *known* density | Nothing | None, stop when no cut helps | Lean ([1](#if-the-density-is-known-while-growing)) |

## 1. All cuts

**Theorem 1** (status below, [proof on paper](../note/cart-width.tex)). *Let $f$ be a positive, nonconstant $C^1$ density on $[0,1]$. Allow
cuts at the midpoints between consecutive observations, if both parts have width at least $w_n$ and at least $k_n\ge1$ observations. Grow the full tree with either score. Put
$h_n=\max(w_n,k_n/n)$, assume $h_n\le1$, and let $R_n$ be the expected loss of the best pruning.*

1. *$R_n=O(n^{-2/3})$ if and only if $h_n\asymp n^{-1/3}$.*
2. *If $h_n\ge c\,n^{-1/3}$ for some $c>0$, then the best pruning, the full tree and price pruning at any fixed $\lambda\ge0$ all have expected loss of order $h_n^2$.*
3. *If $n^{1/3}h_n\to0$, put $M=\min(n^{1/3},1/(n^{1/3}h_n))$. For some $c_f>0$, with probability tending to one, every pruning at once has*
$$n^{2/3}\int(H-f)^2\ \ge\ c_f\,(\log\log M)^{2/3}.$$

Status of the parts:

* **"If" in part 1** (Lean, [`floor_usual_rate`](../lean/Greedy/GrownTheorem.lean)). This needs only a density in $H^1[0,1]$ that is bounded away from zero.
* **Part 2** (Lean, [`floor_order`](../lean/Greedy/GrownTheorem.lean)).
* **Part 1 as an equivalence** (Lean, [`usual_rate_iff`](../lean/Greedy/GrownOnly.lean)), for each of the two scores.
* **Part 3** (Lean, [`no_floor`](../lean/Greedy/GrownOnly.lean)). The bound for the expected loss is [`no_floor_risk`](../lean/Greedy/GrownRows.lean).

**What the Lean theorems say.** The bounds hold for all large $n$, with constants that depend on $f$, $\lambda$ and $c$ but not on the floor. In part 3 the constant depends on $f$ only, but how large $n$ must be depends on the sequence of floors.
The expected loss is $O(n^{-2/3})$ if one integrable random variable with a mean of this order bounds the loss for every way of breaking ties. One bound holds for all these trees at once, so ties may be broken in any way.
For almost every sample the trees exist ([`fits_exist`](../lean/Greedy/GrownExample.lean)). The same file checks the hypotheses for $f=\frac12+x$, and [GrownOnly.lean](../lean/Greedy/GrownOnly.lean) applies part 3 to this density with a least count of five. The same remarks apply to the Lean results below. The model of a grown tree is in [Grown.lean](../lean/Greedy/Grown.lean).

So a fixed least count, such as 5 or 50, is not enough. A floor that is too large fails as well, since wide bins are too flat.

**Part 3 is asymptotic only.** With all constants set to one, the range of scales in the proof is empty until $n$ is about $10^{11}$, and $c_f$ was not computed.

### Why the ends of a bin

Move the cut from the middle towards an end. The signal falls to zero. The noise does not: at every fixed position it is standard normal. It also changes faster. At distance $d$ from the end, the
noise is an average over the short piece. Halve $d$ and half of the data in that average is gone. So every halving gives a partly fresh draw.

If cuts may come within a share $\frac1M$ of the ends, there are about $\log M$ such draws. The largest of $\log M$ normal draws, squared, is about
$m^2=2\log\log M$. In a short bin the signal is weak everywhere, so the best-looking cut is a cut with noise of about this size.

![One bin with its signal, its noise and two cuts](../notes/cart-one-bin.png)

*One simulated bin, picked for clarity. CART takes the largest gap between signal and noise. A rule that knows $f$ takes a cut with a strong signal and little noise.
Note how the noise speeds up at both ends.*

### Why pruning cannot repair the cuts

Suppose the pruned tree has bins of length about $l$, in local units. The bias costs $\frac1{12}l^2$ per unit of length. To get bins that short, the tree had to keep cuts with noise of about $m^2$, one per bin. That costs
$m^2/l$ per unit of length. The best compromise is $l\asymp m^{2/3}$, with cost $\asymp m^{4/3}\asymp(\log\log M)^{2/3}$. Pruning chooses $l$ and nothing else.

*The hard step in the proof.* CART also chose the bins. Could it have led itself into calm bins, where even the largest noise is small? One end of such a bin is an earlier cut, chosen
because the noise peaked there. For the bin to be calm, the path must be a peak from both sides and yet quiet right next to it. That is so unlikely that it stays rare after trying every possible place
([the estimate](../notes/why-cart-fails.md)).

### Cuts at every real number

Now let the cut be anywhere, with least width $w_n$ and no least count. Assume that $f$ is positive and $C^2$ with $f'\ne0$ on $[0,1]$.

**Theorem 2** (Lean, [`no_floor_order`](../lean/Greedy/GrownMatch.lean) for the second row, the others below, [proof on paper](../note/cart-limits.tex)). *The expected loss of the best pruning has the following order.*

| Least width | Order of the expected loss |
|:--|:--|
| $n^{1/3}w_n\ge c>0$, $w_n\le1$ | $w_n^2$ |
| $w_n\ge(\log n)^3/n$, $n^{1/3}w_n\to0$ | $n^{-2/3}\bigl(\log\log\frac{n^{-1/3}}{w_n}\bigr)^{2/3}$ |
| $n^{-2}\le w_n\le n^{-1-\epsilon}$, least squares | $(n^2w_n)^{-2/3}$ |
| $e^{-n}/n\le w_n\le n^{-1-\epsilon}$, likelihood | $n^{-2/3}\bigl(\log\frac1{nw_n}\bigr)^{2/3}$ |

*Here $\epsilon>0$ is fixed. For smaller widths than in the last two rows the loss does not tend to zero.*

* **The first row** (Lean, [`real_order`](../lean/Greedy/GrownTheorem.lean)) holds for every positive, nonconstant $C^1$ density. It also holds for the full tree and for price pruning at any fixed $\lambda\ge0$.
* **The second row** (Lean, [`no_floor_order`](../lean/Greedy/GrownMatch.lean)) holds for every positive $C^1$ density whose derivative has no zero on $[0,1]$, and for each of the two scores. The constants depend on $f$ only.
  The upper bound alone is [`no_floor_up`](../lean/Greedy/GrownMatch.lean). It holds for all large $n$ and all $w$ from $(\log n)^3/n$ up to a small constant times $n^{-1/3}$ at once. The same file applies the theorem to $f=\frac12+x$ and $w_n=n^{-1/2}$.
* **Why pruning reaches this order.** Put $M=n^{-1/3}/w_n$. Stop at the first bin of length about $n^{-1/3}(\log\log M)^{1/3}$, or just before the first very uneven cut. All bins that remain are long, so they have little noise.
  A bin that stops early was about to be cut near an end, so the noise makes a large jump next to that end. Divide $[0,1]$ into cells of the least width and ask in how many of them such an end can lie.
  An end left by an earlier cut is a peak of the noise, and a peak with a jump next to it is rare. For bins longer than about $n^{-1/3}(\log M)^{1/3}$ the jump alone is rare enough. Summed over all cells, the bins that stop early add only $O(n^{-2/3})$.
* **The lower bound in the second row** (Lean, [`real_no_floor_risk`](../lean/Greedy/GrownRows.lean)) holds for every positive, nonconstant $C^1$ density, and for all prunings at once. It also holds with probability tending to one ([`real_no_floor`](../lean/Greedy/GrownOnly.lean)).
* **The last two rows** (Lean, [`ls_tiny_order`](../lean/Greedy/GrownTinyOrder.lean), [`log_tiny_order`](../lean/Greedy/GrownTinyOrder.lean)) hold for every positive $C^1$ density whose derivative has no zero on $[0,1]$.
  The lower bounds need only a positive, nonconstant $C^1$ density and $nw_n\to0$. They hold for all prunings at once, with probability tending to one,
  and they also give the sentence after the table ([`ls_tiny`](../lean/Greedy/GrownTinyLow.lean), [`log_tiny`](../lean/Greedy/GrownTinyLow.lean)). For $f=\frac12+x$ and $w_n=n^{-3/2}$ the order with least squares is $n^{-1/3}$.
* **Between $n^{-1-\epsilon}$ and $(\log n)^3/n$** the exact order is open. There the expected loss is at least of order $n^{-2/3}(\log\log n)^{2/3}$. This holds for all positive $w_n<n^{-2/3}$ (Lean, [`real_no_floor_risk`](../lean/Greedy/GrownRows.lean)).
* **Very small widths fail for another reason.** With cuts anywhere, the best cut always lies right at an observation. The next cut can then shave off a tiny bin around that observation.
  Its height, and with least squares its score, is enormous.
  This is also the worst that happens: a bin much longer than the length in the table still gains most from a cut that leaves a fixed share on both sides. So the tree passes through bins of about that length, and stopping there gives the upper bound.

### If the density is known while growing

Let the tree make the cut that lowers the *true* loss most. Noise then counts against a cut. The middle always has the strongest signal, so the chosen cut is no noisier than the middle one, and more choice does no harm. From one bin this *greedy splitting* has the rate
$n^{-2/3}$ for all *tame* densities, roughly those with finitely many monotone or flat pieces
(Lean, [Theorem 1 on greedy splitting](greedy.md#1-the-rate-from-one-bin)). So knowing $f$ helps when the cuts are made. With all cuts on offer, pruning is too late.

## 2. Balance instead of a floor

A floor is the same everywhere. Balance is relative to the parent: long bins cannot be cut near their ends, so the tree always passes through a partition into bins of useful size.

**Theorem 3** (Lean, [`balance_rate`](../lean/Greedy/GrownBalance.lean), [proof on paper, section 3](../note/cart-width.tex)). *Let $f$ be a density in $H^1[0,1]$ that is bounded away from zero, for example a positive $C^1$ density, and let $0<\eta<\frac12$. Grow with either score, with no floor, but give each part at least a share $\eta$ of
its parent's observations. On each branch stop at the first bin with at most $n^{2/3}$ observations. The expected loss is $O(n^{-2/3})$. So is that of the best pruning.*

Compare this with Theorem 1. A single observation per bin is allowed in both trees. Only the balanced one can be saved by pruning.

**Balance in width, and a price.** If each part keeps at least a share $\eta$ of its parent's *width*, one large fixed price per bin gives the rate, even with bins as short as $a\log n/n$. The cuts may be chosen from the data in any way.
In Lean this is [`balanced_rate`](../lean/AllowedBins/Menus.lean). Its hypotheses are:

* The density is in $H^1[0,1]$. For likelihood it is also bounded away from zero.
* The least width satisfies $w_n\ge a\log n/n$ for some fixed $a>0$, and $n^{1/3}w_n\to0$.
* Every bin has at least one cut on offer. The offers may depend on the sample and on the bin.
* The tree is grown until no offered cut leaves two parts of width at least $w_n$, and is then pruned at the price. Any rule may choose the cuts. Instead one may take the best of all trees with offered cuts.
* The loss and the number of bins of the chosen tree are measurable functions of the sample.

How high the price must be depends on $\eta$, $a$ and the bounds on $f$, not on $n$. The mean number of bins is $O(n^{1/3})$. The result is a case of a theorem on [similar neighbours](width-and-price.md#5-fewer-partitions).

**Far below $\log n/n$ least squares fails at every fixed price** (Lean, [`sparse_fails`](../lean/AllowedBins/SparseMain.lean)). Let $f\in H^1[0,1]$ be bounded away from zero, let $w_n=o(\log n/n)$, and let every bin have an offered cut, with
the share $\eta$ on both sides. Fix any price and any $\delta>0$. For all large $n$, with probability at least $1-\frac1n$, the loss is at least $n^{-\delta}$. This holds at once for all offers, for the best tree and for the best pruning of every fully grown tree.
The mean loss is at least $n^{-\delta}$ as well ([`sparse_mean`](../lean/AllowedBins/SparseMain.lean)). [`halving_fails`](../lean/AllowedBins/SparseMain.lean) is the case $f=\frac12+x$, $w_n=\frac1n$ with halving.

## 3. A finite menu of fractions

Offer only the fractions in a finite set $S$, for example $\{0.25,0.4\}$, where a fraction is the share of the width that goes to the left. This is a special case of balance in width. There are now two ways to fit:

* **Grow, then prune**, as above. CART commits to the best cut now.
* **Global fit.** Among all trees with fractions in $S$, take the one with the best score minus price. A cut can now be chosen for the sake of later cuts.

**Theorem 4** (Lean; the proofs on paper are AI-refereed for [several fractions](../reviews/cart-width-referee.md) and [one fraction](../reviews/allowed-bins-referee.md), proofs in [adaptive-trees](../note/adaptive-trees.tex) and
[priced-trees](../note/priced-trees.tex)). *Let $f$ be positive and $C^2$ with $f'\ne0$ on $[0,1]$. For both ways of fitting and both scores the expected loss is $O(n^{-2/3})$ if*

* *$n^{1/3}w_n\to c>0$, at any fixed price $\lambda\ge0$, or*
* *$n^{1/3}w_n\to0$ and $w_n\ge a\log n/n$ for some fixed $a>0$, at a large enough fixed price.*

*With least squares, if $0<w_n=o(\log n/n)$, then $n^{2/3}$ times the expected loss tends to infinity at every fixed price. With likelihood a large enough price works for every $w_n$ with $n^{1/3}w_n\to0$, even $w_n=0$.*

**The first case** (Lean, [`menu_usual_rate`](../lean/Greedy/GrownMenu.lean)) needs only a density in $H^1[0,1]$. It also covers the full tree and the best pruning.

**The second case** (Lean, [`finite_menu_rate`](../lean/AllowedBins/Menus.lean)) needs only a density in $H^1[0,1]$, bounded away from zero for likelihood. The price depends on $S$, $a$ and the bounds on $f$. As above, the loss and the number of bins must be measurable.
For the global fit this can be arranged: [`linear_example`](../lean/AllowedBins/Example.lean) gives a measurable best tree for $f=\frac12+x$, $w_n=\log n/n$ and any finite $S$. The proofs on paper assume that $nw_n/(\log n)^2\to\infty$.

**The failure of least squares** (Lean, [`sparse_mean`](../lean/AllowedBins/SparseMain.lean)) needs only a density in $H^1[0,1]$ that is bounded away from zero. The mean loss is then larger than every power $n^{-\delta}$.

**Likelihood without a least width** (Lean, [`no_floor`](../lean/NoFloor/Main.lean)) needs only a density in $H^1[0,1]$ that is bounded away from zero. The price depends on $S$ and the bounds on $f$, and Lean gives no number for it. The offered fractions may depend on the sample and on the bin, as long as they lie in $S$. The fit need only be within 1 of the best score minus price, for almost every sample. The loss and the number of bins must be measurable.
At $w_n=0$ a grown tree never ends. Pruning it means taking the best finite tree when each bin is offered only the one fraction that the growing rule picked, and the theorem covers this.
For $f=\frac12+x$, any finite $S$ and $w_n=0$ a measurable fit of this kind exists ([`linear_example`](../lean/NoFloor/Example.lean)).

*Idea.* Take a bin narrower than $n^{-3/4}$. There the density is so flat that cuts gain at most the sum of the Poisson deviances of the leaves. The leaves are independent, and each deviance has a bounded exponential moment, whatever the mean. So at a high price $\lambda$ the sum of $e^{\text{gain}/4-\lambda k/8}$ over all trees below the bin, where $k$ is the number of leaves, has a bounded mean.
A bin narrower than $\log n/n$ needs of order $\log n$ cuts below such a bin, which makes this sum larger than any fixed power of $n$. All other fits have bins of width at least $\log n/n$, and the second case applies. No human has read this.

For several fractions the referee found no error, but checked parts of the sample argument less closely than for Theorem 1.

**How high must the price be?** With one prescribed cut in every bin there is nothing to choose except where to stop. There is a critical price $t_{\mathrm c}$, the same for every rule that prescribes the cuts:

* **Lean**, [`critical_rate`](../lean/OneFraction/Main.lean): let $f\in H^1[0,1]$, for likelihood also bounded away from zero. For least squares $f$ may have zeros. Let the cut of each bin take a prescribed share of its width, which may differ from bin to bin but stays in $[\eta,1-\eta]$ for some $\eta>0$. Let $nw_n/\log n\to\infty$ and $n^{1/3}w_n\to0$. Likelihood has the rate $O(n^{-2/3})$ if $\lambda>t_{\mathrm c}$ and loses it if $0\le\lambda<t_{\mathrm c}$. For least squares the critical price is $t_{\mathrm c}\max f$. This holds for the best tree and for the best pruning of a full tree.
* **Lean**, [`below`](../lean/OneFraction/Below.lean): below the critical price $n^{2/3}$ times the expected loss tends to infinity for every $w_n>0$ with $n^{1/3}w_n\to0$, however small.
* **Lean**, examples: for $f=\frac12+x$, the share $\frac25$ and $w_n=n^{-1/2}$, likelihood has the rate at price 4.5 and not at 4.25 ([`linear_example`](../lean/OneFraction/Main.lean)). With $w_n=n^{-2}$ it also loses the rate at 4.25 ([`thin_example`](../lean/OneFraction/Main.lean)). For $f=2x$ and $w_n=n^{-1/2}$ least squares has the rate at price 9 and not at 8 ([`zero_example`](../lean/OneFraction/Main.lean)).
* The price $\lambda=t_{\mathrm c}$ itself is open.
* $4.25<t_{\mathrm c}\le4.45$ (**Lean**, [`critical_bounds`](../lean/PricedTree/Numbers.lean)). The kernel of Lean checks the integer calculation.

The price $t_{\mathrm c}$ is defined on pure noise. Give each node $v$ of the infinite binary tree an independent standard normal variable $Z_v$. Let $G_j(t)$ be the largest sum of $Z_v^2-t$ over the cuts of a pruned tree, with cuts at the first $j$ levels only.
Then $t_{\mathrm c}$ is the least price at which $\mathbb EG_j(t)$ stays bounded as $j\to\infty$. It exists, and the mean is bounded exactly for $t\ge t_{\mathrm c}$. If $t_k>1$ solves $t_k-1-\log t_k=2\log k$, then $t_2\le t_{\mathrm c}\le t_4$, which is about $3.69$ to $5.47$
(**Lean**, [`critical_price`](../lean/PricedTree/Main.lean), with [`exists_price`](../lean/PricedTree/Main.lean) for $t_k$ and [`gain_greatest`](../lean/PricedTree/Field.lean) for $G_j$ as a maximum over trees. The decimals are in [`price_two`](../lean/SmallClaims/Prices.lean) and [`price_four`](../lean/SmallClaims/Prices.lean)).

*Idea of `critical_rate`.* Only bins narrower than $n^{-1/3}$ matter, since there are $O(n^{1/3})$ wider ones. In a narrow bin the density is nearly flat, so a cut gains about $Z^2$ for likelihood and $f(x)Z^2$ for least squares, up to the squared bias it removes. Given its count, a bin splits its observations by a binomial law. The largest gain below a bin is a convex increasing function of these gains, so binomial splits can be compared with normal ones in the convex order, cut by cut. Above the critical price each of the $O(n^{1/3})$ blocks of width about $n^{-1/3}$ then has a bounded expected number of extra bins.
Where $f$ may be zero, least squares compares each split with its mean given the count of the bin. What remains are terms from the change of $f$ inside a bin, and their sum over all bins of all generations has mean $O(n^{1/3}+\log n)$.
Below the critical price the expected gain in a block exceeds any bound if one searches a fixed number of generations deep, and the loss is at least a constant times the total gain. This compares the winner only with bins of width of order $n^{-1/3}$, so the least width does not matter. No human has read this.

So AIC's price, 2 for likelihood, is too low here. Each cut in pure noise gains only 1 on average, but pruning searches very many subtrees for a lucky one. *Stopping early* does not search, since each cut must pay for itself. In the local model with one random cut per bin it has a finite expected cost at every price above $0.455$, so also at 2
(**Lean**, [`early_safe_at`](../lean/RandomCuts/Stop.lean); at every price up to $0.4549$ it is infinite, [`early_unsafe_at`](../lean/RandomCuts/Stop.lean)). Price pruning without a floor has unbounded expected cost there at every price from $0$ to $3.69$ (**Lean**, [`price_unsafe`](../lean/RandomCuts/Stop.lean)). The proofs are in [raw-trees](../notes/raw-trees.md#2-a-test-at-each-cut) and [grow-and-prune](../notes/grow-and-prune.md#4-a-price-per-bin).

The two drafts also give the leading constant of the loss in several cases, up to a possible oscillation in $\log n$.

**Is the global fit better?** Its score is, by definition. Its loss often is not. For $S=\{0.4,0.6\}$, $f=\frac12+x$, $n=32768$ and $w=n^{-1/3}/4$ (Simulation, [data](../sim/adaptive_price/README.md)), in units of $n^{-2/3}\int(f|f'|)^{2/3}$,
the loss at price 2 is 3.08 for the global fit and 1.92 for CART. At price 9 both have 1.60. At a low price the global fit uses its extra freedom to find more noise. No theorem orders the two at their best prices.

## 4. How bad is choosing the cuts?

These results are in the local model, on a long interval. The constant for a sample is the cost per unit of length.

* **More choice hurts in the end.** Offer $M$ independent uniform cuts in each bin, and grow by the largest gain in the data. The best pruning then costs at least of order $(\log\log M)^{2/3}$ per unit of length. More exactly, for all large $M$ and all lengths
  $l\ge(\log\log M)^{1/3}$ its mean cost is at least $10^{-8}(\log\log M)^{2/3}\,l$ (**Lean**, [`cart_mean`](../lean/RandomCuts/CartMain.lean)). With $10^{-7}$ in place of $10^{-8}$ the bound holds for the cost itself, for all prunings at once,
  with probability tending to one ([`cart_low`](../lean/RandomCuts/CartMain.lean)). How large $M$ must be was not computed. [The proof](../notes/why-cart-fails.md) is the one for samples in section 1.
* **Greedy splitting with known $f$ does not suffer.** Its cost per unit of length has a limit for every $M$ (**Lean**, [`random_cuts_constant`](../lean/RandomCuts/Main.lean)). The limits stay bounded as $M\to\infty$
  (**Lean**, [`greedyConst_bounded`](../lean/RandomCuts/CalmMain.lean)). In fact one constant $C$ bounds the mean cost by $Cl$ for all $M\ge1$ and all lengths $l\ge1$ (**Lean**, [`greedy_bounded`](../lean/RandomCuts/CalmMain.lean)). Lean gives no value for $C$.
  The same holds for all cuts at once, without a least length, after any number of rounds and in the limit (**Lean**, [`all_cuts_bounded`](../lean/SmallClaims/AllCuts.lean)). No human has read this.
* **Even a little choice hurts.** Always cut in the middle, then let each cut move by at most a share $\varepsilon$ of the bin. CART with the best pruning gets worse by order $\sqrt\varepsilon$, and greedy splitting with known $f$ gets better by order $\sqrt\varepsilon$.
  Exactly: start from the interval $[0,l]$, for any fixed $l>0$. For all small $\varepsilon$ the mean cost of CART rises by at least $c\sqrt\varepsilon$ and at most $C\sqrt\varepsilon$, and that of greedy splitting falls by at least $c\sqrt\varepsilon$ and at most $C\sqrt\varepsilon$
  (**Lean**, [`window_cuts`](../lean/WindowCuts/Main.lean)). The constants, and how small $\varepsilon$ must be, depend on $l$, so this says nothing about the cost per unit of length on long intervals. Lean gives no values.
  The limits of the two changes divided by $\sqrt\varepsilon$ have explicit formulas (Paper, AI-refereed but the report was not kept, [proof](../notes/window-cuts.md#the-theorem)). No human has read this.
* **For each $M$ there is one limiting constant** for the best pruning, and it is strictly larger than that of the best partition (**Lean**, [`prune_constant`](../lean/RandomCuts/PruneMain.lean), [definitions](../lean/RandomCuts/Prune.lean), [notes](../notes/grow-and-prune.md#results)). Lean gives no size for the difference. No human has read this.

| Cuts offered | CART, best pruning | CART, best price |
|:--|--:|--:|
| The middle only | 0.73 | 1.42 |
| Best of 4 random cuts | 0.87 | 1.59 |
| Best of 16 random cuts | 0.95 | 1.70 |
| All cuts in the middle half | 0.89 | 1.79 |
| All cuts on a mesh of $\frac1{64}$ | 1.30 | 2.03 |
| *Equal bins of the best width* | 0.83 | |
| *Best partition* | 0.22 | |

(Simulation, [design and errors](../sim/cart/README.md), except for equal bins, where the value is exact.) With the best pruning, always cutting in the middle, without looking at the data, beats every version here that chooses.

### At real sample sizes

For $f=\frac12+x$, $n^{2/3}$ times the loss of the best pruning, least squares, cuts at midpoints (Simulation, [referee's run](../reviews/cart-width-referee.md), standard errors $0.03$ to $0.06$).
The best equal bins have the limit $0.83$.

| $n$ | Least width $n^{-1/3}$ | No least width, one observation |
|--:|--:|--:|
| 512 | 0.74 | 1.08 |
| 4096 | 0.84 | 1.26 |
| 32768 | 0.88 | 1.44 |

* A small floor does visible harm, but such numbers cannot confirm a double logarithm.
* Without knowledge of $f$ things are worse. For $f=2x$, $n=10^5$, at least 5 observations per bin and ten-fold cross-validation of the price, CART has $2.1$, in units of $n^{-2/3}\int(f|f'|)^{2/3}$. Its best pruning has $1.26$ (Simulation, [table](../sim/cart/README.md#samples)).
* The constant in front of the floor matters. At least $\frac12n^{2/3}$ observations per bin has the right order, but gave a *worse* best pruning in that study.

## 5. Cuts in the middle half against equal bins

Allow every cut that leaves at least a quarter of the bin on each side. With a least width of $a\log n/n$ and a high price this has the rate, by section 2. The question is the constant. **Does CART lose to equal bins even with the best pruning?** In simulations it does, $0.89$ to $0.92$ against $0.83$. A
proof exists only for growth inside given blocks.

Divide the line into blocks of twice the best equal width. Two equal bins cost 3 per block, on average.

| Growth | Cost per block, best pruning | Status |
|:--|:--|:--|
| One CART cut in each block, merging of blocks allowed | More than $3.001$ | Lean, [`local_blocks`](../lean/MiddleCut/Local.lean); for samples [`middle_half_sample`](../lean/MiddleCut/Sample.lean) |
| Any depth in each block, no merging | At least $3.020$ | Lean, conditional on three numerical bounds, [`any_depth`](../lean/DeepCut/Local.lean). The bounds are Computer-assisted, [note](../notes/cart-two.md) |
| Any depth in each block, merging of blocks allowed | At least $3.015$ | The same, [`any_depth_joined`](../lean/DeepCut/Local.lean) |
| From one long interval | More than $1.059$ | Computer-assisted, [draft](../notes/cart-propagation.md#8-one-long-root), not refereed |
| From one long interval, 128 to 256 blocks | $3.28$ to $3.32$ | Simulation, [table](../sim/cart/README.md#one-root-across-a-doubling-of-length) |

**The first row for samples** (Lean, `middle_half_sample`). Let $f$ be a positive $C^1$ density on $[0,1]$ whose slope is nowhere zero. Divide $[0,1]$ into blocks of width $\rho$ with $nf'^2\rho^3/f\to48$ uniformly, which is twice the best local width.
In each block let CART cut in the middle half, with a gain within $o(1/n)$ of the largest one there. Then for all large $n$ the loss of every pruning is at least a random variable with mean at least $\frac{3.001}3Kn^{-2/3}$.
Here $K=\frac{3}{2\sqrt[3]6}\int_0^1|ff'|^{2/3}$ is the constant of the best fixed bins. The pruning may depend on the sample and on $f$.
For $f(x)=\frac37(1+x)^2$ the blocks are equal, and all hypotheses hold ([`square_sample`](../lean/MiddleCut/Example.lean)). The blocks are given in advance and use $f$. The proof is in the [note](../notes/cart-blocks.md). No human has read it.

**The rows for any depth** (Lean, conditional, `any_depth`). CART cuts every block and both of its parts, each time at the largest gain in the middle half. Below that any cuts are allowed, so trees that CART grows further are included.
Then one random variable with mean at least $3.020$ per block is below the true cost of every pruning that does not join blocks. The hypothesis is [`Charges`](../lean/DeepCut/Local.lean): three functions of one Brownian path cover the savings of the two generations, and their means are at most $0.024$, $1.371$ and $0.585$.
Lean does not prove it. The bounds come from a program and from error bounds done by hand. An AI agent checked the argument and ran the program again, with the same sums. The CART cuts exist for every path ([`side_example`](../lean/DeepCut/Example.lean)). These two rows are about Brownian blocks. For samples the step is on paper only. No human has read this.

**From one long interval the question is open.** CART chooses its bins by looking at the noise, so a bin deep in the tree is not a typical piece of Brownian motion. The attempts are listed in [the status page](../notes/cart-status.md).
A branch that is not merged, `codex/cart-packing`, reports a bound of about $2.10$ (Computer-assisted, not refereed). The goal is 3.

## Open

* The order of the loss for all real cuts when $n^{-1-\epsilon}<w_n<(\log n)^3/n$, in particular at $w_n=\frac1n$.
* A matching upper bound in part 3 of Theorem 1, for cuts at midpoints.
* Is CART with the best pruning worse than equal bins for an ordinary number of candidate cuts, or for the middle half from one interval?
* The lowest price for a global fit with several fractions, and for likelihood without any floor.

## Earlier work

The [literature check](../../literature/trees-and-hindsight.md) lists what was opened. Everything below was, except where noted.

* **That greedy trees prefer cuts near the ends is known.** Later papers trace it to Morgan and Messenger (1973) and to the CART book of Breiman, Friedman, Olshen and Stone (1984), which we have not opened. [Ishwaran (2015)](https://doi.org/10.1007/s10994-014-5451-2) restates the result for independent noise
  (Theorem 4). He defends such cuts in deep trees of a forest, since they keep the sample in the other part large.
* [Cattaneo, Klusowski and Tian](https://arxiv.org/abs/2211.10805) prove it for regression with a constant function (Theorem 4.1), and find a factor $\sqrt{\log\log n}$ in the error of a single cut at a point (Theorem 4.2). So the source of our double logarithm is known.
* [Xu, Cai and Tan](https://arxiv.org/abs/2608.15649) show that end cuts persist when the function varies by less than the noise in the cell (Theorem 7.2). Stopping at a small gain gives the error $(\log n/n)^{1/3}$ at every point where the function is Lipschitz, if each cell has a cut that removes a fixed share
  of its variance (Theorem 3.1). For $\sqrt x$ no single least leaf size is right at both ends (Theorem 6.1). This does not conflict with Theorem 1: $\sqrt x$ is not $C^1$ at zero, and their upper bound lies above our lower bound.
* [Fedchenko](https://arxiv.org/abs/2612.46357) has a limit law for the size of the smaller side of a noise cut (Corollary 1). [Mazumder and Wang](https://arxiv.org/abs/2310.17114) get the rate $n^{-2/3}$ up to logarithms for CART of a chosen depth, for linear regression functions (Theorem 2.3 and Example 2.1).
* [Gey and Nédélec (2005)](https://doi.org/10.1109/TIT.2004.840903) bound the risk of pruned CART *given the grown tree*, and say that approximation results for CART are lacking. Our question is how good the grown tree can be.
* Ram and Gray (2011) grow and prune density trees by squared error. We have read only the part on their algorithm ([comparison of methods](../notes/split-literature-trees.md#f-what-the-methods-do)).

The check did not find the equivalence in Theorem 1, for the total loss over all prunings, or the power $\frac23$ of the double logarithm. The search was limited.
