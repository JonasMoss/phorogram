# Histogram trees grown from the data

*Written by an AI agent. No human has read this. A [limited literature check](../../literature/trees-and-hindsight.md) found earlier results close to ours,
see [below](#earlier-work). Nothing here is claimed to be new.*

## The answer

CART builds a histogram by splitting. Start with one bin, make the cut that improves the fit most, and go on in the two parts. Then *prune*:
undo cuts that were not worth it, for example those that improve the fit by less than a fixed *price* per bin. Equal bins of a good width have expected squared error of order $n^{-2/3}$. When does CART reach that rate?

**It is enough that growing ends with bins of about the right width.** If all bins of the finished tree have width of order $n^{-1/3}$, the tree has the rate. It does not matter which cuts were made, or which fixed price per bin is used to prune it.
This is [Theorem 1](#one-rate-for-every-rule).

**With every cut on offer, it is also necessary.** Each bin must then be forced to have width of order $n^{-1/3}$, or to hold of order $n^{2/3}$ observations.
With a smaller least size the loss is of larger order, and no pruning repairs it, not even one that knows the density.

![One bin with its signal, its noise and two cuts](../notes/cart-one-bin.png)

*Why. One simulated bin, picked for clarity. CART cuts where the gap between signal and noise is largest. Near the ends of the bin the signal is weakest and the noise is wildest. So CART finds the noise. Pruning can drop a cut or keep it, but it cannot move it.
The blue cut is that of a rule that [knows the density](#4-cart-and-greedy-splitting).*

**The way out is to restrict the cuts.** Then the bins may be much smaller during growth, if pruning is strict enough:

| Which cuts CART may choose from | Enough for the rate $n^{-2/3}$ | Pruning | Status |
|:--|:--|:--|:--|
| All | Least width $\asymp n^{-1/3}$ or least count $\asymp n^{2/3}$, and nothing less | Any fixed price per bin, or none | Lean, [Theorem 2](#1-all-cuts) |
| Those that leave a share $\eta$ of the count on each side | Nothing more | Stop at $n^{2/3}$ observations | Lean, [corollary](#2-balance-instead-of-a-floor) |
| Those that leave a share $\eta$ of the width on each side | Least width at least $a\log n/n$ | A high fixed price | Lean, [Theorem 4](#a-high-price) |
| Finitely many fractions of the width | The same. Nothing with likelihood | A high fixed price | Lean, [Theorem 4](#a-high-price) |

Two warnings:

* **This is about the exact rate, for smooth densities and the total loss.** For a small least size our lower bound is above the rate only by a factor $(\log\log n)^{2/3}$, and its proof says nothing at ordinary sample sizes.
  So this is not advice to prefer a least width. Stopping when the gain is small is known to reach the rate up to logarithms, and adapts better ([earlier work](#earlier-work)).
* **The rate is not the whole story.** With least width $n^{-1/3}$ the best pruning is only about as good as the best equal bins in our [simulations](#at-real-sample-sizes).

## Setting

Names after *short:* are readable restatements of the theorems in Lean, collected in [one folder](../lean/Survey/README.md).

Draw $X_1,\dots,X_n$ independently from a density $f$ on $[0,1]$. A bin $I$ with $N_I$ observations has height $N_I/(n|I|)$, and the loss of a
histogram $H$ is $\int(H-f)^2$. The fit is measured by one of two scores:
$$\text{least squares: } n\int H^2,\qquad\text{likelihood: } 2\sum_i\log H(X_i).$$

* **Growing.** From the bin $[0,1]$, always make the allowed cut that raises the score most, until the tree is *full*, which means that no allowed cut is left.
* **Pruning.** Stop earlier on some branches. The cuts that remain stay where they were, and heights come from the same sample.
* **Price pruning** picks the pruning with the largest score minus $\lambda$ per bin. The price is **the same for each bin**, for both scores. (The least squares price in [width and price](width-and-price.md#setting) is mostly proportional to the height, so the two cannot be compared directly.)
* **The best pruning** has the least true loss. It needs $f$, so it is a benchmark: no pruning does better on this tree. One pass from the leaves up finds it (Lean, [`best_pruning`](../lean/Patterns/Pruning.lean)).
* **A floor** is a least width $w$ or least count $k$ for every bin, fixed before the data are seen. Both may depend on $n$.

Write $a\asymp b$ if $a/b$ stays between two positive constants. $H^1[0,1]$ are the absolutely continuous functions with $\int f'^2<\infty$. The other symbols are in the [common table](../README.md#symbols), with $J=\int(f|f'|)^{2/3}$.

**The local picture** is the [local model](oracle-loss.md#why): slope one, Brownian noise, length measured in [natural lengths](oracle-loss.md#natural-lengths). A bin
of length $u$ costs $\frac1{12}u^3$ for being flat, plus noise. A cut at fraction $p$ has signal $s=\frac12u^{3/2}\sqrt{p(1-p)}$ and noise $Z$, a standard normal variable for each fixed $p$.
It changes the true cost by $Z^2-s^2$. The data show the gain $(s-Z)^2$. The *constant* of a rule is its cost per natural length, so its loss is about that constant times $J\,n^{-2/3}$.
Equal bins of the best length have $C_{\rm fix}\approx0.8255$.

## One rate for every rule

A *rule* says for each bin which cuts are allowed.

**Theorem 1** (Lean, [`rule_rate`](../lean/Greedy/GrownFit.lean)). *Let $f\in H^1[0,1]$ be a density, and let $a,c,\varepsilon>0$, $C'>0$ and a price $\lambda\ge0$ be given. There are $K$ and $N$ such that the following holds for all $n\ge N$, all $h$ with $cn^{-1/3}\le h\le1$ and every rule, which may depend on the sample. Suppose that*

* *allowed cuts lie inside the bin,*
* *on every sample, every bin of every tree of allowed cuts has width at least $h$ or at least four observations, and*
* *on samples where the share of observations in every interval is within $\varepsilon h$ of its probability, all bins of full trees have width between $ah$ and $C'h$.*

*Let $G$ be a full tree, and $P$ a pruning of $G$ whose score minus $\lambda$ per bin is at least that of $G$, with least squares or likelihood. Then the expected loss of $P$ is at most $Kh^2$.*

* **What $P$ can be.** The full tree $G$ itself, and price pruning. The best pruning loses no more than $G$, so it has the bound too (Lean, [`RiskLe.cart`](../lean/Greedy/GrownFit.lean)). $G$ need not be grown by CART.
* **One bound for all trees.** For each rule, one integrable function of the sample with mean at most $Kh^2$ bounds the loss of all these $P$ at once, for every $G$ and both scores. So ties may be broken in any way, and no tree has to be chosen in a measurable way. This is so in all the Lean theorems of sections 1 and 2, except where we ask for measurability.
* **Idea.** On most samples the bins of $G$ have width about $h$. Then its bias is of order $h^2$, and its noise of order $\frac1{nh}\le h^2/c^3$. A pruning whose score is as good cannot have lost much more. The other samples are so rare that the crude bound from the second condition is enough.

**Four cases** (Lean, each from Theorem 1). *The expected loss is at most $Kh^2$ for all large $n$ and all $h$ with $cn^{-1/3}\le h\le1$, for each $c>0$ and each fixed price $\lambda\ge0$ in price pruning. $K$ does not depend on $n$ or $h$.*

| Allowed cuts | $h$ | For which trees | Density in $H^1[0,1]$ | Lean |
|:--|:--|:--|:--|:--|
| Midpoints between observations, least width $w$, least count $k$ | $\max(w,k/n)$ | full, price pruning, best pruning | bounded away from zero | [`floor_rate`](../lean/Greedy/GrownFloor.lean) |
| Every real number, least width $w$ | $w$ | the same | any | [`real_rate`](../lean/Greedy/GrownTheorem.lean) |
| Fractions of the width from a finite set with a member in $(0,1)$, least width $w$ | $w$ | the same, and the [global fit](#a-high-price) | any | [`menu_rate`](../lean/Greedy/GrownMenu.lean) |
| Midpoints that leave a share $\eta\in(0,\frac12)$ of the count on both sides. Stop at $n^{2/3}$ observations | $n^{-1/3}$ | the stopped tree, best pruning | bounded away from zero | [`balance_rate`](../lean/Greedy/GrownBalance.lean), [section 2](#2-balance-instead-of-a-floor) |

The density $f=\frac12+x$ satisfies the conditions in all four rows (Lean, [`line_smooth`](../lean/Greedy/GrownExample.lean)), and for almost every sample the trees exist ([`fits_exist`](../lean/Greedy/GrownExample.lean)). The next section shows that $h^2$ is the right order, and what happens when $h$ is smaller.

## 1. All cuts

Two kinds of cuts are covered, each with a *least size* $h$:

* cuts at the midpoints between consecutive observations, if both parts have width at least $w$ and at least $k\ge1$ observations. Then $h=\max(w,k/n)$.
* cuts at every real number, if both parts have width at least $w>0$. Then $h=w$.

**Theorem 2** (Lean, declarations below the theorem, [proof on paper](../note/cart-width.tex)). *Let $f$ be a positive, nonconstant $C^1$ density on $[0,1]$, let $h\le1$, and use either score.*

1. *The best pruning has expected loss $O(n^{-2/3})$ if and only if $h\asymp n^{-1/3}$.*
2. *If $h\ge c\,n^{-1/3}$ for some $c>0$, then the best pruning, the full tree and price pruning at any fixed $\lambda\ge0$ all have expected loss of order $h^2$.*
3. *If $n^{1/3}h\to0$, put $M=\min(n^{1/3},1/(n^{1/3}h))$. For some $c_f>0$, with probability tending to one, every pruning at once has*
$$n^{2/3}\int(H-f)^2\ \ge\ c_f\,(\log\log M)^{2/3}.$$

*In Lean.* Both kinds of cuts at once: [`rate_iff`](../lean/Survey/Trees.lean), [`large_floor`](../lean/Survey/Trees.lean) and [`small_floor`](../lean/Survey/Trees.lean) are parts 1 to 3. Midpoints: [`usual_rate_iff`](../lean/Greedy/GrownOnly.lean), [`floor_order`](../lean/Greedy/GrownTheorem.lean), [`no_floor`](../lean/Greedy/GrownOnly.lean).
Every real number: [`real_order`](../lean/Greedy/GrownTheorem.lean) is part 2, [`real_no_floor`](../lean/Greedy/GrownOnly.lean) part 3. The bound in part 3 also holds for the expected loss ([`no_floor_risk`](../lean/Greedy/GrownRows.lean), [`real_no_floor_risk`](../lean/Greedy/GrownRows.lean)).

* **In words.** A fixed least count, such as 5 or 50, is not enough. A floor that is too large fails as well, since wide bins are too flat.
* **Constants.** In part 2 they depend on $f$, $\lambda$ and $c$, in part 3 on $f$ only. How large $n$ must be in part 3 depends on the sequence of floors.
* **Less smoothness.** For midpoints, "if" in part 1 needs only a density in $H^1[0,1]$ that is bounded away from zero (Lean, [`floor_usual_rate`](../lean/Greedy/GrownTheorem.lean)).
* **Example.** $f=\frac12+x$, for part 3 with a least count of five ([GrownOnly.lean](../lean/Greedy/GrownOnly.lean)). [Grown.lean](../lean/Greedy/Grown.lean) has the model of a grown tree.
* **Part 3 is asymptotic only.** With all constants set to one, the range of scales in the proof is empty until $n$ is about $10^{11}$, and $c_f$ was not computed.

*Idea of part 2.* The upper bound is Theorem 1. For the lower bound, take an interval where $|f'|\ge b>0$. With high probability all bins there have width at least a multiple of $h$, and a bin of width $u$ has bias at least $b^2u^3/12$. Part 1 follows from the other two.

### Why pruning cannot repair the cuts

This is the idea of part 3, in the local picture.

**CART finds large noise.** At every fixed position the noise is standard normal. At distance $d$ from an end it is an average over the short piece, so every halving of $d$ gives a partly fresh draw.
If cuts may come within a share $\frac1M$ of the ends, there are about $\log M$ such draws. The largest of them, squared, is about $m^2=2\log\log M$. In a short bin the signal is weak everywhere, so the best-looking cut has noise of about this size.

**Pruning only chooses how many such cuts to keep.** Suppose the pruned tree has bins of about $u$ natural lengths. The bias costs $\frac1{12}u^2$ per unit of length. The cuts that were kept cost about $m^2$ each, one per bin, so
$m^2/u$ per unit of length. The best compromise is $u\asymp m^{2/3}$, with cost $\asymp m^{4/3}\asymp(\log\log M)^{2/3}$.

**The hard step.** CART also chose the bins. Could it have led itself into calm bins, where even the largest noise is small? One end of such a bin is an earlier cut, where the noise peaked. The path would have to be a peak from both sides and yet quiet right next to it. That is so unlikely that it stays rare after trying every possible place
([the estimate](../notes/why-cart-fails.md)).

### Cuts at every real number

Here the exact order is known, except for a range of very small widths.

**Theorem 3** (Lean, declarations in the table; short: [`real_cuts`](../lean/Survey/Trees.lean), [proof on paper](../note/cart-limits.tex) for $f\in C^2$). *Let $f$ be a positive $C^1$ density on $[0,1]$ with $f'\ne0$ everywhere on $[0,1]$. Let cuts be at every real number, with least width $w>0$ and no least count, and let $\varepsilon>0$ be fixed. The expected loss of the best pruning has the following order.*

| Least width | Score | Order of the expected loss | Lean |
|:--|:--|:--|:--|
| $\varepsilon n^{-1/3}\le w\le1$ | either | $w^2$ | [`real_order`](../lean/Greedy/GrownTheorem.lean) |
| $w\ge(\log n)^3/n$, $n^{1/3}w\to0$ | either | $n^{-2/3}\bigl(\log\log\frac{n^{-1/3}}{w}\bigr)^{2/3}$ | [`no_floor_order`](../lean/Greedy/GrownMatch.lean) |
| $n^{-2}\le w\le n^{-1-\varepsilon}$ | least squares | $(n^2w)^{-2/3}$ | [`ls_tiny_order`](../lean/Greedy/GrownTinyOrder.lean) |
| $e^{-n}/n\le w\le n^{-1-\varepsilon}$ | likelihood | $n^{-2/3}\bigl(\log\frac1{nw}\bigr)^{2/3}$ | [`log_tiny_order`](../lean/Greedy/GrownTinyOrder.lean) |

*For smaller widths than in the last two rows the loss does not tend to zero.*

* **The lower bounds need less.** A positive, nonconstant $C^1$ density is enough, and they hold for all prunings at once. The first two rows are Theorem 2. For the last two it is enough that $nw\to0$, and the bounds also hold with probability tending to one (Lean, [`ls_tiny`](../lean/Greedy/GrownTinyLow.lean), [`log_tiny`](../lean/Greedy/GrownTinyLow.lean)).
* **Between $n^{-1-\varepsilon}$ and $(\log n)^3/n$** the exact order is open. For all positive $w<n^{-2/3}$ the expected loss is at least of order $n^{-2/3}(\log\log n)^{2/3}$ (Lean, [`real_no_floor_risk`](../lean/Greedy/GrownRows.lean)).
* **Example.** Let $f=\frac12+x$. For $w=n^{-1/2}$ the second row applies ([GrownMatch.lean](../lean/Greedy/GrownMatch.lean)). For $w=n^{-3/2}$ the order with least squares is $n^{-1/3}$.
* **Idea of the upper bounds.** Prune at the first bin of the right length, or just before the first very uneven cut. The bins that remain are long, so they have little noise. In the second row few stop early, since that takes a large jump of the noise right next to an earlier cut, where the noise already had a peak.
* **Very small widths fail for another reason.** With cuts anywhere, the best cut always lies right at an observation. The next cut can then shave off a tiny bin around that observation. Its height, and with least squares its score, is enormous.

## 2. Balance instead of a floor

If long bins cannot be cut near their ends, the tree always passes through a partition into bins of useful size. Pruning can stop there.

**Corollary of Theorem 1** (Lean, [`balance_rate`](../lean/Greedy/GrownBalance.lean); short: [`balanced_counts`](../lean/Survey/Trees.lean), [proof on paper, section 3](../note/cart-width.tex)). *Let $f$ be a density in $H^1[0,1]$ that is bounded away from zero, for example a positive $C^1$ density, and let $0<\eta<\frac12$. Grow with either score and cuts at midpoints, with no floor, but give each part at least a share $\eta$ of
its parent's observations. On each branch stop at the first bin with at most $n^{2/3}$ observations. The expected loss is $O(n^{-2/3})$. So is that of the best pruning.*

*Proof.* Allow only cuts of bins with more than $n^{2/3}$ observations that leave the share $\eta$ on both sides. The stopped tree is then full, and all its bins have at least $\eta n^{2/3}$ observations. A larger bin has an allowed cut near its median, if $n$ is large. So on typical samples the bins have shares, and hence widths, of order $n^{-1/3}$, and Theorem 1 applies. $\square$

### A high price

Now let each part keep a share of its parent's *width*. There are two ways to fit:

* **Grow, then prune**, as above. CART commits to the best cut now.
* **Global fit.** Among all trees with offered cuts, take the one with the best score minus price. A cut can now be chosen for the sake of later cuts.

**Theorem 4** (Lean, declarations in the table; short: [`high_price`](../lean/Survey/TreePrices.lean), [`low_width`](../lean/Survey/TreePrices.lean)). *Let $f\in H^1[0,1]$ be a density and $0<\eta\le\frac12$. Every bin is offered at least one cut, and every offered cut leaves at least the share $\eta$ of the width on both sides. All bins have width at least $w$. For both ways of fitting, at a price $\lambda$ per bin, the loss has these bounds.*

| | Offered cuts | Score | Least width | Price | Loss | Lean |
|:--|:--|:--|:--|:--|:--|:--|
| 1 | A finite set $S$ of fractions | either | $n^{1/3}w\to c>0$ | any fixed $\lambda\ge0$ | mean $O(n^{-2/3})$ | [`menu_usual_rate`](../lean/Greedy/GrownMenu.lean) |
| 2 | Any | either | $n^{1/3}w\to0$ and $w\ge a\log n/n$ for a fixed $a>0$ | high enough | mean $O(n^{-2/3})$ | [`balanced_rate`](../lean/AllowedBins/Menus.lean), for a fixed finite set [`finite_menu_rate`](../lean/AllowedBins/Menus.lean) |
| 3 | From a finite set $S$ | likelihood | $n^{1/3}w\to0$, also $w=0$ | high enough | mean $O(n^{-2/3})$ | [`no_floor`](../lean/NoFloor/Main.lean) |
| 4 | Any | least squares | $w=o(\log n/n)$ | any fixed $\lambda\ge0$ | at least $n^{-\delta}$ for each $\delta>0$ and large $n$ | [`sparse_fails`](../lean/AllowedBins/SparseMain.lean), [`sparse_mean`](../lean/AllowedBins/SparseMain.lean) |

*In rows 2 and 3 with likelihood, and in row 4, $f$ is also bounded away from zero.*

* **Offers.** In rows 2 to 4 they may depend on the sample and on the bin, so a grown tree may choose its cuts in any way. A fraction is the share of the width that goes to the left.
* **How high.** The price in rows 2 and 3 depends on $\eta$ or $S$, on $a$ and on the bounds of $f$, not on $n$. Every higher fixed price works too. Lean gives no number for it. The mean number of bins is $O(n^{1/3})$.
* **Conditions on the fit.** In rows 2 to 4 it is enough that score minus price is within 1 of the best. In rows 2 and 3 the loss and the number of bins of the chosen tree must be measurable functions of the sample. For $f=\frac12+x$ and any finite $S$ there is such a global fit, for $w=\log n/n$ ([`linear_example`](../lean/AllowedBins/Example.lean)) and for $w=0$ ([`linear_example`](../lean/NoFloor/Example.lean)).
* **Row 4** holds with probability at least $1-\frac1n$, for all offers and all these fits at once, and for the mean. An example is $f=\frac12+x$, $w=\frac1n$ and halving ([`halving_fails`](../lean/AllowedBins/SparseMain.lean)).
* **At $w=0$** a grown tree never ends. Pruning it means a global fit in which each bin is offered only the one fraction that the growing rule picked. Row 3 covers this.

*Ideas.* Row 1 is Theorem 1, since a global fit is a pruning of a full tree and has at least its score minus price. Row 2 is a case of the theorem on [similar neighbours](width-and-price.md#5-fewer-partitions).
Row 3: in very narrow bins the cuts gain only noise, and a high price outweighs the number of trees ([more](../notes/grow-and-prune.md#8-samples-in-lean)). Row 4: some very narrow bins hold many more observations than they should, and least squares rewards them by more than any fixed price.
On paper, for smoother densities ($f\in C^2$) and under stronger conditions, there are AI-refereed proofs for [several fractions](../note/adaptive-trees.tex) ([report](../reviews/cart-width-referee.md)) and [one fraction](../note/priced-trees.tex) ([report](../reviews/allowed-bins-referee.md)).

## 3. How high must the price be?

Suppose every bin has *one* prescribed cut. Then there is nothing to choose except where to stop, and there is one critical price $\lambda_{\mathrm c}$, the same for every rule that prescribes the cuts.

**The critical price** (Lean, [`critical_rate`](../lean/OneFraction/Main.lean)). *Let $f\in H^1[0,1]$ be a density, for likelihood also bounded away from zero. Let the cut of each bin take a prescribed share of its width, which may differ from bin to bin but stays in $[\eta,1-\eta]$ for some $\eta>0$. Let $nw/\log n\to\infty$ and $n^{1/3}w\to0$. For the best tree, and for the best pruning of a full tree by score minus price, likelihood has the rate $O(n^{-2/3})$ if $\lambda>\lambda_{\mathrm c}$ and loses it if $0\le\lambda<\lambda_{\mathrm c}$. For least squares the critical price is $\lambda_{\mathrm c}\max f$.*

* **Its size** (Lean, [`critical_bounds`](../lean/PricedTree/Numbers.lean)). $4.25<\lambda_{\mathrm c}\le4.45$. The kernel of Lean checks the integer calculation.
* **Smaller widths do not help** (Lean, [`below`](../lean/OneFraction/Below.lean)). Below the critical price $n^{2/3}$ times the expected loss tends to infinity for every $w>0$ with $n^{1/3}w\to0$.
* **Examples** (Lean). For $f=\frac12+x$, the share $\frac25$ and $w=n^{-1/2}$, likelihood has the rate at price 4.5 and not at 4.25 ([`linear_example`](../lean/OneFraction/Main.lean)). With $w=n^{-2}$ it also loses the rate at 4.25 ([`thin_example`](../lean/OneFraction/Main.lean)). For $f=2x$ and $w=n^{-1/2}$ least squares has the rate at price 9 and not at 8 ([`zero_example`](../lean/OneFraction/Main.lean)).
* **Not covered:** the price $\lambda_{\mathrm c}$ itself.

**What $\lambda_{\mathrm c}$ is.** It is defined on pure noise. Give each node $v$ of the infinite binary tree an independent standard normal variable $Z_v$. Let $V_j(\lambda)$ be the largest sum of $Z_v^2-\lambda$ over the cuts of a pruned tree, with cuts at the first $j$ levels only.
Then $\lambda_{\mathrm c}$ is the least price at which $\mathbb EV_j(\lambda)$ stays bounded as $j\to\infty$. It exists, and the mean is bounded exactly for $\lambda\ge\lambda_{\mathrm c}$. If $\lambda_k>1$ solves $\lambda_k-1-\log\lambda_k=2\log k$, then $\lambda_2\le\lambda_{\mathrm c}\le\lambda_4$, which is about $3.69$ to $5.47$
(**Lean**, [`critical_price`](../lean/PricedTree/Main.lean), with [`exists_price`](../lean/PricedTree/Main.lean) for $\lambda_k$ and [`gain_greatest`](../lean/PricedTree/Field.lean) for $V_j$ as a maximum over trees. The decimals are in [`price_two`](../lean/SmallClaims/Prices.lean) and [`price_four`](../lean/SmallClaims/Prices.lean)).

*Idea.* In a bin much narrower than $n^{-1/3}$ the density is nearly flat, so a cut gains about $Z^2$ for likelihood and $f(x)Z^2$ for least squares. Above the critical price each stretch of width $n^{-1/3}$ then has a bounded expected number of extra bins.
Below it the expected gain there exceeds any bound if one searches deep enough, and the loss is at least a constant times the gain ([more](../notes/grow-and-prune.md#8-samples-in-lean)).

**AIC's price is too low here.** It is 2 for likelihood. Each cut in pure noise gains only 1 on average, but pruning searches very many subtrees for a lucky one. *Stopping early* does not search, since each cut must pay for itself. In the local model with one random cut per bin:

| Rule | Prices | Expected cost | Lean |
|:--|:--|:--|:--|
| Stop early | from $0.455$ on, so also 2 | finite | [`early_safe_at`](../lean/RandomCuts/Stop.lean) |
| Stop early | up to $0.4549$ | infinite | [`early_unsafe_at`](../lean/RandomCuts/Stop.lean) |
| Price pruning, no floor | from $0$ to $3.69$ | unbounded | [`price_unsafe`](../lean/RandomCuts/Stop.lean) |

The proofs are in [raw-trees](../notes/raw-trees.md#2-a-test-at-each-cut) and [grow-and-prune](../notes/grow-and-prune.md#4-a-price-per-bin).

**The constant.** The papers on [several fractions](../note/adaptive-trees.tex) and [one fraction](../note/priced-trees.tex) also give the leading constant of the loss in several cases, up to a possible oscillation in $\log n$ (Paper).

**Is the global fit better?** Its score is, by definition. Its loss often is not. For $S=\{0.4,0.6\}$, $f=\frac12+x$, $n=32768$ and $w=n^{-1/3}/4$ (Simulation, [data](../sim/adaptive_price/README.md)), in units of $Jn^{-2/3}$,
the loss at price 2 is 3.08 for the global fit and 1.92 for CART. At price 9 both have 1.60. At a low price the global fit uses its extra freedom to find more noise. No theorem orders the two at their best prices.

## 4. CART and greedy splitting

*Greedy splitting* is the same tree grown by a rule that knows $f$. It always makes the cut that lowers the *true* loss most. It has its own [entry](greedy.md).

| | Greedy splitting, sees $f$ and the sample | CART, sees the sample |
|:--|:--|:--|
| Largest where it cuts | $s^2-Z^2$, signal minus noise | $(s-Z)^2$, the gap between them |
| Noise at the cut | no more than in the middle, where the signal is strongest | about the largest on offer |
| When it stops | when no cut helps | it is pruned |
| More cuts to choose from | do no harm. One number bounds the mean cost per unit of length for all $M\ge1$ random cuts per bin and all lengths $T\ge1$ (Lean, [`greedy_bounded`](../lean/RandomCuts/CalmMain.lean)), and also for all cuts at once (Lean, [`all_cuts_bounded`](../lean/SmallClaims/AllCuts.lean)) | hurt in the end, see below |
| All cuts, from one bin, no floor | has the rate, for continuous $f$ with finitely many regular pieces (Lean, [Theorem 1 there](greedy.md#1-the-rate-from-one-bin)) | loses the rate, even with the best pruning (Lean, [Theorem 2](#1-all-cuts)) |
| What can go wrong | with few cuts on offer it can [get stuck](greedy.md#5-random-candidate-cuts) in a long bin | it finds noise |

So knowing $f$ helps when the cuts are made. With all cuts on offer, pruning is too late. The rest of this section is in the local model.

* **More choice hurts in the end.** Offer $M$ independent uniform cuts in each bin, and grow by the largest gain in the data. The best pruning then costs at least of order $(\log\log M)^{2/3}$ per unit of length. More exactly, for all large $M$ and all lengths
  $T\ge(\log\log M)^{1/3}$ its mean cost is at least $10^{-8}(\log\log M)^{2/3}\,T$ (**Lean**, [`cart_mean`](../lean/RandomCuts/CartMain.lean)). With $10^{-7}$ in place of $10^{-8}$ the bound holds for the cost itself, for all prunings at once,
  with probability tending to one ([`cart_low`](../lean/RandomCuts/CartMain.lean)). How large $M$ must be was not computed. [The proof](../notes/why-cart-fails.md) is the one for samples in section 1.
* **Even a little choice hurts.** Always cut in the middle, then let each cut move by at most a share $\varepsilon$ of the bin. Start from the interval $[0,T]$, for any fixed $T>0$. For all small $\varepsilon$ the mean cost of CART with the best pruning rises, and that of greedy splitting falls, by an amount between two positive multiples of $\sqrt\varepsilon$
  (**Lean**, [`window_cuts`](../lean/WindowCuts/Main.lean)). The multiples, and how small $\varepsilon$ must be, depend on $T$, so this says nothing about the cost per unit of length on long intervals.
  The limits of the two changes divided by $\sqrt\varepsilon$ have explicit formulas (Paper, AI-refereed but the report was not kept, [proof](../notes/window-cuts.md#the-theorem)).
* **For each $M$ there is one limiting constant** for the best pruning, and it is strictly larger than that of the best partition (**Lean**, [`prune_constant`](../lean/RandomCuts/PruneMain.lean), [definitions](../lean/RandomCuts/Prune.lean), [notes](../notes/grow-and-prune.md#results)). Greedy splitting has [one for each $M$ too](greedy.md#5-random-candidate-cuts).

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
* Without knowledge of $f$ things are worse. For $f=2x$, $n=10^5$, at least 5 observations per bin and ten-fold cross-validation of the price, CART has $2.1$, in units of $Jn^{-2/3}$. Its best pruning has $1.26$ (Simulation, [table](../sim/cart/README.md#samples)).
* The constant in front of the floor matters. At least $\frac12n^{2/3}$ observations per bin has the right order, but gave a *worse* best pruning in that study.

## 5. Cuts in the middle half against equal bins

Allow every cut that leaves at least a quarter of the bin on each side. With a least width of $a\log n/n$ and a high price this has the rate, by section 2. The question is the constant. **Does CART lose to equal bins even with the best pruning?** In simulations it does, $0.89$ to $0.92$ against $0.83$. A
proof exists only for growth inside given blocks.

Divide the line into blocks of twice the best equal width. Two equal bins cost 3 per block, on average.

| Growth | Cost per block, best pruning | Status |
|:--|:--|:--|
| One CART cut in each block, merging of blocks allowed | At least $3.001$ | Lean, [`local_blocks`](../lean/MiddleCut/Local.lean); for samples [`middle_half_sample`](../lean/MiddleCut/Sample.lean) |
| Any depth in each block, no merging | At least $3.020$ | Lean, conditional on three numerical bounds, [`any_depth`](../lean/DeepCut/Local.lean). The bounds are Computer-assisted, [note](../notes/cart-two.md) |
| Any depth in each block, merging of blocks allowed | At least $3.015$ | The same, [`any_depth_joined`](../lean/DeepCut/Local.lean) |
| From one long interval | More than $1.059$ | Computer-assisted, [draft](../notes/cart-propagation.md#8-one-long-root), not refereed |
| From one long interval, 128 to 256 blocks | $3.28$ to $3.32$ | Simulation, [table](../sim/cart/README.md#one-root-across-a-doubling-of-length) |

**The first row for samples** (Lean, `middle_half_sample`). Let $f$ be a positive $C^1$ density on $[0,1]$ whose slope is nowhere zero. Divide $[0,1]$ into blocks of width $\rho$ with $nf'^2\rho^3/f\to48$ uniformly, which is twice the best local width.
In each block let CART cut in the middle half, with a gain within $o(1/n)$ of the largest one there. Then for all large $n$ the loss of every pruning is at least a random variable with mean at least $\frac{3.001}3C_{\rm fix}J\,n^{-2/3}$, where $C_{\rm fix}J$ is the limit for the best fixed bins. The pruning may depend on the sample and on $f$.
For $f(x)=\frac37(1+x)^2$ the blocks are equal, and all hypotheses hold ([`square_sample`](../lean/MiddleCut/Example.lean)). The blocks are given in advance and use $f$. The proof is in the [note](../notes/cart-blocks.md).

**The rows for any depth** (Lean, conditional, `any_depth`). CART cuts every block and both of its parts, each time at the largest gain in the middle half. Below that any cuts are allowed, so trees that CART grows further are included.
Then one random variable with mean at least $3.020$ per block is below the true cost of every pruning that does not join blocks. The hypothesis is [`Charges`](../lean/DeepCut/Local.lean): three functions of one Brownian path cover the savings of the two generations, and their means are at most $0.024$, $1.371$ and $0.585$.
Lean does not prove it. The bounds come from a program and from error bounds done by hand. An AI agent checked the argument and ran the program again, with the same sums. The CART cuts exist for every path ([`side_example`](../lean/DeepCut/Example.lean)). These two rows are about Brownian blocks. For samples the step is on paper only.

**From one long interval the question is open.** CART chooses its bins by looking at the noise, so a bin deep in the tree is not a typical piece of Brownian motion. The attempts are listed in [the status page](../notes/cart-status.md).
A branch that is not merged, `codex/cart-packing`, reports a bound of about $2.10$ (Computer-assisted, not refereed). The goal is 3.

## Open

* The order of the loss for all real cuts when $n^{-1-\varepsilon}<w<(\log n)^3/n$, in particular at $w=\frac1n$.
* A matching upper bound in part 3 of Theorem 2, for cuts at midpoints.
* Is CART with the best pruning worse than equal bins for an ordinary number of candidate cuts, or for the middle half from one interval ([section 5](#5-cuts-in-the-middle-half-against-equal-bins))?
* The lowest price for a global fit with several fractions, and for likelihood without any floor.

## Earlier work

The [literature check](../../literature/trees-and-hindsight.md) lists what was opened. Everything below was, except where noted.

* **That greedy trees prefer cuts near the ends is known.** Later papers trace it to Morgan and Messenger (1973) and to the CART book of Breiman, Friedman, Olshen and Stone (1984), which we have not opened. [Ishwaran (2015)](https://doi.org/10.1007/s10994-014-5451-2) restates it for independent noise
  (Theorem 4), and defends such cuts in deep trees of a forest, since they keep the sample in the other part large.
* **So is the source of our double logarithm.** [Cattaneo, Klusowski and Tian](https://arxiv.org/abs/2211.10805) prove the preference for regression with a constant function (Theorem 4.1), and find a factor $\sqrt{\log\log n}$ in the error of a single cut at a point (Theorem 4.2).
  [Cattaneo, Klusowski and Yu](https://arxiv.org/abs/2509.11381) find it again in the largest error of causal trees, for a constant effect (Theorem 1). They call it open whether CART can be nearly optimal in mean square over larger classes of functions (p. 12).
  [Fedchenko](https://arxiv.org/abs/2612.46357) has a limit law for the size of the smaller side of a noise cut (Corollary 1).
* **Stopping at a small gain.** [Xu, Cai and Tan](https://arxiv.org/abs/2608.15649) show for regression that end cuts persist when the function varies by less than the noise in the cell (Theorem 7.2). Stopping at a small gain gives the error $(\log n/n)^{1/3}$ at every point where the function is Lipschitz, if each cell has a cut that removes a fixed share
  of its variance (Theorem 3.1). For $\sqrt x$ no single least leaf size is right at both ends (Theorem 6.1). This does not conflict with Theorem 2: $\sqrt x$ is not $C^1$ at zero, and their upper bound lies above our lower bound.
* **Balanced cuts.** [Zhang, Ji and Bradic](https://arxiv.org/abs/2402.11228), Theorem 2.2, have the rate $n^{-2/3}$ without a logarithm for regression with one Lipschitz covariate, if the cuts are at medians and each leaf has of order $n^{2/3}$ observations. So that leaves of this size are enough is known for median cuts. Whether they are needed is not treated there.
* **Cuts at fixed fractions.** With halving and a fixed threshold on the difference of the two counts, [Devroye and Hamdan](https://arxiv.org/abs/2203.08006) have the $L^1$ rate $n^{-1/3}$ for bounded decreasing densities (Theorem 2). With cuts at fixed fractions chosen by marginal likelihood, [Sha, Yu and Fong](https://arxiv.org/abs/2611.22796) have an $L^1$ rate up to a logarithm (Theorem 3).
* **Partitions that do not see the sample.** [Tan, Agarwal and Yu](https://arxiv.org/abs/2110.09626), Theorem 5.1, have a lower bound of order $n^{-2/3}$ for one covariate. The constant is not sharp.
* **A chosen depth.** [Mazumder and Wang](https://arxiv.org/abs/2310.17114) get the rate $n^{-2/3}$ up to logarithms for linear regression functions (Theorem 2.3 and Example 2.1).
* **Pruning.** [Gey and Nédélec (2005)](https://doi.org/10.1109/TIT.2004.840903) bound the risk of pruned CART *given the grown tree*, and say that approximation results for CART are lacking. Our question is how good the grown tree can be.
  Ram and Gray (2011) grow and prune density trees by squared error. We have read only the part on their algorithm ([comparison of methods](../notes/split-literature-trees.md#f-what-the-methods-do)).

The check did not find the equivalence in Theorem 2, for the total loss over all prunings, or the power $\frac23$ of the double logarithm. The search was limited.
