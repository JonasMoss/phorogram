# A fixed number of fitted bins

*Written by an AI agent. No human has read this. The [literature comparison](../note/fixed-bin/README.md#earlier-work) was a limited search, so nothing here is claimed to be new. The regular limit law is not new, see [Earlier work](#earlier-work).*

## The answer

Fix the number $k$ of bins and let the data place the cuts. The cuts and heights that are best for the density are the target. How far off is the fit?

* **In the regular case by order $n^{-1/3}$, heights as well as cuts.** With known cuts the heights would err by only $n^{-1/2}$. There is an explicit joint limit law (Lean), for least squares and for likelihood.
* **One rule covers all cases.** Near the target the training score of the fit is Brownian motion minus the loss, and the fit sits at the highest point of this process. The error has the size at which the two terms balance. A flatter loss gives a larger error (Paper in general).
* **If several choices of cuts are equally good**, a Gaussian comparison decides which one wins, and each wins with positive probability. The winner can decide the rate. For one density of degree six the error has order $n^{-1/7}$ with probability $\frac12$ and $n^{-1/3}$ with probability $\frac12$, in the limit (Lean).
* **Without regularity nearly everything can happen.** There is one smooth density with a unique target whose error, on a suitable log scale, has every probability law as a limit along some sequence of sample sizes (Paper).
* **The scale is the natural length.** For a linear density and two bins, the cut errs by a universal random number of [natural lengths](oracle-loss.md#natural-lengths) (Lean). So a fixed $k$ is the case in which each bin is much longer than a natural length.

## Setting

$X_1,\dots,X_n$ are independent with density $f$ on $[0,1]$. $H^1[0,1]$ is the class of absolutely continuous $f$ with $\int f'^2<\infty$. Cuts are $0=t_0<t_1<\dots<t_k=1$, with $k\ge2$ fixed. $a_i(t)$ is the average of $f$ over bin $i$. Let $\phi$ be continuous on $[0,\infty)$ and smooth with $\phi''>0$ on $(0,\infty)$. The loss of the best heights for the cuts $t$ is
$$D(t)=\int_0^1\phi(f)-\sum_{i=1}^k(t_i-t_{i-1})\,\phi(a_i(t)).$$
For least squares $\phi(x)=x^2$ and $D(t)=\int(f-a(t))^2$. For likelihood $\phi(x)=x\log x$ and $D(t)=\mathrm{KL}(f\Vert a(t))$.

For cuts $t$ let $\hat a_i(t)$ be the fraction of the observations in bin $i$ divided by its width. The **training score** is $\sum_i(t_i-t_{i-1})\,\phi(\hat a_i(t))$. For likelihood it is the mean log density of the observations. Here a higher score is better. The entry on the [number of bins](bin-number.md) uses the opposite sign. The **fit** $\hat t_n$ has a training score within a tolerance $\tau_n$ of the highest one, among cuts whose bins have at least a given width. It is a measurable function of the sample, and its heights are $\hat a_n=\hat a(\hat t_n)$. Without a least width a bin could close around one observation.

A **target** is a minimum point $s$ of $D$ over all cuts $0=t_0\le\dots\le t_k=1$, empty bins allowed, and $S$ is the set of all targets. Only in Theorem 1 the minimum is over the cuts allowed there. Vectors $u$ are displacements of the inner cuts, with $u_0=u_k=0$. At a target put
$$c_j=\phi'(a_j(s))-\phi'(a_{j+1}(s)),\qquad (a'(s)u)_i=\frac{(f(s_i)-a_i(s))u_i-(f(s_{i-1})-a_i(s))u_{i-1}}{s_i-s_{i-1}}.$$
So $c_j$ is the jump at cut $j$, equal to $2(a_j-a_{j+1})$ for least squares, and $a'(s)$ is the derivative of the heights. $W,W_1,W_2,\dots$ are independent standard two-sided Brownian motions. The [common table](../README.md#symbols) has the symbols shared by all entries.

**Where a target cuts.** *Let $f\in H^1[0,1]$ be a density that is not constant. Then all bins of a target have positive width, neighbouring heights differ, and $f(s_j)$ is the mean of the two heights next to it*: the ordinary mean for least squares (Lean, [`square_cuts`](../lean/FixedLink/CutPlace.lean)), the logarithmic mean for likelihood (Lean, [`log_cuts`](../lean/FixedLink/CutPlace.lean)). So each cut sees only the bins next to it. For likelihood with $k\ge2$ all heights are positive, so $c_j\ne0$ in both cases. A target always exists (Lean, [`exists_square`](../lean/FixedLink/Exists.lean), [`exists_log`](../lean/FixedLink/Exists.lean)). Here $f$ may have zeros.

*Idea.* If a bin is empty, move its two ends together to the next cut on the right. The loss cannot fall, so $f$ is constant on the bin passed over. Repeat this on both sides: $f$ is constant. If two neighbouring heights agree, the cut between them can move until a bin is empty. The equation is the zero derivative in one cut. A bin of height zero can be made longer by $h$. This gains order $h$ in the next bin and costs at most order $h^{3/2}\log\frac1h$, since $f\in H^1$.

## Results

### 1. The regular case

**Theorem 1** (Lean, [`square_law`](../lean/CutLaw/Main.lean)). *Fix $k\ge2$ and $w>0$. Let $f$ be a density that is positive and $C^1$ on $[0,1]$. Among cuts with all bins of width at least $w$, let $D$ have a unique minimum $s$, with all bins wider than $w$ and a positive definite second derivative in the inner cuts. Fit by least squares over the same cuts, on every sample within $\tau_n$ of the best training score, where $n^{2/3}\tau_n\to0$. Put*
$$Z(u)=\sum_{j=1}^{k-1}c_j\,W_j\bigl(f(s_j)u_j\bigr)-Q(u),\qquad Q(u)=\tfrac12\,u^\top\nabla^2D(s)\,u .$$
*Almost surely $Z$ has exactly one highest point $U$. Jointly in law,*
$$n^{1/3}(\hat t_n-s)\to U,\qquad n^{1/3}(\hat a_n-a(s))\to a'(s)U,\qquad n^{2/3}(L-D(s))\to Q(U),$$
*where $L$ is the loss of the fit. Jointly with these, $n^{2/3}$ times the gain in training score over the histogram with cuts $s$ and heights $a(s)$ tends to $Z(U)$. Also $n^{2/3}(\mathbb E L-D(s))\to\mathbb E\,Q(U)$.*

*For likelihood* (Lean, [`likelihood_law`](../lean/CutLaw/Main.lean)) the same holds with $D$ and $c_j$ for $\phi(x)=x\log x$. The cuts maximize the plain likelihood within $\tau_n$. In the loss and in the gain the fit is mixed with the uniform density with weight $\frac1n$, since otherwise the loss can be infinite. The heights in the limit are the unmixed ones.

* *When the hypotheses hold.* For least squares: $f(x)=1+b(x-\frac12)$ with $0<|b|<2$, every $k\ge2$ and every $w<\frac1k$. The target has equal bins (Lean, [`tilt_best'`](../lean/FactorFour/Example.lean)). For likelihood: $f=\frac12+x$, $k=2$ and $w\le\frac9{20}$ (Lean, [`line_factor_four_log`](../lean/FactorFour/LikeExample.lean)).
* *Example.* Take $f=\frac12+x$ and two bins, $w=\frac1{10}$. The target has the cut $\frac12$, the heights $\frac34$ and $\frac54$, and loss $\frac1{48}$. Let $V$ be the point where $W(v)+\frac{v^2}4$ is least. There are fits whose errors in the cut, the two heights and the loss, times $n^{1/3}$, $n^{1/3}$, $n^{1/3}$ and $n^{2/3}$, tend jointly to $V,\frac V2,\frac V2,\frac{V^2}4$ (Lean, [`half_law`](../lean/CutLaw/Example.lean)).
* *The training score flatters the fit.* The mean gap between test and training score is four times the mean extra loss in the limit (Lean, the same two theorems). This is [Theorem 1 on the number of fitted bins](bin-number.md#a-fixed-number-of-bins).

**How common is the regular case?** It depends on what "typical" means. Almost every small polynomial perturbation of a positive density in $H^1$, in an explicit family with $2(k-1)$ parameters, has a unique regular target. In $C^1$ the regular positive densities are open and dense. But in $H^1$ the typical density in the sense of Baire has a unique target at which $D$ has no second derivative, and $n^{1/3}\lVert\hat t_n-s\rVert$ tends to zero along some sample sizes and to infinity along others (all Paper, [AI-refereed](../reviews/fixed-bin-referee.md), [Note I](../note/fixed-bin/histogram-curvature.pdf), with a least width as in Theorem 2).

### 2. One theorem for all shapes of the loss

Theorem 1 replaces the loss by its second-order term. Keep the loss as it is, and the statement holds in general.

**Theorem 2** (Paper, refereed by an AI agent whose report was not kept, [proof](../note/fixed-bin/README.md#finite-ties)). *Let $f\in H^1[0,1]$ be a positive density that is not constant, and let the set $S$ of targets, over all cuts, be finite. Let the least width $w_n$ satisfy $w_n\to0$, $kw_n\le1$ and $\sqrt n\,w_n\to\infty$. Let $\tau_n=o_p(n^{-3/4})$, or only $o_p(n^{-2/3})$ if $f$ is $C^\infty$. For small fixed closed cubes $K_s$ around $0$ put*
$$H_{n,s}=\arg\max_{h\in K_s}\Bigl\{\sum_{j=1}^{k-1}c_j\sqrt{f(s_j)}\,W_{s_j}(h_j)-\sqrt n\,\bigl[D(s+h)-D(s)\bigr]\Bigr\}.$$
*There is one motion $W_x$ for each place $x$ of a cut, shared by all targets that cut there. Let $Y$ be the centered normal vector on $S$ with $\operatorname{Cov}(Y_s,Y_t)=\operatorname{Cov}\bigl(\phi'(a(s))(X_1),\phi'(a(t))(X_1)\bigr)$, independent of all $W_x$, and $T=\arg\max_{s\in S}Y_s$. Let $S_n$ be the target nearest to $\hat t_n$, with a fixed rule for ties. For each $n$ the sample can be coupled with these variables so that $\Pr(S_n=T)\to1$ and*
$$\frac{\bigl\lVert(\hat t_n-S_n,\ \hat a_n-a(S_n))-(H_{n,T},\ a'(T)H_{n,T})\bigr\rVert}{\lVert H_{n,T}\rVert}\ \to\ 0\quad\text{in probability.}$$
*Every target wins with positive probability $p_s=\Pr(T=s)$.*

In words: the noise of whole histograms draws a target. Then, independently, the fit moves to the highest point of Brownian motion minus the loss around it. With two targets each wins with probability $\frac12$, whatever the rates are.

What follows is Theorem 2 with a special $D$.

| Shape of $D$ near the target | Error of cuts and heights | Status |
|:--|:--|:--|
| Second derivative positive definite | $n^{-1/3}$, Theorem 1 | Lean |
| Order $m\ge4$ along one curve | $n^{-1/(2m-1)}$, [section 3](#3-the-size-of-the-error) | Lean for [one density](#4-two-rates-for-one-density), else Paper |
| Like $\exp(-d^{-\gamma})$ at distance $d$, $\gamma>0$ | $(\log n)^{-1/\gamma}$ | Paper, [AI-refereed](../reviews/fixed-bin-referee.md) |
| Several targets of different order | the winner decides the rate | Lean for [one density](#4-two-rates-for-one-density), else Paper |
| Flat steps at very different distances | several rates for one target, [an example with two](../note/fixed-bin/histogram-two-scale-limit.pdf) | Paper, [AI-refereed](../reviews/fixed-bin-referee.md) |
| Flat, with steps made to order | [every law](#5-every-law-can-occur) | Paper |

Theorem 2 does not contain the version of Theorem 1 with a fixed least width, or the convergence of the means. For infinitely many targets there is still a [comparison with a Brownian bridge](../note/fixed-bin/histogram-multiscale.pdf), with an absolute error of order $(\log n)^3/n$ (Paper, [AI-refereed](../reviews/fixed-bin-referee.md), Theorem 2 and p. 8 there, with $\tau_n\le\frac1n$).

### 3. The size of the error

At distance $d$ the noise in the score is of order $\sqrt{d/n}$. Let $\omega(d)$ be the least extra loss $D-\min D$ at distance at least $d$ from $S$, and $\infty$ if no cuts are that far away. The fit can reach $d$ only if $\omega(d)$ is not much larger than the noise. So put
$$d_n=\max\{d\ge0:\ n\,\omega(d)^2\le d\}.$$

**Theorem 3** (Paper, [AI-refereed](../reviews/fixed-bin-referee.md), [Note II, Theorem 2](../note/fixed-bin/histogram-margin-rates.pdf)). *Let $f\in H^1[0,1]$ not be constant, $\phi(x)=x^2$ or $x\log x$, let $S$ have one element $s$, let $w_n$ be as in Theorem 2, and $\tau_n=o_p(n^{-3/4})$. There are numbers $b_n$ such that $\lVert\hat t_n-s\rVert/b_n$ and its inverse are both bounded in probability if and only if $d_n/d_{2n}$ is bounded. Then $b_n$ has the order of $d_n$. The errors of the heights have the same order.*

For $\omega(d)\asymp d^m$ this gives $d_n\asymp n^{-1/(2m-1)}$, so the cube root for $m=2$. For several targets see the note.

**Smooth densities** (Paper, refereed as Theorem 2, [proof](../note/fixed-bin/README.md#different-orders-at-the-winning-cut)). *In Theorem 2 let $f$ be $C^\infty$. At a target $s$ move the first cut by $h$, make the other cuts optimal, and let $m_s$ be the order of the first nonzero derivative of the resulting loss at $h=0$, or $\infty$. If finite it is even. Given that $s$ wins, $-\log\lVert\hat t_n-s\rVert/\log n\to1/(2m_s-1)$ in probability, or $0$ if $m_s=\infty$.*

So the only exponents are $\frac13,\frac17,\frac1{11},\dots$ and $0$. The second derivative of $D$ at a target can vanish in at most one direction (Lean, [`square_flat`](../lean/FixedLink/FlatLoss.lean), [`log_flat`](../lean/FixedLink/FlatLoss.lean), for every density in $H^1[0,1]$ that is not constant and is differentiable at the inner cuts). The reason is that only neighbouring cuts interact, and that they do, since $f$ at a cut differs from the heights next to it. If the second derivative vanishes in one direction, all cuts move together along one line, and one Brownian motion decides. The limit laws are in the proof. The orders and the probabilities $p_s$ [can be prescribed separately](../note/fixed-bin/README.md#prescribing-the-orders-together).

### 4. Two rates for one density

**Theorem 4** (Lean, [`two_rates`](../lean/FixedBin.lean), [`argmax_laws`](../lean/FixedBin.lean)). *There is a polynomial density $f$ of degree six, positive and strictly increasing on $[0,1]$, with exactly two targets for least squares with two bins ([`population_maxima`](../lean/FixedBin.lean)): $\frac12$, where the loss has order $m=4$, and $\frac{11}{20}$, where $m=2$. Let the least width $w_n$ satisfy $0<w_n\le\frac12$, $w_n\to0$ and $\sqrt n\,w_n\to\infty$, and let the fit be within $\frac1n$ of the best score on every sample. Let $S_n$ be the target nearest to $\hat t_n$, and $\varrho_n(\frac12)=n^{-1/7}$, $\varrho_n(\frac{11}{20})=n^{-1/3}$.*

1. *Jointly in law, $S_n$ tends to a fair choice between the two targets, and the exponents $\log^+(1/\text{error})/\log n$ of the cut and of the pair of heights tend both to $\frac17$ if it is $\frac12$, and both to $\frac13$ if it is $\frac{11}{20}$.*
2. *No numbers $b_n>0$ exist for which the error of the cut divided by $b_n$, and its inverse, are both bounded in probability. The same holds for the heights.*
3. *Given $S_n=s$, $(\hat t_n-s,\ \hat a_n-a(s))/\varrho_n(s)$ tends in law to $(1,a'(s))\,V_s/f(s)$. Here $V_s$ is the highest point of $c_1W(v)-e_s\,(v/f(s))^{m}$, and $e_s>0$ is the coefficient of $(t-s)^m$ in $D(t)-D(s)$.*
4. *Without the condition, the pair of $S_n$ and the vector in 3, taken at $s=S_n$, tends in law to the same with $s$ drawn by a fair coin that is independent of $W$.*

Such fits exist for every such $w_n$ ([`exists_fitsWidths`](../lean/FixedBin/WidthFit.lean)). [`counterexample`](../lean/FixedBin.lean) states parts 1 and 2, with the properties of $f$, for $w_n=\frac12n^{-1/4}$. Parts 3 and 4 also hold when all cuts are kept in $[\frac1{10},\frac9{10}]$ ([`fixed_argmax_laws`](../lean/FixedBin.lean)). Here is the [construction of $f$](../note/fixed-bin/README.md#an-explicit-degree-six-density).

### 5. Every law can occur

**Theorem 5** (Paper, refereed by an AI agent whose report was not kept, [Note VI, Theorem 1](../note/fixed-bin/histogram-universal-laws.pdf)). *Fix $k\ge2$, $\phi$ and numbers $b_n\to\infty$. Let $w_n$ be as in Theorem 2 and $\tau_n=o_p(n^{-2/3})$. The following are equivalent:*

* $\liminf b_n/\log n=0$.
* *There is a positive $C^\infty$ density with a unique target $s$ such that for every probability law $\mu$ on $[0,\infty]$, $\log^+(1/\lVert\hat t_n-s\rVert)/b_n$ tends in law to $\mu$ along some sequence of sample sizes. The errors of the heights have the same limit, jointly.*

If the first condition fails, every limit for every such density is a constant. For $b_n=\log\log n$ the errors in question have size $(\log n)^{-x}$, so they are large. The density is fixed first, and only the sample sizes depend on $\mu$. For several flat targets at once see [the note](../note/fixed-bin/README.md#simultaneous-universality).

## The link to many bins

The other entries let the number of bins grow, and measure length in natural lengths $\ell(x)=1/(\theta n^{1/3})$ with $\theta=(f'^2/f)^{1/3}$. Three simple facts connect the two. All are for least squares.

**The error of a cut is measured in natural lengths** (Lean, [`linear_cuts`](../lean/FixedLink/Linear.lean), [`one_cut`](../lean/FixedLink/Linear.lean), [`two_bins`](../lean/FixedLink/Linear.lean)). *Let $f(x)=1+b(x-\frac12)$ with $0<|b|<2$. In Theorem 1, $U$ has the law of the highest point of*
$$\sum_{j=1}^{k-1}\sqrt{f(s_j)}\,W_j(u_j)-\frac{|b|}8\sum_{i=1}^k(u_i-u_{i-1})^2 .$$
*The highest point in $u_j$ alone, with all other $u_i=0$, has the law of $V/\theta(s_j)$. Here $V$ is the highest point of $W(v)-\frac{v^2}4$, with the same law as in the example. In particular, for two bins $(\hat t_n-\frac12)/\ell(\frac12)\to V$ in law, for every $b$.*

*Proof.* Here $D(t)=\frac{b^2}{12}\sum(t_i-t_{i-1})^3$, so the target has equal bins of width $\frac1k$, and $Q(u)=\frac{b^2}{4k}\sum(u_i-u_{i-1})^2$. The jumps are $|c_j|=\frac{2|b|}k$. Divide $Z$ by $\frac{2|b|}k$, which does not move the highest point. For one coordinate the process is $\sqrt fW(u)-\frac{|b|}4u^2$. With $u=v/\theta$ both terms get the factor $f^{2/3}|b|^{-1/3}$. $\square$

The width of the bins has cancelled: a wide bin has a larger jump, hence more noise, and a steeper loss in the same proportion. So Theorem 1 can only describe bins much longer than a natural length. For $k>2$ the cuts are tied to each other, and how $U$ grows with $k$ is [open](#open).

**The loss of the target meets the noise at the same $k$** (Lean, [`best_loss_limit`](../lean/FixedLink/BestLoss.lean); classical for smoother $f$). *Let $L_k^*$ be the least loss of a histogram with at most $k$ bins, for the density itself. For every density $f\in H^1[0,1]$, $k^2L_k^*\to\frac1{12}\bigl(\int|f'|^{2/3}\bigr)^3$ as $k\to\infty$.* So $L_k^*$ falls to the order $n^{-2/3}$ of the extra loss in Theorem 1 when $k$ has order $n^{1/3}$. This is the budget $\nu n^{1/3}$ of the [entry on the loss](oracle-loss.md#2-how-many-bins-are-needed).

*Proof.* No sample is needed. The lower bound for all partitions into $k$ bins is the one behind [`few_free`](../lean/FewKnots/Main.lean). For the upper bound place the cuts with a density close to $|f'|^{2/3}/\int|f'|^{2/3}$. $\square$

**With a fixed $k$, hindsight does not help, and fitting costs** (Lean, [`hindsight_cuts`](../lean/FixedLink/Hindsight.lean); short: [`hindsight_gain`](../lean/Survey/FixedBins.lean)). *Let $f\in H^1[0,1]$ be a density. Let $L_k$ be the least loss over histograms with at most $k$ bins, chosen with heights from the sample and cuts chosen with $f$ and the sample known. Let $a_i$ be the heights of a target. Then $0\le\mathbb E L_k-L_k^*\le\frac1n\sum_ia_i$.* The fit loses order $n^{-2/3}$ in the regular case, by Theorem 1.

*Proof.* No histogram with at most $k$ bins has loss below $L_k^*$. The one with the cuts of the target has mean loss $L_k^*+\frac1n\sum a_i(1-a_iw_i)$, with $w_i$ the width of bin $i$ of the target ([`fixed_loss`](../lean/FixedLink/BestLoss.lean)). $\square$

So the gain of hindsight, a constant factor for many bins, begins only when $k$ has order $n^{1/3}$. Fits in that range are in [Least width and price](width-and-price.md#1-width-of-order-n-13) and [Choosing the number of bins](bin-number.md#when-the-number-of-bins-grows).

## Why

**Why Brownian motion.** Moving a cut by $h_j$ moves about $nf(s_j)|h_j|$ observations from one bin to the next. Each changes the score by $c_j/n$. So the noise is a random walk in $h_j$, with variance $c_j^2f(s_j)|h_j|/n$. Different cuts meet different observations, so their walks are independent.

**Why the heights are as bad as the cuts.** At a target the density at a cut lies strictly between the two heights. So a cut that is off by $d$ changes the averages by order $d$. This hides the error $n^{-1/2}$ of the counts.

**Proof of Theorem 1.** Three steps ([in more detail](../note/fixed-bin/README.md#the-regular-limit-in-lean)): replace the noise by Brownian motion. This uses the coupling of Komlós, Major and Tusnády (KMT), which puts the empirical distribution function close to a Brownian bridge. Show that $Z$ has one highest point, and that near maximizers of paths close to $Z$ are close to it. Expand heights and loss at $s$.

**Proof of Theorem 2.** The same coupling holds at all distances at once, with an error that is small next to $\sqrt d$. It remains to exclude two far apart places with nearly the same height. On the scale $d$ the difference of two separate maxima contains a free Brownian increment of size $\sqrt d$. So the chance that they differ by less than $e$ is at most of order $e/\sqrt d$, *whatever the loss is*. Sum over $d=2^{-i}$. The choice of the target uses the whole sample, and the local motions only a vanishing part of it, so in the limit they are independent. Every target can win, because its own histogram is a direction of noise that favours it.

**Proof of Theorem 4.** One good trial cut near each target gives a lower bound on the score. A bound on Brownian motion excludes all distant cuts ([steps](../note/fixed-bin/README.md#proof-order-and-local-tools)).

**Proof of Theorem 5.** Build $D$ with flat steps at distances $R_1\gg R_2\gg\cdots$. In units of its own scale, each step sets a threshold that a Brownian maximum must exceed. The tests are nearly independent, and the first success is the error. The right thresholds give any law on finitely many exponents. All such laws with rational values are built into one density.

## Open

* How does $U$ grow with $k$, say for a linear density? This is the step from a fixed $k$ to $k=\nu n^{1/3}$, like the question on [the factor four](bin-number.md#open).
* Is $S$ finite for every positive nonconstant analytic density? Then Theorem 2 would hold for all of them (Conjecture, [idea](../note/fixed-bin/README.md#beyond-two-bins)).
* Theorems 2, 3 and 5, the exponents for smooth densities, and the statements on how common the regular case is are not in Lean. The [queue](../lean/QUEUE.md) has the rows K4 to K8. The survey uses only results of this entry that are in Lean.

## Earlier work

* **The regular law is known.** Moss ([2015](https://nva.sikt.no/registration/019c947b1f39-1b9166fd-c155-4d6f-b315-221bc643c164)), Theorems 4.5.6 and 4.5.17, has the joint cube-root law for the cuts and the free bin masses, for likelihood and squared error. Its proof assumes two bounds that Theorem 1 here does not. Hjort ([2007](https://ems.press/content/serial-article-files/46136)) has the likelihood law for cuts with fixed equal bin masses. Both use the theory of cube-root asymptotics of Kim and Pollard (1990).
* **Splits in regression.** Bühlmann and Yu ([2002](https://doi.org/10.1214/aos/1031689014)) have a cube-root law for a stump. Banerjee and McKeague ([2007](https://arxiv.org/pdf/0708.1820)) correct the drift for fitted levels. They assume a unique split.
* **Consistency.** Ferger and Venz ([2017](https://doi.org/10.14736/kyb-2017-2-0198), Theorem 3.1, p. 202) fit the best step function with a given number of steps to a density between two positive bounds on an interval, by squared error, with cuts kept a little apart. If the best fit to $f$ is unique, cuts and heights converge to it. We found no rate there. If $f$ is a step function they also find its number of steps (Theorem 4.1).
* **Ties and several scales.** Gaussian choice between tied minima, and errors with two scales, are known for other estimators. So is one distribution whose sample maxima have every law as a limit (Green 1975).
* **Not found:** a smooth density whose tied targets have different rates, and a statement like Theorem 5 for histograms.

The [note](../note/fixed-bin/README.md#earlier-work) compares these and other papers passage by passage.
