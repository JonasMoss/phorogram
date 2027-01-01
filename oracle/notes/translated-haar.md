# One global shift versus local split choices

See [the information threshold theorem](information-theorem.md) for the main statement, proof dependencies and open questions.

**Lean.** [`translated_haar`](../lean/HaarRisk/TranslatedHaar.lean) proves the bound for the best origin, and [`menu_floor`](../lean/HaarRisk/MenuFloor.lean) proves it for menus of trees. The same file shows that $f=\frac12+x$ satisfies the hypotheses and that the bound is then positive. An AI agent also [refereed the paper proof](../reviews/translated-haar-referee.md) before the Lean proof existed. No human has read either. Extends [issue 8](https://github.com/JonasMoss/phorogram/issues/8).

**What it does not say.** The constant below, about 0.686, is a floor for shifted trees. It is not the risk of the fixed dyadic tree, which is about [0.722 numerically](split-constants.md). Whether the best shift does better than the fixed tree in the limit is open. The limit is also slow. In the referee's simulation for $f=\frac12+x$ at $n=10^6$, the best of 200 shifts averaged 0.496 and the mean over shifts was 0.622 (**Simulation**, 12 samples).

## Claim

Let $f$ be a density in $H^1[0,1]$. Translate the entire dyadic hierarchy by one common origin, intersect cells with the interval and discard vacuous splits. The bound also holds if we wrap the tree around the circle. Use half-open cells. Even if the origin and every keep-or-kill decision are chosen after seeing both truth and sample, the expected squared loss satisfies

$$
\liminf n^{2/3} E\inf L \ge K E|Z|^{4/3} J(f),\qquad
K=3/(2\sqrt[3]6),\quad J(f)=\int |ff'|^{2/3}.
$$

Here retention means using the empirical coefficient. This covers optimal histogram pruning. Only full interior nodes enter the proof. No periodic smoothness is needed.

For a menu of trees the same bound holds. The menu $\mathcal M_n$ is fixed before the sample is seen and may depend on n. Its trees are finite and binary, with child fractions in $[\eta,1-\eta]$ for a fixed $0<\eta\le1/2$, and $\log|\mathcal M_n|=o(n^{1/3})$. The menu may also be random but independent of the sample, with $\log|\mathcal M_n|/n^{1/3}\to0$ in probability. The bound does not automatically cover arbitrarily unbalanced fractions, averages of fits, or a tree trained on the same observations.

| Statement | Status |
|---|---|
| Best origin, best histogram whose bins are cells cut at 0 and 1 | **Lean**, [`translated_haar`](../lean/HaarRisk/TranslatedHaar.lean), part 1 |
| The same with cells wrapped around the circle | **Lean**, [`translated_haar`](../lean/HaarRisk/TranslatedHaar.lean), part 2 |
| Best origin, best finite set of empirical Haar coefficients on the cut grid | **Lean**, [`translated_haar`](../lean/HaarRisk/TranslatedHaar.lean), part 3 |
| Any function in $L^2[0,1]$ whose coefficient on each full cell is zero or the empirical one | **Lean**, [`shift_floor`](../lean/HaarRisk/ShiftFloor.lean) |
| All origins at once, except with probability at most $ne^{-\kappa n^{1/3}}$ | **Lean**, [`shift_uniform`](../lean/HaarRisk/ShiftUniform.lean) |
| Fixed menu, pruned histograms and free choice of coefficients | **Lean**, [`menu_floor`](../lean/HaarRisk/MenuFloor.lean) |
| Independent random menu | **Lean**, [`random_menu_floor`](../lean/HaarRisk/MenuFloor.lean) |
| Refinements with one fixed ratio, such as longest interval first, in any order | **Lean**, [`kakutani`](../lean/HaarRisk/Kakutani.lean), for selections with integrable loss |
| The infimum over origins is measurable | **Paper**, see below |

The Lean statements bound the lower integral of the infimum, so they do not need the infimum to be measurable. It is measurable: for fixed kept nodes the loss is left-continuous in the origin, except at countably many origins where a cut cell degenerates. So a countable set of origins suffices.

## Concentration on a band

Write $t=n^{1/3}|I|$, $\beta=P\psi_I$ for the normalized child contrast. Fix $0<a<b$ and cap $M>0$. Bessel's inequality gives a lower bound on scaled loss

$$
S=n^{-1/3}\sum_{a\le t\le b}
\min\{n\beta^2,n[(P_n-P)\psi_I]^2,M\}.
$$

At each point there are at most $D=1+\lceil\log(b/a)/[-\log(1-\eta)]\rceil$ band nodes. Replacing one observation changes at most $2D$ terms. Each normalized noise $\sqrt n(P_n-P)\psi_I$ changes by $O(n^{-1/3})$ since $\|\psi_I\|_\infty\le1/\sqrt{\eta |I|}$. Squaring clipped at M is $2\sqrt M$-Lipschitz. Hence S changes by $O(n^{-2/3})$. McDiarmid and a union bound give simultaneous deviations below any fixed tolerance with probability tending to one for the stated menus.

For all translations use a net of n origins on one period w, where w is a power of 1/2 and $n^{1/3}w$ lies between b and 2b. Fix a net point s and let the true origin lie in $[s,s+w/n)$ modulo w.

* **One balanced tree for each net point.** Merge the first two and the last two intervals cut out by $s+w\mathbb Z$, so that all lengths lie in $[w,2w]$. A balanced binary tree on these intervals has child fractions at least 1/5, and halving the intervals gives the dyadic cells. Nodes above the intervals are wider than the band. The two end intervals change S by $O(n^{-1/3})$.
* **Moving the origin.** The moving cells stay inside [0,1], so no node enters or leaves. The bias terms change by $O(n^{-1/3})$ in total, by bounded density. An observation changes a noise term only if it crosses an edge, and each crossing changes S by $O(n^{-2/3})$. Let N be the number of observations within $w/n$ to the right of an edge.
* **Union bound.** The statistic $S-CN/n^{2/3}$ has differences $O(n^{-2/3})$ and $EN=O(1)$. McDiarmid applies to it at each net point, and n net points are few against $\exp(\kappa n^{1/3})$. No bound on the distance between observations is needed.

## A telescoping bound that also works for unequal splits

Write $p$ for the left fraction. For almost every x in a band node, put $A=f'(x)^2$, $B=f(x)Z^2$ with one standard normal Z. The expected summand inside S equals, up to an error tending to zero,

$$
E\min\{A t^3 p(1-p)/4,B,M\}.
$$

Indeed the linear term gives $\beta=-f'(x)|I|^{3/2}\sqrt{p(1-p)}/2+o(|I|^{3/2})$ by differentiability. The variance tends to $f(x)$ by continuity. The triangular-array CLT applies since the normalized summands are uniformly small, with the zero-variance case following by Chebyshev. This works along every sequence of admissible nodes containing x, so the error is uniform there by subsequences. Integrate the sum along each x-path with weight $1/t$ per node to recover $ES$. Dominated convergence applies to the error by the bound $2MD/a$. Equivalently take any deterministic sequence of trees approaching the infimum of expectations. The common Z only couples expectations.

Set $B'=\min(B,M)$, $c=K A^{1/3}(B')^{2/3}$ and $d=(6B'/A)^{1/3}$. For positive A and B' define

$$
F(t)=\begin{cases}At^3/12&t\le d,\\ ct-B'&t>d.\end{cases}
$$

This is the cubic continued along its tangent. For $u+v=t$,

$$
F(t)-F(u)-F(v)\le \min\{Atuv/4,B'\}.
$$

For the cubic bound, $At^3/12-F(t)$ is convex, vanishes at zero and hence is superadditive. For the other bound use $F(s)\ge cs-B'$ when the parent is above d. Below d the parent costs at most $B'/2$. Zero cases use F identically zero.

To telescope, freeze A and B' throughout each subtree rooted at the first node of width $t\le b$, stopping below a. For varying f this freezing requires justification. First replace $A$ and $f$ in the expected minimum by nonnegative continuous approximants. The integrated error is bounded by
$D/a$ times $(b^3/16)\|A-\tilde A\|_1+\|f-\tilde f\|_1$.
For continuous inputs uniform continuity allows freezing at one point of each root with vanishing error. Summation over the subtree cancels all internal F terms. The root has $t\ge\eta b$, so its contribution per unit length is at least $c-B'/(\eta b)$. Terminal nodes subtract at most $Aa^2/12$ per unit length. For translations omit the at most two partial root intervals of total length $O(bn^{-1/3})$. Pass back to the original inputs by L1 approximation (the integrated c term is continuous by Hölder and fractional power inequalities).

Thus a lower bound in the limit is

$$
\int E[c-B'/(\eta b)-Aa^2/12] \,dx.
$$

Nonnegativity transfers the high-probability bound to expectation. Send a down to zero, b to infinity and M to infinity, in that order. This proves the claim. The constant is a lower bound, not the exact risk of a pruned tree.

## Interpretation

A finite realized tree with m leaves has m-1 orthonormal contrasts plus the constant. They span the leaf step functions by dimension. If nested refinements have vanishing mesh, their union spans a dense subspace of L². Learning the splits from the same observations preserves these geometric statements pathwise while changing the distribution of the empirical coefficients. The union of all possible trees is a redundant dictionary.

A single global phase is inexpensive to search statistically. A local choice in each of order $n^{1/3}$ blocks can instead give exponentially many trees, precisely where the union bound stops proving the same conclusion. Local choice does beat this floor (**Lean**, [`layout_separation` and `adaptive_separation`](../lean/HaarRisk/Aggregate.lean)).

**Fixed dyadic Haar basis.** The bound for the best finite set of empirical coefficients in the standard dyadic basis is the case of origin 0 (part 3 of `translated_haar`). Here is a direct argument for it (**Paper**). By Parseval the risk is $\sum_I\mathbb E\min\{\beta_I^2,[(P_n-P)\psi_I]^2\}$. Near $x$ the level with $t=n^{1/3}|I|$ contributes $\mathbb E\min\{At^3/16,B\}$ with $A$ and $B$ as above, and no independence of the coefficients is needed. For a lattice of $t$ with ratio 2 the sum of $\min\{At^2/16,B/t\}$ is a sum of two geometric tails, $Au^2/12+B/u$ with $u$ the largest lattice point with $Au^3\le16B$. This is at least $KA^{1/3}B^{2/3}$.

**The best pruned tree by recursion.** Let $\psi$ be the normalized contrast of a split of $I$ into $L$ and $R$. Making the split lowers the squared distance to a target $q$ by $g_I=2(P_n\psi)\langle q,\psi\rangle-(P_n\psi)^2$. In a given tree the best total gain below $I$ is $V_I=\max(0,g_I+V_L+V_R)$, with zero at terminal nodes. So a split with negative gain can pay for access to profitable children.

## Earlier work

Coifman and Donoho ([1995](https://doi.org/10.1007/978-1-4612-2544-7_9), pp. 127 and 144–145) choose one best shift from noisy data, and say that they believe it is usually not enough. They have no bound, and their reason is another one ([details](../../literature/trees-and-hindsight.md#coifman-and-donoho-one-best-shift)).

The rest are reading leads. Their full texts were not opened, so check the originals before claiming anything as new. See also [earlier work on tree histograms](split-literature-trees.md).

* Donoho and Johnstone (1994), *Ideal spatial adaptation by wavelet shrinkage*: ideal choice of coordinates in a Gaussian sequence. Even for one coefficient $\min(\beta^2,\mathbb E\epsilon^2)$ and our $\mathbb E\min(\beta^2,\epsilon^2)$ differ.
* Donoho, Johnstone, Kerkyacharian and Picard (1996), *Density estimation by wavelet thresholding*. Thresholded reconstructions need not be empirical histograms.
* Coifman and Wickerhauser (1992), *Entropy-based algorithms for best basis selection*, and Donoho (1997), *CART and best-ortho-basis*: additive costs and optimal tree search.
* Fryzlewicz (2007), *Unbalanced Haar technique for nonparametric function estimation*: the closest basis geometry. Also Baranowski, Chen and Fryzlewicz (2019), *Narrowest-over-threshold detection*.
* Kolaczyk and Nowak (2004), *Multiscale likelihood analysis and complexity penalized estimation*.
* Scott (1985), *Averaged shifted histograms*. Averaging the fitted outputs leaves our class of histograms.
