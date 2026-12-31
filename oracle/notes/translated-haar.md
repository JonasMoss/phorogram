# One global shift versus local split choices

See [the information threshold theorem](information-theorem.md) for the main statement, proof dependencies and open questions.

**Paper.** An AI agent [refereed the proof](../reviews/translated-haar-referee.md) and found it correct. The repairs are included. No human has read it. For menus of finite trees the two inputs are in **Lean**: [`geometry_probability`](../lean/HaarRisk.lean) and the entropy bound in [Graph.lean](../lean/Information/Graph.lean). The step over all origins is on paper only. Extends [the fixed Haar calculation](wavelet-oracle.md) and [issue 8](https://github.com/JonasMoss/phorogram/issues/8).

**What it does not say.** The constant below, about 0.686, is a floor for shifted trees. It is not the risk of the fixed dyadic tree, which is about [0.722 numerically](split-constants.md). Whether the best shift does better than the fixed tree in the limit is open. The limit is also slow. In the referee's simulation for $f=\frac12+x$ at $n=10^6$, the best of 200 shifts averaged 0.496 and the mean over shifts was 0.622 (**Simulation**, 12 samples).

## Claim

Let $f$ be a density in $H^1[0,1]$. Translate the entire dyadic hierarchy by one common origin, intersect cells with the interval and discard vacuous splits. The bound also holds if we wrap the tree around the circle. Use half-open cells. Even if the origin and every keep-or-kill decision are chosen after seeing both truth and sample, the expected squared loss satisfies

$$
\liminf n^{2/3} E\inf L \ge K E|Z|^{4/3} J(f),\qquad
K=3/(2\sqrt[3]6),\quad J(f)=\int |ff'|^{2/3}.
$$

Here retention means using the empirical coefficient. This covers optimal histogram pruning. Only full interior nodes enter the proof, so for clipped trees one can first split at the origin and complete boundary details separately. No periodic smoothness is needed.

The same bound holds for selection from any deterministic menu of complete binary interval trees with child fractions in $[\eta,1-\eta]$, fixed $0<\eta\le1/2$, and log menu size $o(n^{1/3})$. Trees may depend on n. Finite trees can be extended by bisection. For an independent random menu whose log size divided by $n^{1/3}$ tends to zero in probability, restrict to log size at most $\delta_nn^{1/3}$ with $\delta_n\to0$ slowly and condition. The bound is uniform over balanced trees and the loss is nonnegative. This covers fixed-ratio longest-interval refinements in any order. It does not automatically cover arbitrarily unbalanced random fractions, averaging fits or a tree trained on the same observations.

The infimum over origins is measurable. For fixed kept nodes the loss is left-continuous in the origin, except at countably many origins where a clipped cell degenerates. So a countable set of origins suffices.

## Concentration on a band

Write $t=n^{1/3}|I|$, $\beta=P\psi_I$ for the normalized child contrast. Fix $0<a<b$ and cap $M>0$. Bessel's inequality gives a lower bound on scaled loss

$$
S=n^{-1/3}\sum_{a\le t\le b}
\min\{n\beta^2,n[(P_n-P)\psi_I]^2,M\}.
$$

At each point there are at most $D=1+\lceil\log(b/a)/[-\log(1-\eta)]\rceil$ band nodes. Replacing one observation changes at most $2D$ terms. Each normalized noise $\sqrt n(P_n-P)\psi_I$ changes by $O(n^{-1/3})$ since $\|\psi_I\|_\infty\le1/\sqrt{\eta |I|}$. Squaring clipped at M is $2\sqrt M$-Lipschitz. Hence S changes by $O(n^{-2/3})$. McDiarmid and a union bound give simultaneous deviations below any fixed tolerance with probability tending to one for the stated menus.

For all translations retain full interior dyadic nodes only. Use a mesh of origins at spacing at most $n^{-4}$ on [0,1]. With probability tending to one no two observations are within $2n^{-4}$ modulo half the finest band width. Indeed the union bound is $O(n^2 n^{1/3} n^{-4}\|f\|_\infty)$. All moving edges and midpoints are on that same translated lattice. Between nearby origins at most one observation can cross, affecting $O(D)$ terms, and only $O(D)$ nodes can enter or leave at the boundary. These cost $O(DMn^{-1/3})$. On remaining nodes the empirical contrast is unchanged, and the change in $\sqrt n\beta$ is $O(\sqrt{n/|I|}\,n^{-4})$ by bounded density. Clipped squares and $O(n^{1/3})$ nodes give a uniform $o(1)$ remainder. Thus the continuum infimum is bounded below by the net minimum minus $o(1)$ with high probability.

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
