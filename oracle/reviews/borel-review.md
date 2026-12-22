# A route to the Borel law without a Brownian optimizer

Review note for [count-law.md](../notes/count-law.md), conjecture 4. This is a new argument for review, with no Lean verification. It uses the tube lemma and count bounds of [the linear-density draft](../note/count-growth.tex), and the closure convention of [the step-density note](../notes/step-counts.md). It concerns the unrestricted limiting problem. A solver on a fixed grid can miss the crossings used below.

## Proposed statement

Take $f(x)=1/2+x$ on $[0,1]$. Allow knots on observations to use either adjacent count, as limits of ordinary partitions. For a minimizer $P$ in this closure let $m(P)$ be the number of occupied bins and $D_k(P)$ the number containing exactly $k$ observations. For every fixed integer $k\ge1$ the proposed conclusion is

$$
\sup_{P\text{ minimizing}}\left|\frac{D_k(P)}{m(P)}-p_k\right|
 \xrightarrow{P}0,\qquad p_k=\frac{e^{-k}k^{k-1}}{k!}.
$$

Thus the sampling convention is a bin chosen uniformly among occupied bins of a given fit. Sampling an observation and looking at its bin gives a size-biased law. The proof below only needs a discrepancy of $o_P(n^{2/3})$ in the counts, since the established lower bound holds simultaneously for all limiting minimizers.

## 1. The rank sequence

Merge adjacent empty bins. There are now at most $2n+1$ bins. For fixed $n$, bounded loss bounds $\int H^2$, and an occupied bin of width $h$ contributes at least $1/(n^2h)$ to this integral. Thus in a convergent subsequence of near minimizers with fixed bin masses, only empty bins can collapse. Remove them. Almost surely the sample is distinct and interior, so the two adjacent count conventions give exactly the requisite closure. Occupied sizes are preserved.

Use time $y=nF(x)\in[0,n]$, let $N(y)$ count observations up to $y$, and write

$$
W(y)=N(y)-y,\qquad B(y)=nA(x),\qquad u(y)=B(y)-y
$$

where $A$ is the fitted CDF. Work with a unit-rate Poisson process conditioned on $N(n)=n$. The distinct cumulative ranks of knots form an increasing list from $0$ to $n$. Consecutive differences give precisely the occupied bin sizes. If a rank repeats across an empty bin, retain its leftmost knot.

**Forced contact.** If $B(y)=i=N(y)$ strictly between observations, rank $i$ occurs at a knot. Indeed, in the interior of an occupied bin, moving a little to the right makes $z=A-P_n$ strictly positive and arbitrarily small. This strictly improves the loss by the draft's split formula $wz(ab-z)/(ab)$. In an empty bin the endpoints already have this rank. At an observation the converse direction suffices for us, namely that each actual knot rank is one of the two counts there.

## 2. Only a small number of short blocks are active

Write $T=n^{1/3}$. Uniformly over these fits,
$$
E=\int_0^n |u'(y)|^2dy=n\int_0^1(H-f)^2/f\le 2n L_*=O_P(T)
$$
by comparison with a regular histogram. We will use the following consequence of the tube lemma for deterministic $1\le r\le T$,
$$
\sup_{P\text{ minimizing}}\int_0^n \mathbf 1_{\{|W-u|\le r\}}\,dy=O_P(T^2 r). \tag{1}
$$
To see this, use the draft's dyadic leaves in $y$ time. The roots have lengths comparable to $T^2$. Bisect when energy exceeds one, stopping in any case at length in $[1,2)$. On a leaf of length $b$ with energy at most one, rescale time by $b$ and amplitude by $\sqrt b$. For $r\le\sqrt b$ the tube lemma bounds its contribution by $Q_b r\sqrt b$. For larger $r$, or a terminal high-energy leaf, the trivial bound $b$ suffices up to an absolute factor. The $Q_b\ge1$ have uniformly bounded fourth moments, including after conditioning, by the draft's conditioning comparison on each deterministic candidate leaf.

On $\sup E\le CT$ each fit selects at most $O_C(T)$ leaves per depth. At depth $j$ there are $O(T2^j)$ candidates of length $O(T^2 2^{-j})$. Bound the sum by the largest $O_C(T)$ contributions. Hölder bounds its expectation by a constant depending on $C$ times
$rT2^{-j/2}(T2^j)^{1/4}T^{3/4}=rT^2 2^{-j/4}$. Sum and then let $C$ increase. This proves (1).

Now take blocks of length $b=\lceil(\log n)^8\rceil$ with a possibly shorter last block, and put $\delta=1/b$. Call a block bad if $\operatorname{osc}u>\delta$. Their number is at most $bE/\delta^2=O_P(T b^3)$ by Cauchy–Schwarz. With high probability every block contains $O(b)$ observations. Thus all bad blocks account for at most $O_P(T b^4)=o_P(T^2)$ retained ranks, using the observation count plus a constant per block.

Call a good block active if it contains at least one retained knot. With high probability the oscillation of $W$ on every block is at most $C\sqrt b\log n$ by the Poisson maximal inequality and a union bound. Indeed the exponential Poisson martingale gives a two-sided tail bounded by $2\exp[-c\min(s^2/b,s)]$ at threshold $s$. Conditioning on $N(n)=n$ costs at most $O(\sqrt n)$ in this high-probability argument. At a knot $|W-u|\le1$. Hence each active good block lies entirely in the tube of radius $C'\sqrt b\log n$. By (1) their number $J$ satisfies
$$
J=O_P(1+T^2\log n/\sqrt b)=O_P(T^2/(\log n)^3).
$$

## 3. A deterministic level replaces the adaptive curve

Use the lattice $\delta\mathbb Z\cap[-n-1,n+1]$. In each active good block $I$ choose a level $\theta$ on it with $\sup_I|u-\theta|\le2\delta$. Compare the retained ranks in $I$ to the ordered list
$$
R_{I,\theta}=\{i\in\{0,\ldots,n\}:t_i=i-\theta\in I,\ N(t_i)=i\}.
$$

Discard lattice times within $3\delta$ of a block edge, costing $O(1)$ ranks per block, including times just outside. For the rest the lists agree except possibly when an observation lies within $3\delta$ of $t_i$.

* A retained knot of rank $i$ lies within $2\delta$ of $t_i$. Without a nearby observation the count at $t_i$ equals $i$.
* Conversely, at $t_i-3\delta$ and $t_i+3\delta$ the fitted count $B$ is strictly below and above $i$, respectively. If the observation count is constantly $i$ throughout, continuity and forced contact put a knot of rank $i$ there. Monotonicity keeps every occurrence of that rank between these two times.

For each fixed block and lattice level the union of exceptional windows has length $O(b\delta)=O(1)$. The windows for different ranks are disjoint. A Poisson tail bound, a union bound over polynomially many block-level pairs and the $O(\sqrt n)$ conditioning cost give $O(\log n)$ exceptional ranks per pair simultaneously with high probability. This argument permits choosing the level after observing the sample.

## 4. A uniform renewal bound

Before conditioning, successive ranks in a fixed $R_{I,\theta}$ are returns of a walk with increments $\operatorname{Pois}(1)-1$. After its first hit, future return lengths are iid up to truncation at the block edge. The return probabilities $u_j=e^{-j}j^j/j!$ with $u_0=1$ have generating function $1/(1-T_0(s/e))$ where $T_0(z)=z\exp T_0(z)$. Renewal inversion gives the first return probabilities $p_k$ above. Equivalently, expand $T_0$ by Lagrange inversion, and use $1+zT_0'(z)=1/(1-T_0(z))$.

Let $h=|R_{I,\theta}|$. Uniformly in blocks and lattice levels, the number of consecutive differences equal to $k$ differs from $p_k(h-1)_+$ by at most $C\sqrt{h\log n}$ with high probability. Apply Hoeffding to the indicators of length $k$ for **every prefix** of up to $b+2$ returns after the first hit, extending the Poisson process if necessary. Union bound over prefixes and the polynomial collection of deterministic block-level pairs before conditioning. The prefix argument avoids conditioning the renewal law on the observed number of returns.

## 5. Add the errors

One insertion or deletion changes at most three contributions to the difference count. Thus replacing all active good lists costs $O_P(J\log n)=o_P(T^2)$. Ignoring the bad ranks and the differences between successive nonempty blocks costs $o_P(T^2)$ as well. The total of the $h$ over the chosen lists is $O_P(T^2)$ by the established upper bound on the maximal occupied count and the replacement estimate. Hence the total renewal error is at most
$$
C\sqrt{J\log n\sum h}=O_P(T^2/\log n)=o_P(T^2).
$$
Every estimate holds simultaneously over the minimizing fits. Dividing by the lower bound on the minimal occupied count gives the proposed conclusion.

The key simplification is that the argument uses only the order of the count and the tube estimate. It needs no limiting value of the mean, no CLT, and no stopping-time assumption on the optimizer's knots. It makes no claim for a KDE pilot or arbitrary finite tolerances.
