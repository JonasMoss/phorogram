# The number of distinct odd parts is necessary as well as sufficient

**Lean** for a list fixed before the data and the true line: [`few_starts`](../lean/Greedy/FewTheorem.lean), and the criterion [`reaches_best_iff`](../lean/Greedy/FewTheorem.lean). The Lean proof is different and shorter. It uses no common grid boundary and no dip in the path. Its idea is [below](#the-idea-of-the-lean-proof), and the statement is in [the entry](../entries/greedy.md#4-several-starts-together).
**Paper**, [AI-refereed](../reviews/greedy-starts-referee.md): the extra claims that the bound holds simultaneously over all lists, so also for a list chosen after seeing the data, and that the cuts may be made against the estimated line. The proof below covers all of it. No human has read this.

Here $f(x)=1+b(x-1/2)$ with fixed $0<b\le2$, $T=n^{1/3}$, and all greedy trees are computed on the same observations with arbitrary cut locations. Start $j$ forces $j$ equal bins. Use the true line or the estimated line of [the growing-menu theorem](greedy-many-theory.md). Let $\mathcal J_n$ be a deterministic nonempty set of positive integers with $\max\mathcal J_n=o(T)$. Define
$$
h_n=\#\{\operatorname{odd}(j)\mid j\in\mathcal J_n\},\qquad
\operatorname{odd}(j)=j/2^{\nu_2(j)}.
$$
Let $S_n$ be the union of **all** their greedy knots including forced boundaries, allowing either limiting count at an observation. Write $L_{S_n}$ for the least true squared error over all empirical histograms using only these knots, and $L_*$ for the unrestricted infimum.

**Claim.** For each fixed $K$ there is $\delta_K>0$ (also depending on $b$) such that on every subsequence with $h_n\le K$,
$$
\Pr\{T^2(L_{S_n}-L_*)\ge \delta_K\}\longrightarrow 1 .
$$
In fact the separation holds **simultaneously** over every menu with $h_n\le K$ and $\max\mathcal J_n\le T/D$, for a sufficiently large fixed $D=D(b)$. Thus even picking those start counts after seeing the data cannot close the gap. This includes any growing number of starts drawn from a bounded number of odd parts. The constant is not numerically useful. The proof is independent of the greedy phase limit. It remains valid if one erases forced knots or stops some branches early without changing the cuts taken.

Together with [the growing-menu upper bound](greedy-many-theory.md), for deterministic menus with $\max\mathcal J_n=o(T)$ the sharp criterion for oracle risk is therefore $h_n\to\infty$. For sufficiency take a slowly growing subcollection with distinct odd parts and expand the pool afterwards. For necessity even the best true-target refit on the whole pool falls short on a bounded-diversity subsequence. Both assertions concern selecting a subsequence of the pooled knots. New cut locations, for instance a subsequent sweep moving cuts, are outside this lower bound.

### Why it works

There are many locations at which the ideal midpoint grids of **all** the trees have a nearby boundary, even if the starts themselves vary with $n$. On a rare path the trees all commit to a high point near such a boundary. The empirical mass constraint prevents their descendants from reaching a nearby low point which would help the global fit. Even discarding the high knot cannot introduce that missing low point.

### The idea of the Lean proof

Repeated halving from two starts leads to the same equal bins exactly if their odd parts agree ([`common_generation_iff`](../lean/Greedy/Starts.lean)). So with $K$ odd parts there is one bin width $g$ of order $n^{-1/3}$ for each, and all early cuts lie near multiples of these $K$ widths. At a positive share of the places the noise is low near these multiples and high in between.
A greedy cut in a bin is only worth making if the noise there differs from the chord by less than about $\frac b2$ times the product of its distances to the two ends. This keeps all later cuts out of the high parts too. So the pool has only few cuts at such a place. New cuts at high points in between lower the loss by a fixed multiple of $1/n$. There are of order $n^{1/3}$ such places.

## 1. Simultaneous alignment

Use coordinates in $[0,T]$. Fix a large constant $D$ to be chosen below. For each start $j$ take the unique integer $m_j=j2^k$ with $k\ge0$ and nominal cell length $T/m_j\in[D,2D)$. This exists for all large $n$. Equal odd parts give the same $m_j$. Thus there are at most $K$ frequencies. All actual cuts are still greedy, the nominal grids only label the branches.

For $a=10^{-4}$ there is a constant $\rho>0$ depending only on $D,K$ such that a set of length at least $\rho T$ is within $a$ of a grid boundary simultaneously for all starts. Indeed for uniform $x\in[0,1]$ map $x$ to the tuple of fractional parts of $m_j x$, once per distinct frequency. Divide each coordinate into $Q=\lceil 2D/a\rceil$ equal pieces. Two independent points land in the same box with probability at least $Q^{-K}$ by Cauchy–Schwarz. Their difference modulo one is uniform. In that event each coordinate of the difference is within $1/Q$ of an integer. Multiply by the corresponding cell length to prove the assertion.

Discard the outer $\rho T/4$ at each end of the support and choose a deterministic maximal $10D$-separated subset of the remaining aligned points. It has at least $c_{D,K}T$ points for large $T$, by covering with intervals of radius $10D$. Call each selected point a center. Choose these sets once per tuple of frequencies, independently of the observations.

## 2. A missing cut on a deterministic path

Use
$$
 Z(t)=\frac{N[0,t/T)-nF(t/T)}{T},\qquad
 Z_c(t)=\frac{Z(t)+T^2(F-F_c)(t/T)}{c},
$$
where $F_c$ is the primitive of the target line of slope $c$. Take either $c=b$ or the fitted slope, which will be close to $b$ on the events used here. In the coordinates centered at one of our selected locations, write $W,W_c$ for $Z/b,Z_c$ translated and each shifted vertically to vanish at $-4D$. Use either side of each jump. True cost in units of $n/b^2$ is the sum over bins of
$$
 V(u,v)=(v-u)^3/12 + (W(v)-W(u))^2/(v-u).
$$
Pilot cost in units of $n/c^2$ uses $W_c$ instead.

Take a continuous template $w$ supported on $[-1.01,1.01]$. It is 2 on $[-1,1]$ except for a triangular dip on $[0.009,0.011]$ to height zero at $0.01$. Use straight ramps at both outer ends. Require the following bounds on both paths $U=W,W_c$.
$$
\sup_{|u|\le4D}|U(u)-w(u)|<0.001,\qquad
 |U(u)|\le 10 |u|^{3/4}\quad(|u|\ge 4D)
\tag{1}
$$
on the available support.

**All available knots in $[-1,1]$ have true height at least $1.5$.** To see this, follow the two nominal cells adjacent to the common approximate boundary for each tree. All their nominal ancestors of length $l\ge D$ lie within radius $l+a$ about the center. Intervals perturbed by endpoint errors at most $a$ have oscillation at most $50l^{3/4}$ by (1). For actual length $r\ge l/2$ the midpoint gain is positive for large $D$, and the optimal displacement from the actual midpoint is at most $4\,\mathrm{osc}/r\le400l^{-1/4}$ by the [bias comparison](greedy-risk.md). Choose $D$ so large that $\sum_{i\ge0}400(2^iD)^{-1/4}<a$. Induction from each root proves both adjacent cells exist with all endpoint errors below $a$. This is simultaneous, even if there are many trees. Each has a boundary $p$ with $|p|\le2a$ and $W_c(p)\ge1.999$. There are no other earlier boundaries across the central interval.

Follow each child line retaining $p$, starting from these two cells. While length $r>32$, oscillation is at most 3 by (1), so the split improves, deviates from the midpoint by at most $12/r$ and stays far outside $[-1,1]$. Thus on each side we reach a bin of length in $[15,32]$ still containing the entire half of the core on its side of $p$. Its noise slope has absolute value at most $3/15$. Each subsequent positive cut changes the slope by at most half the sibling length by [the gain identity](greedy-risk.md). Therefore all descendant chord slopes have absolute value at most $16.2$. In particular for any descendant knot $q$ in the dip, summing the increments on the finite partition at the time of its creation gives
$$
 W_c(q)\ge 1.999 - 16.2(0.011+2a)>1.8 .
$$
But (1) forces $|W(q)-W_c(q)|\le0.002$, and changing an allocation at a knot changes the true height by at most $1/(bT)$. Outside the dip the template itself supplies the lower bound. This proves the claim, including forced boundaries and either choice of allocation for large $n$.

## 3. A repair profitable for every partition from the pool

Allow unrestricted new knots just for comparison with $L_*$. Consider any partition using the pool.

* If there is a knot in each of $[-10,-2]$ and $[2,10]$, retain one such pair. The cost between them is at least $0.55$. If any bin has length at least two, its bias alone is at least $2^3/12$. Otherwise there is a core knot in $[-1,1]$. From the **last** such knot to the first knot at or beyond $1.01$, there are at most two end bins of length below two and intervening bins entirely in the ramp $(1,1.01)$. The distance is thus at most $4.01$. The height drops by at least $1.499$, so Cauchy–Schwarz bounds the mass energy below by $1.499^2/4.01>0.55$.
* Replace the interior by knots $-1.01,0.01,1.01$ and fill the two outer lengths up to the retained pair with equal subdivisions of lengths between $0.05$ and $0.1$ (take the ceiling of ten times the length). Every endpoint has absolute height at most $0.001$. The new cost is less than $0.24$, since the two interior lengths are $1.02$ and 1, the outer bias is at most $20(0.1)^2/12$ and the noise charge is at most $400(0.002)^2/0.05$.
* If either side has no such knot, insert a knot at its center $z=\pm6$. Both distances $u,v$ from it to its current neighbors are at least four. By (1), for every $y$ with $|y-z|\ge4$ one has $|W(y)-W(z)|\le |y-z|$, taking $D$ sufficiently large. Thus the chord residual has magnitude at most $2uv/(u+v)$. The gain is at least $(u+v)uv[1-16/(u+v)^2]/4\ge24$.

We may repair the centers sequentially. No repair changes any knot within ten units of another center. A long bin bridging several centers poses no problem since the last estimate works with arbitrary current endpoints. Each repair saves at least $0.3$ in units of $n/b^2$.

## 4. Frequency of the witnesses, uniform over menus

Choose $D$ large, depending only on $b$, before choosing $\rho$. The local rates $v=f(x)/b^2$ on the remaining region then belong to a compact subinterval of $(0,2/b^2]$, even if $b=2$. For a Brownian path of any such rate started at zero at $-4D$ and extended independently on either side, full support on $[-4D,4D]$ gives a positive uniform probability of the template event with a quarter of the tolerance. Conditional on this event, the probability of violating the exterior bound with its right side quartered is at most $C_b\sum_{i\ge0}(2^iD)^{-1/2}$ by the maximal second moment on each dyadic annulus, using the small values at both ends. Choose $D$ large enough to make this less than $1/2$. This choice used only the upper bound on the variance rate. The joint event thus has probability at least $p>0$ independent of the center and of the truncation radius used below. The exterior probability must be estimated **conditionally**, since the template event can be extremely rare.

First truncate both tests to $[-R,R]$ for fixed $R>4D$, and test the true path $W$ with half the bounds in (1). Consider a Poisson process of intensity $nf$ in the original coordinates, still centering the counts by $nF$. The probability of passing the tests is at least $p/2$ uniformly for large $n$. Indeed, along any sequence of deterministic centers with convergent macroscopic position the centered Poisson increments on the window divided by $bT$ converge to the Brownian path of that local rate. This is the ordinary Poisson functional CLT with deterministic time change, as the intensity divided by $T^2$ in rescaled coordinates converges uniformly to the local density there. Both sides of jumps have the same continuous limit. The stricter Brownian event is contained in the interior of the passing event.

For a fixed tuple of at most $K$ frequencies the windows have bounded overlap, so divide them into a bounded number $B_R$ of classes of disjoint windows. Within each class the tests are independent. If fewer than $p/4$ of all centers pass, one class has a deficit from its expectation of at least $p$ times the total number of centers divided by $4B_R$. Hoeffding's inequality bounds this failure probability by $B_R e^{-c_R T}$ with $c_R>0$ uniform over tuples. There are only $O_K((1+T)^K)$ tuples. A union bound and conditioning on the total count being $n$ (probability of order $n^{-1/2}$) prove simultaneous success for the original sample. We need no independence after conditioning.

To remove the truncation **without a union bound over tuples**, divide $[0,T]$ into unit cells. Call a cell bad if some possible center in it violates the halved true exterior bound beyond radius $R$. This requires an oscillation of $Z/b$ of at least $5(2^iR)^{3/4}$ on a deterministic window of radius $4\cdot 2^iR$ about the cell for some $i\ge0$, since that window also contains the anchor at offset $-4D$. The [deterministic-window moment bound](greedy-many-theory.md) and geometric summation bound the expected number of such cells by $C_b T R^{-1/2}$. Each tuple uses at most one center per cell. Markov's inequality, taking first a limsup in $n$ and then $R\to\infty$, shows that with probability tending to one **every** tuple has at least $(p/8)c_{D,K}T$ centers satisfying the halved true bounds throughout the support.

Finally $W_c=(b/c)W$ plus a drift of absolute value at most $C_b T|b-c|(|u|+4D)$ around each anchor on $c>b/2$. Since $T|b-c|=O_P(T^{-1/2})$, this is uniformly $o_P(1)$ on the template interval and $o_P(|u|^{3/4})$ on the exterior up to distance $T$. Thus on one common high-probability event the halved true bounds imply both full tests in (1). Multiplying the savings per center by their number and using $T^2/n=1/T$ proves the claim, for example with $\delta_K=0.3 b^2 p c_{D,K}/8$. One-sided allocations in a repaired finite partition can be realized to arbitrary accuracy by displacing the corresponding knots, as the observations are distinct almost surely.

The result covers choosing the menu from the data subject to the stated bounds. The sufficient half in the companion note uses predetermined starts. We make no converse sufficiency claim for an arbitrary data-dependent menu.
