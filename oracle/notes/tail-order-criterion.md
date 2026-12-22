# An order criterion for densities with strictly monotone tails

A proposed proof for review. This is separate from the other count notes. It concerns the exact limiting occupied counts on the line, with the optimization tolerance going to zero at **fixed** sample size. It uses the two Poisson lemmas of [the compact draft](../note/count-growth.tex), the local upper envelope of [the compact Sobolev note](compact-h1-counts.md), and the lower bound on one fixed interval of strict monotonicity from [the general-density note](general-densities.md). No Brownian ground-state assumption, sharp mean constant or Lean claim.

## 1. Statement

Let $f$ be an everywhere positive $H^1(\mathbb R)$ density, strictly decreasing sufficiently far out on the right and strictly increasing sufficiently far out on the left. The compact middle can be arbitrary. Choose one fixed far tail on each side, leaving a nonempty interval of strict monotonicity between that tail and the middle. Use outward probability coordinates, $v=F(x)$ on the right and $v=1-F(x)$ on the left. On either tail $g(v)=f(x)$ decreases strictly to zero at $v=1$. Take the fixed probability interval of the tail as root and bisect repeatedly in **probability**. For each resulting dyadic interval $J$ put
$$
 h_J=|J|,\qquad b_J=\sqrt{h_J}\min\{1,\operatorname{osc}_J\log g\},\qquad
 B(s)=\sum_{J:\,b_J>s}\sqrt{h_J},
$$
summing over both trees. At the infinite endpoint take the oscillation to be infinite. For every $s>0$ the sum is finite.

**Proposed criterion.** For the smallest and largest limiting occupied counts,
$$
 \mathbb E m_n^- \ \asymp_f\ \mathbb E m_n^+
 \ \asymp_f\ a_n,\qquad
 a_n=n^{2/3}+\sqrt n\,B(n^{-1/2}). \tag{1}
$$
The same two-sided order holds almost surely, in the sense $c_f a_n\le m_n^-\le m_n^+\le C_f a_n$ eventually. In particular the condition for order $n^{2/3}$ within this class is exactly
$$
 \sup_{0<s<1} s^{1/3} B(s)<\infty .
$$
It suffices to check on $s=n^{-1/2}$ by monotonicity. Divergence to infinity of the scaled counts corresponds to $s^{1/3}B(s)\to\infty$. Merely failing boundedness gives excess along a subsequence.

Interpretation: a cell containing $\lambda=nh$ observations on average gets charged $\sqrt\lambda$ if its log-density variation exceeds one relative noise unit $1/\sqrt\lambda$ and $\lambda>1$. These are deterministic tests on the density. They involve no estimates of the optimizer.

## 2. Upper bound and harmless truncations

Call the charged nodes bad. A bad node has bad ancestors. Stop at the first node on each branch which is not bad. For $\lambda\le4$ use its observation count. Otherwise the maximum and minimum densities on the node differ by a ratio at most $\exp(1/\sqrt\lambda)$, so for its physical width $w$, average $a$ and variation $V$,
$$
 n w V^2/a=\lambda (V/a)^2\le C,\qquad \inf f\ge c a .
$$
The small-variation interval argument in §1 of the compact note applies verbatim with absolute factors. For endpoints arbitrarily chosen inside this interval it compares the intervening fit to one bin, controlling its probability-coordinate energy by $C(1+(\Delta W)^2/b)$ on a span of probability-time length $b$, with $W$ the centered count. Its maximal count envelope has expectation $\le C\sqrt\lambda$. Crossing the ends adds at most two. The infinite-endpoint leaf always uses the observation bound. At each fixed $n$ there are finitely many tests and intervals, so all local comparisons hold for sufficiently small tolerance simultaneously, however small the permitted tolerance.

Splitting a node increases the sum of square-root charges by $(\sqrt2-1)\sqrt\lambda$. The leaf sum therefore equals the root charge plus $(\sqrt2-1)$ times the bad-node sum. Add the compact middle bound from the same note. This proves the expected upper bound. The almost-sure version follows by the independent-envelope argument of [Part A1](count-almost-sure.md): the terminal envelope has twelfth norm $O(\sqrt\lambda)$ for $\lambda>4$, and counts on smaller leaves sum to a single Poisson variable before conditioning. Their centered sum has twelfth moment $O(n^6)$, hence an excess above its Poisson mean by $n^{2/3}$ has probability $O(n^{-3/2})$ after conditioning. No independence of fitted bins is asserted.

For the lower proof we may retain only bad nodes with $\lambda\ge\Lambda$ for any sufficiently large **fixed** $\Lambda$. Excluded nodes have at most $\lceil\log_2\Lambda\rceil+1$ generations below the last retained level. Their total weight is at most a constant depending on $\Lambda$ times the retained weight plus $O_\Lambda(\sqrt n)$, by inheritance and the square-root sum under bisection. On retained nodes badness means exactly $\operatorname{osc}\log g>1/\sqrt\lambda$.

## 3. A deterministic selection of bad cells

Work on one tail and let $W_*$ be the total retained bad weight there, counting $\sqrt{nh}$. The goal is to keep a fixed fraction up to $O(\sqrt n)$.

* **Two neighbors.** At a given level require a bad cell on each side at an index distance between 4 and $K$, for a fixed large dyadic $K$. In each group of $K$ siblings with one common ancestor $\log_2K$ levels up, at most four bad indices can lack the required left neighbor, and similarly on the right. Every nonempty group has a bad ancestor. Thus the lost weight over all these levels is at most $8W_*/\sqrt K$. The top $\log_2K$ levels contribute $O_K(\sqrt n)$. Discard also $K+4$ cells at each end of every level, costing $O_K(\sqrt n)$ by geometric summation.
* **A quiet subinterval.** Fix a large integer $L$. Except in the last $L$ retained levels, require at least one descendant $L$ levels below which is not bad. If all $2^L$ descendants are bad, their weight is $2^{L/2}$ times that of the parent. The total discarded on this account is at most $2^{-L/2}W_*$. Choose one such quiet descendant deterministically for each remaining parent. The bottom $L$ levels are handled separately.

Take $K,L$ so the two fractional losses sum to less than $1/2$. For each remaining cell choose two witnessing neighbors deterministically. For cells above the bottom levels the quiet descendant has probability length $2^{-L}h$ and log variation at most $2^{L/2}/\sqrt\lambda$. All centers and choices precede the data. Constants in the rest of the argument may depend on $K,L$.

## 4. Two anchor knots from the neighbors

Use the right tail, reflecting for the left. Write $z=nF(x)$, and in the neighborhood of a target cell use coordinates $t=(z-z_0)/\lambda$ with an origin in the target and
$$
 Z(t)=\{N(z)-z-[N(z_0)-z_0]\}/\sqrt\lambda,\qquad
 u(t)=\{nA(x)-z-[N(z_0)-z_0]\}/\sqrt\lambda .
$$
Here $A$ is the fitted CDF and before conditioning $N$ is unit-rate Poisson in $z$. Thus $Z$ has rate $\lambda$ and jumps $\lambda^{-1/2}$. A cell has $t$-length one.

A bin reaching the chosen tail cannot extend back past the start of strict monotonicity with high probability, eventually almost surely. Such a bin would cover the fixed intervening interval, where a constant incurs strictly positive loss. The regular histogram of width $n^{-1/3}$ has loss tending to zero a.s. For example, its bias tends to zero by Poincaré and its squared noise is at most $2n^{1/3}\sup_I|P_n(I)-P(I)|$, by summing absolute errors and taking out their maximum. The empirical CDF exponential inequality makes the latter tend to zero a.s. This exclusion is used only for near minimizers.

For each witnessing bad neighbor take its probability midpoint as a proposed cut. Require relative count accuracy $c_0/\sqrt\lambda$ for every one-sided interval from this point of $t$-length at least one, with a small absolute $c_0$. Then there must be a knot within one unit of that midpoint.

Indeed, otherwise the enclosing bin has both sides of $t$-length at least one. Write $\mu_l,\mu_r$ for their true average densities. At least one end of the bad neighbor has log density separated from its midpoint value by $1/(2\sqrt\lambda)$ or more. At least half the probability mass of the corresponding bin portion is beyond that end. True mean density on a portion is the reciprocal of the probability-coordinate average of $1/g$. Monotonicity therefore implies
$$
 (\mu_l-\mu_r)/(\mu_l+\mu_r)\ge c/\sqrt\lambda
$$
with an absolute $c>0$. For example on the left the average reciprocal is at most $(1+e^{-1/(2\sqrt\lambda)})/(2g_{\rm mid})$ if that side has the drop. The analogous lower bound on the right uses the positive exponent. Relative accuracy makes the error in the empirical difference less than half the true difference. By the exact split formula the loss strictly decreases. This is a uniform positive gain at fixed $n$ for the finitely many centers: the left average is bounded below by the midpoint density, and each side has a positive minimum physical width. Thus arbitrarily small tolerance suffices.

Here and below a fixed cut can be taken off observations a.s. Bounds on the centered path include left limits. The two anchor knots bracket the entire target cell and lie within a deterministic local window of radius $K+3$ about the origin.

## 5. A local event that forces many bins

For a selected parent above the bottom levels place the origin so that $[-d,3d]$ is inside the quiet descendant, with $d>0$ small and fixed. Write $f_0$ for the density there at the origin. Take $\Lambda$ large. On this small interval $f\asymp f_0$ and its oscillation is at most $C_L f_0/\sqrt\lambda$.

Use the crossing event of the compact draft on $[0,d]$ after scaling time by $d$ and amplitude by $\sqrt d$. Require a bounded return to within $\gamma$ of zero on $[d,2d]$. Elsewhere in the local window of radius $K+3$ require $|Z|\le\gamma$. The full window then has $|Z|\le C\sqrt d+\gamma$. Take $d$ small enough and then $\gamma$ small enough that this is $\le c_0/8$. Beyond the window require outward centered increments of absolute size at most $c_0(1+s)/4$ at distance $s$ in $t$ units. These conditions imply the relative tests of §4 since the total centered error in $Z$ units at distance $t'\ge1$ from either midpoint is at most $c_0 t'$.

This event has probability bounded below uniformly as soon as $\lambda\ge\Lambda$ for a sufficiently large fixed $\Lambda$. The central crossing event has fixed positive probability by the draft, and the return and quiet portions by independent increments and the Brownian small-tube limit, uniformly in the bounded starting height on the return. The outward linear guards have positive probability uniformly too: stay in a fixed small tube for a sufficiently long fixed time, and from its end use the exponential maximal bound on the independent later increments. Failure of the guard at distances beyond $r\ge1$ has probability at most $C e^{-cr}$ by summation over unit distance ranges. At the bottom levels simply require the entire local window to be quiet with the same guards. This also guarantees an observation in the target by the count increment across it.

**Why an arbitrarily steep neighbor does not spoil the crossing argument.** This is the main local comparison. Let $P,Q$ be the nearest knots at or to the left of time zero and at or to the right of $2d$. They are within the window by §4. Between $P$ and 0 the old fit is constant, as it is between $2d$ and $Q$. Replace the whole span by a bridge over $[0,2d]$ and two outer portions. Absorb an outer portion into the bridge if its $t$-length is below $d$. Thus the bridge is in $[-d,3d]$, and any unabsorbed outer portion contains at least $d$ of the quiet descendant adjacent to the bridge.

The bridge has squared bias at most $C_L f_0 d/n$, since its physical width is $O(d\lambda/(nf_0))$. The noise on **each** new piece is at most $C f_0\gamma^2/(nd)$: both endpoint count errors differ by at most $2\gamma\sqrt\lambda$, and every width is at least $cd\lambda/(nf_0)$. The possibly large bias on each unabsorbed outer portion cancels exactly against that portion's bias under the old constant fit. Therefore, in units $n/f_0$, the old fit's loss on the bridge **plus** its squared deviations from the separate true averages on unabsorbed outer portions, integrated on those portions, is at most
$$
 C_L(d+\gamma^2/d)+o(1).
$$
Here $o(1)$ means the fixed-sample optimization tolerance goes to zero. Take $\gamma\le d$.

It follows that $\int_0^d (u')^2dt\le C_L d$, by the local energy identity. To control the offset, $|u(P)|\le\gamma$, and the physical width from $P$ to 0 is at most $C_K\lambda/(nf_0)$ since density to the **left** is at least $f_0$. If the left portion is unabsorbed, its integrated error equals the integral of its deviation from its own true average. Otherwise use the bridge loss. Cauchy–Schwarz yields $|u(0)|\le\gamma+C_{K,L}\sqrt d$. This last estimate alone is too large after division by $\sqrt d$. The following refinement is essential.

**Refine the quiet interval choice.** The bridge bias estimate $C_L d$ used only a bound on the *total* relative variation over the quiet descendant. We can make its coefficient small by choosing the origin within a quieter subcell. Divide the middle half of the quiet descendant into $M_0$ equal pieces. One has log variation at most $2^{L/2}/(M_0\sqrt\lambda)$ by monotonicity. Place $[-d,3d]$ there. Then the bridge cost bound improves to
$$
 C_L d/M_0^2+C\gamma^2/d+o(1).
$$
Choose $M_0$ large depending only on $K,L$ and the crossing lemma, then $d$ sufficiently small to fit and meet the guard requirement, then $\gamma/d$ sufficiently small, and finally $\Lambda$ sufficiently large. Now $|u(0)|/\sqrt d$ and the square root of the energy can both be made arbitrarily small, uniformly in the cell. By Cauchy–Schwarz the curve $u(ds)/\sqrt d$ meets both conditions of the crossing lemma.

Consequently at least $c\sqrt\lambda$ observations in the quiet descendant have substantial crossings, with both margins at least $\beta/n$ in actual CDF units. Two cannot lie in the same occupied bin. Between them $A-P_n$ rises through zero, and just to the left of its first upward passage it is strictly negative and arbitrarily small in magnitude. Strict decrease of $f$ gives a strictly negative true CDF chord gap there, so the split improves loss. For limiting counts use compactness at fixed sample: anchors keep the enclosing endpoints in a bounded interval, bounded loss bounds the occupied height, and the margins persist in the limit. A strictly profitable cut between observations at that limit has gain bounded below along the subsequence. This contradicts arbitrarily small tolerance. The same reasoning applies to any two marked observations in this tail sharing a bin.

## 6. Summing the forced counts

At any level with at least $(\log n)^3$ selected cells, a fixed positive fraction of them succeed, eventually almost surely. Truncate guards at $A\log n$ in their own $t$ units. Color the ordered selected cells cyclically with $O_K(\log n)$ colors so the enlarged windows within each color are disjoint. Each color gives independent trials before conditioning, with success probabilities uniformly bounded below. Chernoff bounds give total failure at most $C\log n\exp[-c(\log n)^2]$ per level. Returning to untruncated guards costs at most $Cn e^{-cA\log n}$ per level. Take $A$ large. The $O(\log n)$ levels, conditioning factor $O(\sqrt n)$ and summation in $n$ are harmless. Levels with fewer selected cells have combined weight $O(\sqrt n(\log n)^3)=o(n^{2/3})$.

For the levels above the last $L$, separate them into $L$ classes by level modulo $L$. Within one class the chosen quiet descendants have disjoint interiors. Indeed a bad node at least $L$ generations deeper cannot lie in a good descendant, by inheritance. Thus the marked observations in each class are distinct and require distinct bins by strict monotonicity. Take the largest class contribution. In the last $L$ levels each weight is bounded by a fixed constant depending on $\Lambda,L$. At one level keep successful cells separated by more than $2K+8$ indices by greedy thinning, losing only a constant factor. Their disjoint anchor windows force distinct occupied bins using the observation in each target. Take the best of these finitely many levels. Taking maxima also suffices for the two tails.

The resulting lower bound is a fixed positive multiple of the bad weight less $o(n^{2/3})$. The fixed compact lower bound supplies $c_fn^{2/3}$ independently: take a bounded interval in the strictly monotone region, where the density is absolutely continuous and nonconstant. One may use the lower argument of [Part A2](count-almost-sure.md) on a compact set of differentiability there; its large-bin exclusion uses the regular consistency argument of §4 above. For an expected-order version only the high-probability lower bound from the general-density note is required. Combining the two proves (1) and the almost-sure bounds, subject to the inputs above.

## 7. Easier tests and examples

**Never smaller for a whole-line Sobolev density.** For $f\in H^1(\mathbb R)$, even without strict positivity or monotone tails, $I$ is positive, possibly infinite. Otherwise $f^{4/3}$ would be locally absolutely continuous with zero derivative a.e. and constant everywhere. This is impossible for a probability density on the line. The compact lower argument localizes to each fixed finite collection of differentiability sets. Thus at least the $n^{2/3}$ order is forced, and infinite $I$ forces divergence of the normalized counts. For the nowhere monotone case this invokes the exceptional-set proof in the compact note.

**An integral test under a simple extra condition.** Suppose each tail is eventually monotone and $|x f'(x)|\ge c f(x)$ a.e. there. Then order $n^{2/3}$ holds if and only if $I<\infty$. For example on the right shell $[r,2r]$,
$$
 \int_r^{2r}(f|f'|)^{1/3}\,dx
 \ \ge\ c'\big(rf(2r)\big)^{2/3}.
$$
This controls the $2/3$ power of the next shell's mass within a constant. Conversely dyadic shell masses $q_j$ with $\sum q_j^{2/3}<\infty$ suffice by monotonicity and the upper bound of [the general-density note](general-densities.md). Thus all three tests are equivalent under the displayed slope condition. Normal, Cauchy and usual Student tails easily pass. For $f(x)\propto 1/(x(\log x)^p)$ sufficiently far out, the threshold is $p>3/2$. See [the tail note](heavy-tail-counts.md) for the larger orders.

**The same tail size can produce different counts.** Use the smooth descending staircase of [Proposition 4](general-densities.md) with parameter $a>1$, including $a=3/2$. Extend to an everywhere positive whole-line $H^1$ density by reflection and normalization. A smooth positive central join can be used instead. The plateau widths are $2^j j^{-a}$, levels about $2^{-j}$, variations $O(2^{-4j})$, and the intervening drops have widths $\asymp2^{-j}$, variations $O(2^{-j})$. Keep the slope strictly negative on plateaus. Then $f(x)\asymp1/(x(\log x)^a)$ on the right and $I<\infty$ for every $a>1$.

There is a direct upper bound using (1) of the compact Sobolev note on each plateau and drop. The series of $(|S|P(S)V_S)^{1/3}$ converges, while the square-root terms can be capped by the observation counts in expectation. Thus the total expected count is at most
$$
 C n^{2/3}+C\sum_{j\ge1}\min(nj^{-a},\sqrt{nj^{-a}}).
$$
For $1<a<2$ the sum is $O(n^{1/a})$ by splitting at $n^{1/a}$. For $a=2$ it is $O(\sqrt n\log n)$ and for $a>2$ it is $O(\sqrt n)$. These local bounds can be summed by assigning each bin to its first observation and working with a finite initial segment plus the observations beyond it.

A matching lower bound $c n^{1/a}$ follows directly from the sparse-tail argument in §2 of the tail note. The plateau and transition lengths imply $f(Bx)\le0.6 f(x)$ for a sufficiently large fixed $B$ and all large $x$, by the two-sided comparison with $1/(x(\log x)^a)$. Replace $3x$ by $2Bx$ in that argument so the right average is at most $0.8f(x)$. Use the region $x>\exp(C n^{1/a})$, which has probability-time length of order $n^{1/a}$. Together with the compact lower bound this gives
$$
 \mathbb E m_n^\pm\asymp n^{2/3}+n^{1/a}.
$$
In particular at $a=3/2$ the smooth logarithmic tail has order $n^{2/3}\log n$ and the staircase has order $n^{2/3}$. Both have dyadic shell masses of order $j^{-3/2}$. For $1<a<3/2$ the staircase gives a full-support example of finite $I$ with super-$n^{2/3}$ counts.

**Full support alone.** Outside the Sobolev class let $C_0$ be the Cantor function and take $f(x)$ proportional to $2^{-j}(1-C_0(t)/2)$ with $j=\lfloor |x|\rfloor$ and $t=|x|-j$. The adjacent values match. This is everywhere positive and continuous with $f'=0$ a.e. On the two unit cells at distance $j$ the variation and maximum are $O(2^{-j})$. Each fixed finite core contributes $o(n^{2/3})$ in expectation by the compact BV upper bound, and the remaining normalized expected contribution beyond integer $k$ is bounded by $C\sum_{j\ge k}2^{-2j/3}$ by the local upper bounds. Thus even the largest limiting count has expectation $o(n^{2/3})$. This density has no absolutely continuous representative.

## Limits of the criterion

The if-and-only-if proof in §§1–6 uses strict monotonicity twice: to force the two anchors and to separate robust crossings within nearly flat regions. The tree is an upper bound for locally regular tails when the variation is controlled by the oscillation on each node, but the proof here gives no necessity for arbitrary oscillating tails. The order statement alone does not identify a sharp limiting constant.
