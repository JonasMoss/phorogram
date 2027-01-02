# The free oracle constant from a growing collection of greedy starts

**Paper proof, [AI-refereed](../reviews/greedy-starts-referee.md), except the running time and the remarks on bin budgets.** For $g=f$ and complete trees, the two limits in the box below are **Lean** ([`greedy_starts`](../lean/Greedy/PoolAny.lean), [what it says](../entries/greedy.md#4-several-starts-together)). Lean does not cover the fitted line without extra hypotheses, the truncated trees, the running time or the converse. The construction uses only cuts made by greedy splitting. It discards every forced starting boundary. A slowly growing number of starts suffices, and the total work can be limited to sorting order. No assertion about constancy of the risk of any *individual* greedy tree is needed.

The ingredients from the main project are the sharp free and fine-grid risk theorems on the unit interval, discussed in [grid-general.md](grid-general.md) and [any-knots.md](any-knots.md). Their fine-set theorem requires uniform control of the largest gap. Here some gaps near special rational locations may remain large, so we prove an averaged version.

## Result and algorithm

Let $X_i$ be iid from $f(x)=1+b(x-1/2)$ on $[0,1]$, with fixed $0<b\le 2$. Write $T=n^{1/3}$. Use $g=f$ or
$$
 g(x)=1+c(x-1/2),\qquad
 c=\operatorname{clip}_{[0,2]}(12(\bar X-1/2)).
$$
For the known target put $c=b$. Use continuous split locations and either limiting assignment of an observation at a cut, with deterministic tie breaking. Use counts divided by the **total** sample size throughout.

For example, take the first $K_n$ positive odd integers where $K_n\to\infty$ as slowly as desired and $K_n\le\log(en)$. More generally take $K_n\to\infty$ deterministic starts $J_1,J_2,\ldots,J_{K_n}$, possibly depending on $n$, whose odd parts are distinct and $\max J_i=o(T)$. The logarithmic cap is used only for the work bound.

1. For each $J_i$ start on its $J_i$ equal intervals. Split greedily against $g$. To economize, stop a branch once the current width is below $1/T$. Also stop if the best gain is nonpositive or its maximizing cut lies outside the middle half, in the latter case discarding that cut. Keep all accepted splits as candidates.
2. Pool those candidates and the two support endpoints. **Discard the initial interior boundaries** as such. Each interior candidate must have been chosen by a positive greedy split in at least one tree. Each retained location may use its inherited count assignment. If there are multiple assignments at the same location, retaining any one suffices.
3. By shortest paths choose the subsequence of this pool minimizing $\|H-g\|_2^2$ over empirical histograms. Use empirical heights as usual.

Write $L_*$ for the unrestricted minimum loss against $f$, using infima if needed. Then
$$
 \boxed{\displaystyle
 T^2 E(\|H-f\|_2^2-L_*)\longrightarrow 0,\qquad
 T^2 E\|H-f\|_2^2\longrightarrow
 C_*\int_0^1 (bf)^{2/3}.
 }
$$
Here $C_*$ is the free oracle constant. The same conclusion holds with any enlarged candidate pool, including the complete trees, as long as the refit is performed. The work result below is for the truncated construction.

**A sharp threshold for this truncated construction.** Conversely, for $b>0$, if $K_n\le k$ on a subsequence the output there has at most $4kT$ bins by the size bound in Section 4. The [bin-budget theorem](bin-budget.md) gives
$$
 \liminf T^2 E\|H-f\|_2^2\ge G(4k)>G(\infty)=C_*\int_0^1 (bf)^{2/3}
$$
along that subsequence. Indeed the budget gap is bounded below by $c_f k^{-5}$ for large fixed $k$, and is nonincreasing with the budget. Limiting one-sided allocations at distinct knots are approximated by arbitrarily small displacements without changing counts or bin number, so the same budget lower bound applies. Thus for the indicated starts and truncation, the oracle MISE coefficient is attained **if and only if $K_n\to\infty$**. For $K_n\to\infty$ the output bin number divided by $T$ must itself diverge in probability, by the same positive budget gap with high probability, the oracle risk limit and the vanishing expected excess. The [threshold result](threshold.md) gives the same obstruction. For **complete** trees, the [missing-cut argument](greedy-finite-gap.md) proves the stronger obstruction whenever the number of distinct odd parts stays bounded, even with forced locations and all descendants available.

For $b=0$, even the single support bin equals the truth, and its distance to the pilot has expected square $O(1/n)$. The same zero limiting coefficient follows directly. Reflection gives negative slopes with reversed bins and the corresponding fitted line.

**What the theorem buys.** With the first $K_n$ odd starts, the number of forced internal starting locations even before discarding is $O(K_n^2)=o(T)$. These alone cannot give the claimed result. Any partition into $m$ bins has squared approximation error at least $b^2/(12m^2)$ by Jensen. The proof uses genuine large-parent splits. Their *nominal* midpoints are a convenient device for proving coverage. A deterministic fine grid is already known to achieve the same first-order risk. We do not claim that optimizing the locations improves that grid's constant.

## 1. How accurate are the coarse greedy cuts?

Use coordinates $t=Tx$. For $0\le t\le T$ set
$$
 Z(t)=\frac{N[0,t/T)-nF(t/T)}{T},\qquad
 Z_c(t)=\frac{Z(t)+T^2(F-F_g)(t/T)}{c}.
$$
Use either side of jumps where needed. In estimates use the auxiliary slope $\max(c,b/2)$ in place of $c$. It differs from the fitted slope with probability exponentially small in $n$, and we can always bound distances to a support endpoint by $T$ on that exception. All constants may depend on the fixed $b$.

On any deterministic interval of length at most $C l$ for $1\le l\le T$, the oscillations of $Z,Z_c$ have $p$th moments bounded by $C_p l^{p/2}$ for every fixed $p\ge2$. For $Z$ this follows by centering counts in prefixes, symmetrizing, and using the maximal inequality for partial sums of independent signs in observation order, as in [Section 2 of the risk draft](greedy-risk.md). The local count has mean $O(T^2 l)$. The drift before dividing by $c$ has oscillation at most $C T|b-c|l$, bounded in $L^p$ by $C_p l/\sqrt T$ by Hoeffding. For $Z$ alone on fixed small intervals of length $r>0$, the expected squared oscillation is at most $Cr$ by the same count argument.

After division by $c^2$, $n$ times pilot loss on a bin of length $l$ in these coordinates is
$$
 l^3/12+(\Delta Z_c)^2/l .
$$
The bias gain drops by $l d^2/4$ at displacement $d$ from the midpoint. The noise penalty at the midpoint is at most $4O^2/l$ for oscillation $O$ of $Z_c$ on the bin. Thus $O<l^2/16$ guarantees a positive, accepted split, and the maximizing displacement is at most $4O/l$.

Fix a deterministic nominal parent of length $l\in[L,2L]$, a dyadic descendant of an initial interval, $L$ large. Its nominal midpoint is the target. On its chain of nominal ancestors including itself, with lengths $a=2^j l$, require oscillation at most $a^{3/4}$ on each nominal interval enlarged on each side by its own length, intersecting the support. The exception probability is at most $C_p L^{-p/4}$ by the preceding moments and geometric summation. Induct from the initial interval. Whenever both current endpoint errors are below $a/4$, the actual length is at least $a/2$, so the accepted split differs from the actual midpoint by at most $8a^{-1/4}$. Each step adds this much at most to the larger endpoint error. Summing the geometric bound proves the induction for large $L$ and gives
$$
 \Pr\{\text{target split missing or displaced by more than } C L^{-1/4}\}
 \le C_p L^{-p/4}+C e^{-c_b n}.
 \tag{1}
$$
This is uniform in the word and start. It does not condition on the selected branch being typical.

## 2. Different odd parts fill the gaps

Let $S$ be the actual candidate pool in $t$ coordinates and put $D(z)=\operatorname{dist}(z,S)$. We claim
$$
 \frac1T\int_0^T \Pr(D(z)>r)\,dz\to0
 \quad(r>0),\qquad
 \sup_{n,z} E D(z)^p<\infty\quad(p<\infty).
 \tag{2}
$$

First fix $r$ and a large $L$ with $C L^{-1/4}<r/2$. Use just $k$ starts, with $k$ fixed until after the sample limit. For each take a dyadic generation with $m_i=2^{a_i}J_i$ nominal parents covering the support, each of length $T/m_i\in[L,2L)$. This is possible eventually since $\max J_i=o(T)$. The $m_i$ are **distinct integers** by the odd-part condition. For $z=Tx$ the midpoint distance is at most $r/2$ if
$$
 |\{m_i x\}-1/2|< r/(4L).
$$
The measure of $x$ missing all these intervals goes to zero as $k\to\infty$, uniformly in the distinct frequencies. Indeed let $h$ be the periodic indicator of the target arc. For any fixed nonzero Fourier frequency $d$, orthogonality gives $\|k^{-1}\sum_i e^{2\pi i d m_i x}\|_2=k^{-1/2}$. Approximate $h$ by a trigonometric polynomial in $L^2$. Each integer dilation preserves this norm, so the averages of $h(m_i x)$ converge in $L^2$ to the strictly positive arc length uniformly over the frequencies.

For a quantitative version replace the indicator by the periodized tent $(1-|x-1/2|/a)_+$ of half-width $a=r/(4L)\le1/2$. Its mean is $a$ and its Fourier coefficients are $(-1)^d a\,\operatorname{sinc}^2(\pi d a)$, with $\operatorname{sinc}(t)=\sin(t)/t$ continuously extended at zero. Their absolute sum is 1 by evaluating the absolutely convergent series at $1/2$. Thus the centered average has $L^2$ norm at most $k^{-1/2}$ by the triangle inequality. Missing all arcs has measure at most $1/(ka^2)$.

At a covered $x$, select just the first qualifying nominal parent using no data. Apply (1) to that parent. There is no union bound over all the starts or all their words. Take the limsup in $n$, then $k\to\infty$, then $L\to\infty$. This proves the first assertion.

In particular, without work caps, when $k$ starts satisfy $\max_{i\le k} J_i\le T/L$ and $r>2C L^{-1/4}$,
$$
 \frac1T\int_0^T\Pr(D(z)>r)\,dz
 \le \frac{16L^2}{k r^2}+C_p L^{-p/4}+C e^{-c_b n}
$$
for large $L$ and $r\le 2L$. For the first $k\le\log(en)$ odd integers one may take $L=k^{1/3}$ and $r=C' k^{-1/12}$ with a sufficiently large fixed $C'$, giving an uncovered fraction $O(k^{-1/6})$. This is a coverage bound, not an excess risk rate.

For the second assertion, if $J_1=1$, follow the one-start truncated tree at $z$. A final bin of length in $[u,2u)$, $u\ge1$, requires oscillation at least $u^2/16$ on the deterministic radius-$2u$ neighborhood of $z$, since otherwise it would have split. With both endpoints retained, $D(z)$ is bounded by that final length. Sum the $C_q u^{-3q/2}$ probabilities over dyadic $u$, taking $q$ arbitrarily large and allowing the exponentially rare slope exception. This proves (2) in the main example.

**If 1 is absent**, restrict attention to the first start. Its nominal roots have length $B=T/J_1\to\infty$. For $1\le u\le 8B$, $D(z)>u$ implies a deterministic interval of length $u/16$ in one of those roots, within distance $u$ of $z$, has no split. Indeed $z$ is at distance greater than $u$ from the support endpoints and in at least one direction its root extends for $B/2$. The terminal bin containing the midpoint of this interval has length at least $u/16$. The preceding oscillation argument still bounds this event by $C_q u^{-3q/2}$ plus the rare exception. It only needs that the mark is deterministic and the terminal bin is long.

For $u\ge T/2$ the event is empty by the support endpoints. For $8B<u<T/2$ the event requires at least $\lfloor u/(4B)\rfloor$ consecutive complete roots inside $[z,z+u/2]$ to remain unsplit, since their own interior splits would be retained. Take the first such roots deterministically. Their union has length at most $u/4\le T/8$ and hence probability mass at most $1/4$. On $c\ge b/2$ and $T|b-c|\le 1$, each unsplit root requires true oscillation at least $c_b B^2$ for large $B$, by the midpoint bound and the drift bound $O(B)$. The exceptional probability is $O_b(e^{-c_b T})$ by Hoeffding.

For the true oscillations alone, one can bound the joint probability by a constant times that in a Poisson process of intensity $nf$. Indeed conditioning on total count $n$ multiplies probabilities of events inside this union by at most the largest point probability of the independent outside count divided by $\Pr(\mathrm{Pois}(n)=n)$, bounded by a universal constant since the outside mean is at least $3n/4$. In the Poisson process root oscillations are independent, each with failure probability at most $C_{b,q} B^{-3q/2}$ by the centered Poisson maximal moment inequality (use Doob and the moments of the terminal centered count of mean at most $2T^2 B$). For any $s>0$ their joint failure probability is thus $O_{b,s}(u^{-s})$. Indeed with $m=\lfloor u/(4B)\rfloor\ge2$, take $q$ large enough to bound the product by $B^{-sm}$ eventually, and use $u<4B(m+1)$ and $B\ge2$. Integrating these tails proves the same distance moment bound for any first start. This step accounts for the erasure of the forced boundaries.

This reasoning has a useful consequence for **deterministic** regularly spaced grid sites $z_i$ with spacing converging to a fixed $\Delta>0$. Their average probability of $D(z_i)>r$ tends to zero. For $r<\Delta/4$, such a site contributes an interval of length at least $r/2$ where $D>r/2$ by the Lipschitz property of distance, and these intervals are disjoint. Larger thresholds follow immediately.

## 3. Why average coverage suffices for the oracle risk

Work against $f$. Take $G=\lceil\lambda T\rceil$ equal grid cells for any fixed $\lambda>0$, spacing $\Delta_n=T/G\to\Delta=1/\lambda$ in the scaled coordinate. The normalized squared loss $T^2\|H-f\|_2^2$ is $1/T$ times the sum of
$$
 V(a,b')=b^2 l^3/12+(Z(b')-Z(a))^2/l,\qquad l=b'-a.
$$
Let the grid-optimal histogram against $f$ be the benchmark for the following proof only.

Fix a small $r>0$ below $\Delta/10$. Include the support endpoints and thin $S$ to a maximal $r$-separated subset containing them. Send each grid site $z_i$ to a nearest retained point $s_i$, with a consistent tie rule. This map is nondecreasing and $e_i=|s_i-z_i|\le D(z_i)+r$. Move the benchmark's cuts by this map, deleting repetitions. Zero-width images contribute zero since we retained one count assignment per location. Every nonempty image bin has length at least $r$, so the construction avoids integrability problems from nearly coincident cuts.

Write $W_i=|Z(s_i)-Z(z_i)|$, using the assigned counts. Then
$$
 \limsup_n\frac1{G+1}\sum_i E W_i^2\le C r .
 \tag{3}
$$
For $e_i\le2r$ use the oscillation on a fixed radius-$2r$ window. The rest contributes $o(1)$ in the average by Cauchy–Schwarz, (2), and the deterministic-site conclusion. Here and below, oscillations in radius $A(1+e_i)$ have uniform moments of every fixed order for each fixed $A$. Indeed sum over dyadic radii, using Cauchy–Schwarz with the deterministic-window moment bound and the arbitrarily high moment bounds on $e_i$. No independence of the displacement and the count error is needed.

Take $\eta=\sqrt r<1/2$. On a benchmark bin $[z_i,z_j]$ of length $l$, if $e_i+e_j\le\eta l$, the image cost is at most
$$
 (1+C\eta)V(z_i,z_j)+C(\eta\Delta_n)^{-1}(W_i^2+W_j^2)
$$
by comparing lengths and using $(u+v)^2\le(1+\eta)u^2+(1+1/\eta)v^2$. Sum over the selected bins and then bound the errors by twice the sum over **all** sites. By (3) the normalized error has limsup $O_\lambda(\sqrt r)$.

On each remaining bin charge the endpoint with greater $e$, say $i$. Then $e_i>\eta\Delta_n/2>2r$ for small enough fixed $r$ and large $n$. The length of the image and the distances of its endpoints from $z_i$ are bounded by $A_\eta e_i$ with $A_\eta=2+2/\eta$. Its entire cost is at most
$$
 C_b(A_\eta e_i)^3+
 r^{-1}\operatorname{osc}^2_{|z-z_i|\le A_\eta(1+e_i)} Z .
$$
For fixed $r$ this has bounded second moment uniformly in $i,n$. Each site is charged at most twice. By the vanishing average probability of $e_i>2r$ the expected sum divided by $T$ tends to zero. This step is why the order of limits matters.

Let $L_S$ be the minimum true loss over the pool. By the comparison, taking $n\to\infty$ and then $r\downarrow0$, its normalized expected loss has limsup at most the critical grid limit $R(\lambda)$ of [Theorem A](grid-general.md). The same theorem gives $R(\lambda)\to C_*\int_0^1(bf)^{2/3}$ as $\lambda\to\infty$. The free oracle gives the matching lower bound. The pilot refit satisfies
$$
 \|H-f\|_2 \le \sqrt{L_S}+2\|g-f\|_2
$$
by the triangle inequality and optimality, while $E\|g-f\|_2^2=O(n^{-1})$. Cauchy–Schwarz proves the stated result. The argument also gives $T^2(\|H-f\|_2^2-L_*)\to0$ in $L^1$ by nonnegativity.

## 4. Sorting-order work

Use the real-arithmetic model with fixed-degree polynomial root finding charged constant cost. This describes mathematical complexity, without a floating-point stability guarantee. After sorting the observations, candidates for one optimal affine split are the observation gap endpoints and the stationary points in each gap. At a fixed fraction $z$ of the parent count on the left, the gain has the form
$$
 cwm(t-z)-(m^2/w)(t-z)^2/[t(1-t)]
$$
with $w$ the original parent width, $m$ its global empirical mass and $t$ the relative position. Thus only bounded-degree equations are needed. Empty parents have no positive split.

Each accepted child is at least one quarter of its parent and the parent length is at least 1 in the scaled coordinate. Starting lengths are at least 1 eventually. There are at most $4T$ final bins per start and depth $O(\log n)$. Hence the pool has size $O(TK_n)$ and full shortest paths cost $O(T^2K_n^2)=o(n)$ when $K_n\le\log(en)$ with cumulative masses stored. Sorting and ordinary bookkeeping fit within $O(n\log n)$ time and $O(n)$ space.

Scanning entire parents at each generation costs $O(n\log n)$ per start in the worst case. The following pruning makes the **expected** scan cost $O(n)$ per start. For a parent of length $l$ compute the chord residual at the midpoint by binary search. If the midpoint penalty is $Q$, every maximizer is within $2\sqrt{Q/l}$ of the midpoint by the bias comparison, even when the midpoint gain is nonpositive. In this statement maximize over interior cuts when an improving cut exists. To test for improvement, search only the indicated band, including the gaps touching its endpoints. This band has radius at most $4O/l$ for the parent oscillation $O$ of $Z_c$. Use a full scan for exceptional small slopes if desired, or simply use this same rule for every $c>0$ and stop when $c=0$.

Group examined parents by dyadic length $a\le l<2a$, $a\ge1$, and by the deterministic length-$a$ cell containing their left endpoint. Each group lies in a deterministic window of length at most $3a$. There are only boundedly many parents per group, since every point lies in boundedly many nested parents of this scale by balance. In that window let $O_c,O_0$ be the oscillations of the pilot and true centered processes. On $c\ge b/2$ the number of observations examined per parent is bounded by
$$
 C(1+T^2 O_c/a + T O_0).
$$
Indeed the band intersected with the parent has true probability at most its physical width times $\sup f$, and its centered count is bounded by $T O_0$. The expected bound is $O(T^2/\sqrt a)$ since $a\le T$. There are $O(T/a)$ groups, giving $O(n)$ after summing scales. The exceptional event $c<b/2$ costs at most $O(n\log n)$ times an exponentially small probability. Binary searches add $O(T\log n)$ per start. This proves $O(n\log n)$ expected total work for $K_n\le\log(en)$.

**Optional worst-case cap.** Always complete the first truncated tree. For the $i$th additional start, allow at most $n\log(en)/i^2$ operations, dropping its candidates on overrun. This gives $O(n\log n)$ worst-case time. By the expected cost bound and Markov's inequality the probability of dropping any of the first fixed $k$ starts tends to zero. This is enough in Section 2 because $k$ was fixed until after the sample limit. The first tree’s distance envelope is unchanged. Thus the capped refit has the same oracle coefficient.

## In Lean

[`greedy_starts`](../lean/Greedy/PoolAny.lean) has no hypotheses on the trees and allows lists without 1. It is for $f(x)=1+b(x-\frac12)$, $0<b\le2$, and for splitting with $f$ known. Check with `python3 oracle/lean/Greedy/check-sufficiency.py` from the root of the repository (`GREEDY_JOBS=1` for a serial build). The parts are:

* **Midpoints fill the gaps.** Let the starts be at most $B$, and let the number of distinct odd parts tend to infinity. For each start $j$ take the unique $m=2^aj$ in $(B/2,B]$. A partition with gaps $\ell_s$ that contains all midpoints $(i+\frac12)/m$ has $B^2\sum_s\ell_s^3\to0$ ([`GreedyNominal.cubic_limit`](../lean/Greedy/Continuum.lean)). [Finite version](../lean/Greedy/NominalStarts.lean): with at least $Q^3$ different odd parts, a grid of at least $B$ cells and tolerance $1/D$ of a cell, the missed fraction is at most $3D^2/Q$. This replaces the Fourier argument of section 2.
* **Actual cuts.** A nominal parent of length $l\ge512$ is cut within $64l^{-1/4}$ of its nominal midpoint, except with probability at most the exceptional probability plus $2C/l^q$, under a bound on moments of order $4q$ ([Displacement](../lean/Greedy/Displacement.lean)). One witness for each site is chosen before seeing the sample ([Coverage](../lean/Greedy/Coverage.lean)).
* **Counts.** A Poisson envelope up to the 32nd moment ([Window32](../lean/Greedy/Window32.lean)).
* **From the sample to the conditions.** The files `Pool*.lean` build the trees and the pool from the sample. A choice among equally good cuts may be nonmeasurable, so the errors and the loss are replaced by least measurable majorants ([PoolEnvelope](../lean/Greedy/PoolEnvelope.lean)). For lists without 1 an exponential moment of the differences between the counts of the two halves bounds the chance that many neighbouring bins all stay whole ([PoolWhole](../lean/Greedy/PoolWhole.lean)). The proof above compares with a Poisson sample here.

*For the fitted line* the theorems [`sharp_fitted`](../lean/Greedy/Fitted.lean) and [`sharp_histogram`](../lean/Greedy/Histogram.lean) are **Lean, conditional**. They cover $f(x)=1+b(x-\frac12)$, $0<b\le2$, with lists that contain 1. The hypotheses `Fitted`, [`Representation`](../lean/Greedy/Many.lean) and [`Admissible`](../lean/Greedy/Bridge.lean) are not proved for trees built from a sample.

## Interpretation and limits

The proof permits arbitrarily slow growth, with no quantitative recommendation for the number of starts. It needs no stochastic independence between the trees. Distinct odd parts disperse the nominal midpoints, and the high-level greedy splits stay close enough to those midpoints. The oracle improvement here depends on **recombination**. The proof does not show that choosing the single best tree recovers the oracle. The [companion lower bound](greedy-finite-gap.md) even rules this out when the chosen start is allowed to depend on the data but stays below $T/D$ for sufficiently large fixed $D$. No extra interior knots, either deterministic or sampled, enter the fitted histogram. The additional regular grids and thinning are proof devices.
