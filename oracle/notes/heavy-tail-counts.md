# Heavy tails can force nearly linear oracle counts

Mathematical note for [the proposed count law](count-law.md). This is an argument for review using the uniform Poisson lemmas in [the compact count proof](../note/count-growth.tex). The tail lower bound in §2 is elementary and independent of those lemmas. No sharp count constant is assumed.

## 1. Results and conventions

Take the whole-line problem of [the risk note](whole-line-pilot.md). Bins are finite intervals, locally finite, and have empirical masses. Write $L_*=\inf_P\int(H_P-f)^2$ for the samplewise infimum. Write $m_n^-,m_n^+$ for the smallest and largest **occupied** counts attainable arbitrarily close to $L_*$ at fixed sample. These integers stabilize as the strict tolerance goes to zero. All probability statements below are for iid observations.

Set $s=\sqrt{e^{2e}+x^2}$ and normalize each of the following functions to integrate to one. All are smooth, positive, symmetric, strictly decreasing for $x>0$, and in $H^1(\mathbb R)$. For each row the claim is
$$
\Pr(m_n^-\ge c_f a_n)\to1,\qquad \mathbb E m_n^+\le C_f a_n.
$$
Consequently both expected counts are of order $a_n$.

| Density up to normalization | $a_n$ |
|---|---|
| $1/[s(\log s)^p]$, $1<p<3/2$ | $n^{1/p}$ |
| Same family, $p=3/2$ | $n^{2/3}\log n$ |
| Same family, $p>3/2$ | $n^{2/3}$ |
| $1/[s\log s(\log\log s)^2]$ | $n/\log n$ |

For the first family, $|f'|\sim f/x$ as $x\to+\infty$. With $y=\log x$, the count integral $I(f)=\int(f|f'|)^{1/3}$ has tail comparable to $\int y^{-2p/3}\,dy$. For the last row the corresponding integral is $\int y^{-2/3}(\log y)^{-4/3}\,dy$. These tests give precisely the division in the table.

The expected loss remains of order $n^{-2/3}$. For the upper bound, the regular width $h=n^{-1/3}$ has risk at most $h^2\|f'\|_2^2/\pi^2+1/(nh)$. A compact interval of nonzero slope gives the lower bound, as in the [whole-line risk argument](whole-line-pilot.md). The upper bound alone implies $L_*=o_P(1)$, which is all the tail argument needs.

## 2. Forcing knots where the tail is sparse

This proves the lower bounds in the first and last rows directly. Work in probability time $z=nF(x)$, in which the sample is a rate-one Poisson process conditioned to have $n$ points on $[0,n]$.

### Split calculation

Consider a proposed cut at $x$ inside a bin $[l,r)$ and let $a=x-l$, $b=r-x$. Let $d$ be the difference of the true average densities on the left and right portions and $D$ the difference of their empirical heights. Expanding the squares gives the loss reduction
$$
\frac{ab}{a+b}D(2d-D).
$$
For sufficiently large positive $x$, if $l\ge-1$ and $r\ge3x$, the true left average $u$ is at least $f(x)$ and the right average $v$ is at most $0.8 f(x)$. Indeed $f(2x)/f(x)\to1/2$, and at least half the right portion lies beyond $2x$. Thus if both empirical masses are within 5 percent of their respective true masses,
$$
|D-d|\le 0.05(u+v)\le 0.45d.
$$
The split strictly improves the loss. Bins with $l<-1$ reaching $x>1$ are excluded with high probability for all sufficiently near optimizers, since any constant on $[-1,1]$ incurs a fixed positive loss.

### Many cuts with simultaneous relative accuracy

Choose $K$ a sufficiently large fixed constant. Use deterministic centers $z_i$ spaced $6K$ apart in a tail region, leaving margins $K$ at both ends. A center is good if on **each** side every interval starting at the center of probability-time length $t\ge K$ within $[0,n]$ contains between $0.95t$ and $1.05t$ observations. The formulation includes both count conventions at jumps, by one-sided limits.

Before conditioning, failure for some $t\ge R$ has probability at most $C e^{-cR}$ by bracketing times between successive integers and summing Poisson Chernoff bounds. In particular success has probability at least $3/4$ for $K$ large. When there are polynomially many centers (at least $n^\delta$ for some $\delta>0$), a positive fraction are good with high probability even after conditioning. Truncate the tests at $A\log n$ and group centers modulo $O(\log n)$ so the truncated tests within each group are independent. A Chernoff bound in each group and a union bound for failures beyond the truncation give total failure $o(n^{-1/2})$ for large $A$. Conditioning costs $O(\sqrt n)$.

Suppose the region satisfies
$$
n\{F(3x)-F(x)\}<K
$$
at every center $x=F^{-1}(z_i/n)$. If no knot lies within $K$ of a good center in probability time, the enclosing bin has $r\ge3x$ and passes both relative accuracy tests. The split above forces a knot. This holds for limiting counts too. For fixed $n$ the admissible left and right lengths are bounded below by positive quantile spacings and $d\ge0.2 f(x)>0$, giving a strictly positive lower bound on the gain at that center. Take the minimum over finitely many centers. The bound can be extremely small.

Successive good centers force distinct occupied bins between their knots. The interval from $z_i+K$ to $z_i+5K$ contains at least $0.95(5K)-1.05K$ observations by the two tests at $K$ and $5K$. It lies between the forced knots. Thus the lower bound is proportional to the length of the tail region in probability time.

### Apply the test

For the first family use $x\ge\exp(B n^{1/p})$. The mass times $n$ between $x$ and $3x$ is at most $C/B^p$ there. The region has probability-time length comparable to
$$
n\int_{B n^{1/p}}^\infty y^{-p}\,dy\asymp n^{1/p}.
$$
For the last row use $x\ge\exp(n)$. The test quantity is $O((\log n)^{-2})$, while the region has length comparable to
$$
n\int_n^\infty\frac{dy}{y(\log y)^2}=\frac n{\log n}.
$$
This proves both lower bounds without any Brownian approximation or assumption about the mean constant. Even heavier examples follow by iterating logarithms.

## 3. Upper bound by local comparison

Partition each tail into shells $S_j=[e^j,e^{j+1}]$ and their reflections, with a fixed compact remainder subdivided into finitely many intervals. Ensure every interval has probability at most $1/2$. Let $w=|S|$, $q=P(S)$, $\lambda=nq$. On each interval we have uniformly
$$
c q/w\le f\le C q/w,\qquad |f'|\le C q/w^2 .
$$
We show that the expected maximal contribution to the count from observations in $S$ is at most
$$
C\min(\lambda,\lambda^{2/3}).
$$
The observation count suffices for $\lambda\le1$. Otherwise at most two bins cross the ends of $S$. Between the first and last knots in $S$ use local optimality. If there are fewer than two knots there is nothing else to bound.

Write $B(z)=nA(F^{-1}(z/n))$, where $A$ is the fitted CDF, and $u(z)=B(z)-z$. On the span between the two knots,
$$
E=\int |u'|^2\,dz=n\int (H-f)^2/f\,dx .
$$
Set $h=\lambda^{2/3}$. If the span in $z$ is shorter than $h$, all its observations are bounded by $h+2\sup|W|$ up to endpoints, with $W$ the centered count from the shell start. This has expectation $O(h)$ by the Poisson maximal inequality and the conditioning comparison below.

Otherwise divide the span into pieces of $z$-length in $[h,2h]$. This is a competitor preserving both end knots. To bound its loss multiply by $nw/q$. Each piece has physical width $b\asymp wh/\lambda$. Its scaled integrated squared bias is at most
$$
C(nw/q)(q/w^2)^2b^3\ \lesssim\ h^3/\lambda^2=1.
$$
Its scaled empirical error about the true piece average is at most $C(\Delta W)^2/h$. Cover the shell by deterministic $z$-cells of length $h$ with a possibly short last cell. The sum of the squared increments is bounded by a constant times the sum of squared oscillations on these cells, since each piece meets only a bounded number of cells and conversely. Each squared oscillation has expectation $O(h)$. For a variable of the increments within $S$, conditioning costs a bounded factor by comparing the largest Poisson atom on its complement to $\Pr\{\mathrm{Pois}(n)=n\}$.

It follows that the energy of every such fit is bounded by a common random budget of expectation $O(\lambda^{1/3})$. Indeed $E\le C(nw/q)L_S$ on the span, where $L_S$ denotes loss there, and one may replace the span while preserving the remainder of the fit. For near minimizers add $C(nw/q)$ times the tolerance. At each fixed $n$ only finitely many shells have $\lambda>1$, so one may make this extra term at most one simultaneously. Extend $u$ constantly outside the span within the shell.

For clarity, the final count step is precisely the dyadic upper bound of the [compact proof](../note/count-growth.tex) with $T=\lambda^{1/3}$. Divide the shell into $O(T)$ roots of length comparable to $T^2$ in $z$ and bisect whenever energy exceeds one down to lengths in $[1,2)$. On a leaf of length $b$ rescale time by $b$ and amplitude by $\sqrt b$. The tube lemma and first-observation charge give at most $K_b\sqrt b$ bins with uniformly bounded fourth moments of $K_b$ on all deterministic candidate leaves. Only the portion of each leaf inside the span is charged. A bin starting before the leaf costs at most one extra. At each depth $j$ the expected number of selected leaves is $O(T)$ by the common energy budget. For the supremum use the largest contributions up to the common bound on their number. Hölder bounds the expected contribution by
$$
C T2^{-j/2}(T2^j)^{1/4}T^{3/4}=C T^2 2^{-j/4}.
$$
Summing proves the claimed local estimate. This step needs no independence of the chosen knots.

For the power family sum at $\lambda_j\asymp n j^{-p}$, splitting at $M=n^{1/p}$. The upper bound is
$$
C\left(n^{2/3}\sum_{j\le M}j^{-2p/3}+n\sum_{j>M}j^{-p}\right),
$$
plus $O(n^{2/3})$ from the core. This gives the three orders in the table. For the last row use the shell bound up to $j=\lfloor\sqrt n\rfloor$. Hölder bounds this part by $O(n^{5/6})$ since $\sum\lambda_j\le n$. Beyond it the expected number of observations is $O(n/\log n)$.

## 4. Dense regions, the borderline case and the general lower bound

Here are the localization details for applying the compact lower proof. On an interval $S$ of length $w$ suppose that $f$ and $|f'|$ are each within a factor two of positive values $f_0,g_0$, with constant derivative sign. Other fixed comparison factors merely change constants. Use
$$
\ell=(f_0/(ng_0^2))^{1/3},\quad M=nf_0\ell,\quad
t=\frac{F(x)-F(x_{\rm left})}{f_0\ell}.
$$
Write $Z=(N-nF)/\sqrt M$ and $u=(nA-nF)/\sqrt M$, using common shifts at the origin as needed. Then the Poisson rate in $t$ is $M$, the jump size is $1/\sqrt M$, and the energy is $n\int(H-f)^2/f$. The available length is comparable to $w/\ell$.

Suppose we have a knot on either side of the middle half of $S$ within $S$, so bins tested in the middle stay inside $S$. In the unrestricted problem any strictly positive improvement bounded away from zero for fixed $n$ suffices. The following changes to the buffer proof in the [compact draft](../note/count-growth.tex) give a count of at least $c(w/\ell)\sqrt M$ with high probability when $M\to\infty$ and $w/\ell$ grows at least polynomially in $n$.

* The discrepancy of $F$ from its chord at distances $a,b$ from the enclosing endpoints is between $g_0ab/4$ and $g_0ab$ in absolute value. In $Z$ units this is comparable to the product of the two $t$-distances, since $ng_0\ell^2/\sqrt M=1$. Physical interpolation weights are within fixed factors of the $t$-weights. Thus the very same outer increment guards force a knot in each buffer. More explicitly, the absolute empirical chord error about the true chord discrepancy is bounded by a constant times $1+\min(A_1,A_2)$ in scaled units for endpoint distances $A_i$ in $t$. A large buffer makes this less than half the true discrepancy, giving a strict split of either sign.
* In a local competitor a piece of $t$-length $h$ costs at most $C(h^3+(\Delta Z)^2/h)$ in units $nL/f_0$, by the derivative bound and the exact empirical error decomposition. Consequently the flat-buffer replacement gives energy $O(d^3)$ in the crossing window and its buffers, with the same successive choices of parameters as in the draft. The simultaneous crossing event therefore forces at least $c\sqrt M$ substantial jumps there. Their margins in actual CDF units are at least $c/n$.
* Two such jumps in one bin force a split. Between the jumps the fitted CDF minus the empirical CDF crosses zero continuously from below. Move slightly to the right for increasing $f$, to the left for decreasing $f$. The absolute fitted discrepancy can be chosen positive and smaller than twice the absolute true chord discrepancy, with the profitable sign. For uniformity at fixed sample size, the occupied height is bounded on every bounded-loss sublevel by $n\|H\|_2^2$. The crossing is at distance at least $c/(nH)$ from the two substantial jumps. For the increasing case take the last upward passage before the second jump, and for the decreasing case the first after the first jump. On the required side no jump intervenes before a displacement of $c'/n$ in fitted CDF units, for a sufficiently small $c'>0$, since such a jump would force another passage. The derivative lower bound now gives a positive uniform gain at fixed $n,S$. Distinct blocks are separated by the forced knots.
* The probability argument of the compact proof uses only the centered Poisson process. On a length $D\asymp w/\ell$ truncate the two outward increment guards at $R=A\log n$. Before conditioning the probability of too few successful blocks is bounded by $C(1+R)\exp[-cD/(1+R)]+CD e^{-cR}$ once $M$ is large. The local event and guard constants are uniform in the stated comparison factors. Guards need only extend to the ends of $S$. Taking $A$ sufficiently large permits conditioning and a union bound over polynomially many intervals of polynomial length with $D\ge n^\delta$.

For any **fixed** such interval, anchoring the middle is automatic with high probability. A bin covering a whole outer quarter incurs at least a fixed positive loss by the lower slope bound. This proves the $n^{2/3}$ lower bound in the third row. More generally
$$
(w/\ell)\sqrt M=n^{2/3}w(f_0g_0)^{1/3}.
$$
For a $C^1$ density in $H^1(\mathbb R)$, apply this to any fixed finite disjoint family of intervals in $\{f>0,\ |f'|>0\}$ with comparison factors two. Constants in the count lower bound are universal for these factors. Such families capture arbitrarily much of the integral by compact exhaustion and subdivision. Take the finite family first, then let $n$ grow. This gives the implication
$$
I(f)=\infty\quad\Longrightarrow\quad m_n^-/n^{2/3}\ \longrightarrow\ \infty
\quad\text{in probability},
$$
and the ratio of the means diverges as well. This argument does not assert sufficiency of finite $I$ for arbitrary smooth densities.

For $p=3/2$ use the positive shells $j_0\le j\le n^{1/3}$. On each, $f_0\asymp q_j/w$, $g_0\asymp q_j/w^2$, $\lambda_j=nq_j\gtrsim n^{1/2}$, $w/\ell\asymp\lambda_j^{1/3}$ and $M\asymp\lambda_j^{2/3}$. The comparison factors are fixed. To anchor both sides, use deterministic cuts at the centers of the two outer quarters. If the corresponding quarter has no knot, the endpoints of the enclosing bin are at distance at least $w/8$ from the cut. Each portion thus has probability-time length at least $c\lambda_j$. Exclude $l<-1$ as in §2. The left average is at least $f(x)$ and the right average at most $(1-\eta)f(x)$ for some fixed $\eta>0$, by integrating the derivative bound on the first $w/8$ of the right portion and using monotonicity beyond. The relative-accuracy tests of §2 with tolerance $\eta/4$ at lengths at least $c\lambda_j$ hold simultaneously except with probability $O(\sqrt n\sum_j e^{-c'\lambda_j})=o(1)$. The split forces both anchors. The preceding local proof now applies simultaneously and contributes at least
$$
c\sum_{j_0\le j\le n^{1/3}}\lambda_j^{2/3}
\ \gtrsim\ n^{2/3}\log n .
$$

## 5. Always sublinear, with no universal sublinear rate

For every fixed $H^1(\mathbb R)$ density,
$$
\mathbb E m_n^+=o(n).
$$
Indeed use the continuous representative. For each $\epsilon>0$ take finitely many disjoint compact intervals in $\{f>0\}$ covering mass at least $1-\epsilon$, each of mass at most $1/2$. On each the comparison in §3 gives an $O_f(n^{2/3})$ expected count, with constants allowed to depend on the chosen intervals. The only change for $H^1$ is to sum the Poincaré bias bounds over the comparator pieces. The total scaled bias is at most $C n(\max b)^2\int_S|f'|^2=O(n^{1/3})$, since their physical lengths $b$ are $O(n^{-1/3})$. Bins without observations in these intervals are bounded by the number of exterior observations, of mean at most $n\epsilon$. Divide by $n$, take the upper limit and let $\epsilon\downarrow0$.

Conversely, given **any** positive sequence $r_n=o(n)$, there is a single smooth density in $H^1$ for which $\mathbb E m_n^-/r_n$ is unbounded. In fact the ratio of the random count to $r_n$ diverges in probability along a subsequence. Pick increasing integers $n_k\ge 4^k$ with $r_{n_k}/n_k\le4^{-k}$. Set $L_k=n_k^2$ and use
$$
g(y)=\sum_{k\ge1}2^{-k}L_k^{-1}e^{-y/L_k},\qquad
f(x)=c\,g(\log s)/s,\qquad s=\sqrt{e^{2e}+x^2}.
$$
Here $c$ is the fixed normalizing constant. The mixture $g$ integrates to one on the positive half-line, is decreasing and has bounded derivatives of all orders by uniform convergence. Thus $f$ is smooth, strictly decreasing on the positive half-line, integrable with $f(x)=O(1/x)$ and $f'(x)=O(1/x^2)$ at infinity. Also $\limsup_{x\to\infty} f(2x)/f(x)\le1/2$, enough for the split proof.

At $n=n_k$ use the positive tail $x\ge \exp(n_k^{3/2})$. Since $g(y)\le 1/y$ by monotonicity and integrability, $n_k\{F(3x)-F(x)\}=O(n_k^{-1/2})$ throughout this region. Its probability is at least a constant times $2^{-k}$ by integrating just component $k$ in $y=\log s$, since $n_k^{3/2}/L_k\to0$ and $dx/s\ge dy$. Its probability-time length is therefore at least $c' n_k2^{-k}\ge c'\sqrt{n_k}$. Section 2 gives $m_{n_k}^-\ge c'' n_k2^{-k}$ with probability tending to one. Dividing by $r_{n_k}$ gives a lower bound growing at least as $c''2^k$. The density is fixed once the sequence is chosen.

For this example $I(f)=\infty$ directly. On the positive tail $|f'|\gtrsim f/x$, so $I$ dominates a constant times $\int^\infty g(y)^{2/3}\,dy$. Even a single component $k$ gives a lower bound of order $2^{-2k/3}L_k^{1/3}$, tending to infinity.

## 6. How fine is the optimization?

These bounds refer to the infimum at each fixed sample size with tolerance sent to zero first. At $x\sim e^n$ the improvement can be exponentially small. The sparse-tail proof gives no such lower bound for a prescribed polynomial tolerance, an ordinary grid, or a pilot. The ordinary risk rate alone cannot distinguish these counts.
