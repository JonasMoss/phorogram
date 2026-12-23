# A sample-only greedy AMISE theorem for every fixed $H^1$ density

**Research draft.** This argument uses the [Brownian entrance proof](greedy-entrance-audit.md), the [large-ancestor and continuity estimates](greedy-risk.md) and the [two-mark transfer](greedy-transfer-audit.md). It gives a universal coefficient for a modified procedure with a small number of initial boundaries. Whether plain one-root greedy has such a coefficient is still open. The nonparametric pilot below is fitted on the same observations used to choose cuts and assign empirical heights.

## Result and simple version

Let $f$ be any fixed density in $H^1[0,1]$, including densities with zeros and flat pieces. Write $T=n^{1/3}$, $I(f)=\int (f|f'|)^{2/3}$ and let $P$ be the unit-variance Brownian greedy profile. For every nonempty **fixed finite** set $\mathcal J$ of positive integers the construction below gives an empirical histogram $H$ with
$$
 \boxed{\displaystyle
 n^{2/3}\|H-f\|_2^2\ \longrightarrow\
 I(f)\int_0^1\min_{j\in\mathcal J}P(s-\log_2 j)\,ds
 \quad\text{in }L^2 .} \tag{1}
$$
In particular this gives the MISE expansion. For $\mathcal J=\{1\}$ the coefficient is the average of $P$. The reduction in the coefficient from adding the option $j=3$ is exactly $\Delta_3$ from the [affine comparison](greedy-amise.md), times $I(f)$. This reduction could be zero. The number of prescribed starting bins is $o_p(T)$. The result is pointwise in the density.

For a $C^{1,\alpha}$ density with **any** $\alpha>0$, the following simple version suffices, without knowing $\alpha$.

1. Put $m=\lfloor\sqrt{T/\log T}\rfloor$ for large $n$. Divide the support into $m$ equal regions. In each region form $m$ consecutive blocks of lengths
$$
 w_r=\frac{u_r}{m\sum_{i=0}^{m-1}u_i},\qquad
 u_r=(1-r/(2m))^{-1},\quad 0\le r<m.
$$
2. In each block $D$ of width $w$ and midpoint $z$, fit the affine projection of the empirical measure,
$$
 \widehat g_D(x)=\frac{N_D}{nw}+\widehat b_D(x-z),\qquad
 \widehat b_D=\frac{12}{nw^3}\sum_{X_i\in D}(X_i-z).
$$
It may take negative values. Only the histogram is a density estimate.
3. For each $j\in\mathcal J$, start with $j$ equal subintervals of $D$ and run continuous-cut greedy against $\widehat g_D$ inside each, with strict improvements, global empirical heights and both limiting assignments of a point at a cut. Keep the candidate with smallest squared error against $\widehat g_D$ **in this block**. With $\mathcal J=\{1\}$ there is no selection. Decreasing lines can be treated by reflection, and a constant line needs no further splits.

For general $H^1$, use the resolution choice below **before** steps 2–3. The need for adaptation is that the bias of affine approximation on a block is little-oh of its width in root mean square for a fixed $H^1$ density on average, with no prescribed rate. The block lengths must also be large compared with $1/T$.

## Choosing a resolution without knowing the smoothness

Refine every base block into $2^h$ equal pieces at level $h$. Denote this partition by $\mathcal D_h$, let $L_h=T/(m^2 2^h)$ and stop at the last $h$ for which $L_h\ge1$. At each level the widths are comparable to $L_h/T$ by absolute constants. Let $\Pi_h$ be the $L^2$ projection onto arbitrary affine functions separately on these blocks. Take a still finer dyadic refinement $\Pi_*$ of the base partition with dimension between $T^{3/2}$ and $2T^{3/2}$, for all sufficiently large $n$.

Split the observations into two fixed halves only for this step. Denote the empirical projections, computed as in step 2 using the respective half-sample sizes, by $\widehat g_h^{(i)},\widehat g_*^{(i)}$ for $i=1,2$. Compute
$$
 \widehat q_h=L_h^2 T^2
 \left\langle \widehat g_*^{(1)}-\widehat g_h^{(1)},
 \widehat g_*^{(2)}-\widehat g_h^{(2)}\right\rangle.
$$
Use the **first** $h$ with $\widehat q_h\le 1$, defaulting to the last if none qualifies. Use every observation again in steps 2–3, with $D$ now a block at this level. A fine projection need only be stored on occupied cells.

Here are the deterministic levels to which this choice reduces. Set
$$
 q_h=L_h^2T^2\|f-\Pi_h f\|_2^2.
$$
By nesting, $q_{h+1}\le q_h/4$. For every sequence with bounded $L_h$, $q_h\to0$. Indeed subtract on each block a line of slope equal to the average derivative and choose its intercept to center the remainder. Poincaré gives
$$
 \|f-\Pi_hf\|_2^2\le C(L_h/T)^2\|f'-E_h f'\|_2^2,
$$
where $E_h$ averages on the blocks. The last norm tends to zero by continuous approximation. For $C^{1,\alpha}$, already $q_0=O(L_0^{4+2\alpha}T^{-2\alpha})=o(1)$.

Uniformly over the tested levels,
$$
 \Pr\big(\max_h|\widehat q_h-q_h|>1/4\big)
 \le C_f (1+\log T)^7 T^{-1/2} \tag{2}
$$
for large $n$. In fact $E\widehat q_h=q_h-L_h^2T^2\|f-\Pi_* f\|_2^2$, with the subtracted quantity $O_f(L_h^2/T)$ by the fine mesh width $O(T^{-3/2})$. In orthonormal coordinates on the difference space $\Pi_*-\Pi_h$, each half gives the true coefficient vector $v$ plus independent centered error with covariance operator bounded by $C\|f\|_\infty/n$ times the identity. This follows by testing a linear combination of the basis functions. The variance of their inner product is thus at most
$$
 C_f\left(\|v\|^2/n+T^{3/2}/n^2\right),\qquad
 \|v\|^2\le C_f (L_h/T)^2.
$$
Scale by $L_h^4 T^4$, then apply Chebyshev and a union bound to obtain (2).

Off this exceptional event the selected level belongs to a deterministic set of at most two successive levels. These are the first $h$ with $q_h\le5/4$ and, if available, the next, since that next level has $q\le5/16$. Both have $L_h\to\infty$, because $q$ already tends to zero at every bounded $L_h$, including its predecessor if $L_h$ is bounded. Thus it suffices to prove (1) for every deterministic sequence satisfying
$$
 L=L_h\to\infty,\qquad q_h\le 5/4 .
$$
The two possible levels need no conditional argument. The small exceptional probability will be handled by moment bounds below.

## Block estimates

In a fixed block write $g_D=\Pi_h f|_D$, $b_D=g_D'$ and
$$
 A_D=n\int_D(f-g_D)^2,\qquad B_D=n\int_D(\widehat g_D-g_D)^2 .
$$
The following bounds hold for all tested levels, with constants depending on the fixed density and moment order:
$$
 \sum_D w A_D\le C q_h/L,\qquad
 \|B_D\|_{L^p}\le C_p,\qquad
 \|\widehat b_D-b_D\|_{L^p}\le C_p L^{-3/2}. \tag{3}
$$
The first follows from $w\le CL/T$. The others follow by centering the two empirical sums for intercept and slope. The summands $1_D(X)$ and $1_D(X)(X-z)/w$ are bounded with second moments $O_f(w)$. Their centered sums have $p$th norms $O_{p,f}(\sqrt{nw})$ since $nw\gg1$, by the independent-sum moment inequality. Also
$$
 b_D=\int_D\frac{6(x-\inf D)(\sup D-x)}{w^3}f'(x)\,dx .
$$
This follows by integration by parts. The kernel is nonnegative of integral one and bounded by $3/(2w)$. Hence the step functions $b_D$ converge to $f'$ almost everywhere and in $L^2(dx)$ by differentiation and continuous approximation. In particular their squares are uniformly integrable across the levels as $n\to\infty$.

Use the coordinate $t=Tx$, and on $D$ write
$$
 Z(t)=\frac{N[0,t/T)-nF(t/T)}T+
 T^2\int_{\inf D}^{t/T}(f-\widehat g_D).
$$
For a bin of length $l$ in these coordinates, $n$ times the pilot loss is exactly $\widehat b_D^2 l^3/12+(\Delta Z)^2/l$. On any deterministic window of rescaled length $d$, the integral term has oscillation at most $\sqrt{2d(A_D+B_D)}$ by Cauchy–Schwarz. The centered count term has $p$th moment of oscillation at most $C_p(d^{p/2}+d/T^{p-2})$, $p\ge2$, by the signed partial-sum argument in the risk draft. These estimates also apply conditional on independent marks.

For each fixed $j$, write $H_{D,j}$ for the candidate and
$$
 Y_{D,j}=\frac{T^2}{w}\int_D (H_{D,j}-\widehat g_D)^2 .
$$
For every fixed $p\ge1$ and $1\le R\le Tw/j$,
$$
 \|Y_{D,j}\|_{L^p}\le C_{p,j}
 \left\{\frac{1+A_D}{R}+ R^2(b_D^2+L^{-3})\right\}. \tag{4}
$$
When $Tw/j<1$ the same bound with $R=1$ holds since $Tw\gtrsim1$ and $j$ is fixed.

To see this, stop for analysis at length below $R$, no improvement, or a chosen split outside the middle half. On every accepted balanced split the noise energy increases by at most $4\,\mathrm{osc}^2/l$, by comparison with the midpoint. On a failed or unbalanced split the remaining bias is bounded by a constant times the same quantity, since the midpoint bias gain exceeds the largest outer-quarter bias gain by $\widehat b_D^2 l^3/64$. At shorter leaves the bias per length is bounded by $\widehat b_D^2 R^2/12$. At scale $r\le l<2r$, $r=2^k R$, balanced ancestors give bounded overlap, so grouping by the deterministic $r$-cell containing the left endpoint costs at most a bounded number of terms per cell. The oscillation on its three-cell enlargement gives $L^p$ norm $O_p(1+A_D)$ for each charge. Sum over $O_j(Tw/r)$ cells, then over scales and divide by $Tw$. The $j$ initial squared mass terms cost $O_{p,j}((1+A_D)/(Tw))$ after division. If all roots are shorter than one but bounded below, use their unsplit costs. This proves (4) without a lower bound on the slope.

In particular summing (4) at $R=1$ gives a bounded $L^p$ norm for the scaled global pilot loss at admissible deterministic levels. At **any** tested level it gives $O_{p,f}(1+\log^2 T)$ since $\sum w A_D\le C_f L^2$. The scaled squared pilot error $T^2\|f-\widehat g\|^2$ has $L^p$ norm at most $C_p(1+\sum w A_D)/L$ by (3), hence tends to zero at admissible levels and grows at most polynomially in $\log T$ elsewhere. These bounds hold also for the blockwise choice, by its minimizing property and the triangle inequality for the true error. Taking maxima over the $O(1+\log\log T)$ levels costs at most that factor. Thus the exceptional event in (2) contributes $o(1)$ in $L^2$ to the scaled loss, by Hölder with fourth moments.

## Local limit

For a real $b$, $v\ge0$ and phase $s$, set
$$
 Q(b,v,s)=(v|b|)^{2/3}
 P\left(s+\tfrac13\log_2(b^2/v)\right)
$$
with continuous value zero when $bv=0$. For deterministic admissible levels we claim
$$
 \sum_{D\in\mathcal D_h}w
 \big\|Y_{D,j}-Q(b_D,f(z),\log_2(Tw/j))\big\|_{L^2}\longrightarrow0 . \tag{5}
$$

First restrict to sequences of blocks with $A_D\le L^{-1/2}$, $z\to x$, $b_D\to b\ne0$, $f(x)=v>0$ and the displayed phase converging modulo one. Divide costs by $\widehat b_D^2$, replacing the path by $Z/|\widehat b_D|$. For this argument one may restrict the divisor to be at least $|b|/2$ by replacing the slope coefficient on the exceptional event in the analysis. Its probability tends to zero by (3), and the actual output costs have bounded fourth moments by (4). Equivalently work only on the high-probability event and use arbitrary placeholders elsewhere. The bounded-divisor path has the oscillation estimates of the affine transfer, uniformly in the sequence.

For two independent uniform marks in $D$ the joint local path limit consists of independent two-sided Brownian motions of variance rate $v/b^2$. Here are the details specific to this use of the transfer.

* Each fixed rescaled window around a mark lies inside its initial interval with probability tending to one. The two windows are disjoint with probability tending to one since $Tw\to\infty$. Conditional on any such deterministic marks, disjoint count increments obey the joint CLT with cross covariance $O(1/T)$, and the conditional bridge proof in the [transfer note](greedy-transfer-audit.md) applies since $f$ is continuous and $v>0$. The offsets in their respective nominal grids are independent and uniform. The local limit is independent of these grids by the same deterministic-location argument.
* The deterministic drift from $f-g_D$ vanishes on fixed windows by $A_D\to0$. The stochastic affine difference has supremum at most $C\sqrt{B_D/(nw)}$ by equivalence of affine norms, so contributes $O_{L^p}(d/\sqrt L)$ to a window of length $d$. This tends to zero. No independence of pilot and local sample was assumed. The divisor converges to $|b|$.
* At large scales the count moment estimate and the $\sqrt{2d(A_D+B_D)}$ bound give bounded moments of both oscillation envelopes of §4 of the [risk draft](greedy-risk.md). The smallest radius tested is $1/(Tw/j)\gtrsim1/T$. Thus the same scaled endpoint recursion and summable failure probabilities give the required successful tails. The two-mark compactness, Brownian entrance uniqueness and stopped-branch continuity apply to each marginal. Each limiting marked output is a function of its own independent environment. For moment transfer one can use the marked-output argument in the [transfer note](greedy-transfer-audit.md), since the divided path has the same oscillation bounds. Explicitly, a first failed or unbalanced split at length in $[r,2r)$, $r\ge1$, requires oscillation $\gtrsim r^2$ on a window of radius $2r$ about the mark and has probability $O_p(r^{-3p/2})$ for every moment order $p$. Subsequent slope changes telescope to at most half the length lost. This bounds the output by $C(r^2+\mathrm{osc}^2/r^2)$ there, and on first reaching length below one by a constant times one plus the squared oscillation on a fixed window. These bounds give all fixed moments for the marked costs on the good event.

The conditional expectation of a uniformly marked bin's averaged cost is the block loss per rescaled length. Two independent marks therefore give its second moment. Brownian scaling, then restoring $\widehat b_D^2\to b^2$, gives the limit in (5) along this sequence since $b^2(v/b^2)^{2/3}=(v|b|)^{2/3}$. Hence convergence is uniform when $|b_D|,f(z)$ are bounded above and away from zero and $A_D\le L^{-1/2}$, by subsequence selection.

For $b_D\to0$ on these good blocks use (4) first with fixed $R$, then let $R\to\infty$. The cost and $Q$ both tend to zero. No analysis of a Brownian tree with zero slope is needed. At almost every point where $f=0$, the derivative exists and equals zero by nonnegativity. Thus for almost every $x$ the block containing it has either limiting slope zero or positive limiting density and nonzero slope. On good blocks (4) and boundedness of $P$ dominate the error by $C(1+b_D^2)$, uniformly integrable in space. Integrating gives convergence there. The remaining blocks have total length $O(L^{-1/2})$ by (3) and $q_h\le5/4$. Their contribution tends to zero by the same uniform integrability and $\sum_D w A_D=O(1/L)$. This proves (5).

## Averaging the starts

Taking the minimum over the fixed set $\mathcal J$ in (5) is valid by the Lipschitz bound by the sum of the coordinate errors. Replacing the pilot by $f$ for scoring the selected fit costs $o_{L^2}(1)$ on the scaled global loss by Cauchy–Schwarz and the pilot moments above.

At level $h$, every subblock of base type $r$ has $\log_2(Tw)=s_n+\log_2 u_r-h$ for a common $s_n$. The integer shift disappears. Replace $b_D$ by $f'(x)$ and $f(z)$ by $f(x)$ in the integral, with error tending to zero by continuity of $Q$ uniformly over the phase on compact sets, and uniform integrability. Approximate $f'$ in $L^2$ by continuous functions, using the same bound. For continuous arguments freeze both functions at the left end of each of the $m$ regions. The weighted sum over the base types now averages any continuous periodic phase function $F$ uniformly in the initial shift, since
$$
 \frac{\sum_r u_r F(s+\log_2 u_r)}{\sum_r u_r}
 \longrightarrow\int_0^1 F(t)\,dt,\qquad
 u(y)\,dy=2\log 2\,d\log_2 u(y),\quad u(y)=(1-y/2)^{-1}.
$$
The convergence is uniform for the compact family obtained by varying the frozen arguments on bounded ranges. Apply this with the minimum of the translated profiles and remove the continuous approximation. The integral of the amplitude is $I(f)$. This proves (1) for both deterministic candidate levels and hence for the data-dependent choice by (2).

The same argument with equal base blocks gives the phase-dependent integral of $\min_j Q(f'(x),f(x),\log_2(Tw/j))$ instead of the phase average. Neither design requires optimizing the whole grid, and neither describes a single unrestricted greedy tree begun on all of $[0,1]$.

## Two further consequences

**Using a familiar smoothing bandwidth.** If $f\in C^{1,\alpha}$ with $0<\alpha\le1$ known, one can take $m\asymp n^{1/(6+4\alpha)}$ in the simple version. The block widths are then of order $n^{-1/(3+2\alpha)}$, in particular $n^{-1/5}$ for twice continuously differentiable densities. To check this version directly, affine projection is bounded in sup norm by a universal multiple of the input sup norm by its two moment formulas. Subtracting a Taylor line therefore gives $\|f-g_D\|_{\infty,D}\le C w^{1+\alpha}$. Now $L\to\infty$, $A_D\le Cnw^{3+2\alpha}=O(1)$ uniformly, and the deterministic drift on a fixed window of length $d$ is at most $CdT w^{1+\alpha}=o(1)$. Thus all blocks qualify for the local-limit argument with this drift estimate replacing the small-$A_D$ condition. Equation (4) gives bounded global moments, and the scaled pilot error tends to zero by (3) and $\sum w A_D=O(1)$. The phase average is unchanged.

**Comparing the fits themselves.** Using the [coupled signed limits for different starts](greedy-initialization.md) also gives, for the two whole histograms formed from fixed choices $j,k$ on this same block design,
$$
 T^2\|H_j-H_k\|_2^2\longrightarrow
 I(f)\int_0^1 Q_{p,q}(s)\,ds\quad\text{in }L^2,
$$
where $p,q$ are the odd parts after removing their common odd divisor $d$ and $Q_{p,q}$ denotes the *paired* profile in that note. Indeed on a block with nonzero limiting slope, divide the common path by the **signed** $\widehat b_D$. At each mark both errors relative to the same pilot are exactly $\widehat b_D$ times the corresponding signed outputs in the rescaled coordinate, after multiplying the errors by $T$. The common grid starts at the block edge with nominal length $Tw/d$ and the two refinements have factors $p,q$. The coupled transfer in the linked note thus gives the local expression $(v|b|)^{2/3}Q_{p,q}(\log_2(Tw/d)+\frac13\log_2(b^2/v))$. Signed outputs squared are bounded by six times the averaged costs. The remaining blocks and all exceptional events are controlled by twice the sum of the two pilot losses. The same averaging removes the common shift. In particular for $I(f)>0$ the strict separation for different odd parts carries over to this nonparametric construction, regardless of whether scalar risk depends on the phase.
