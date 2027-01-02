# Oracle risk from short greedy trees for every fixed $H^1$ density

**Paper proof, [AI-refereed](../reviews/greedy-starts-referee.md), except the running time.** No human has read this.

**What Lean has.** A simpler rule with the same limit is **Lean**: [`greedy_rule`](../lean/Greedy/RuleTheorem.lean). It is one measurable histogram of the sample, for all densities in $H^1[0,1]$ ([statement](../entries/greedy.md#4-several-starts-together)). It differs from the algorithm below in four ways.

* There is no resolution test and no sample splitting. All numbers $M\le n$ of blocks are tried. The histogram and $M$ together minimize the squared distance to a cross-validated linear spline plus $\frac Mn$.
* The line of a block is the least squares line of that spline on the block. Its error on one block is then small compared with the noise in one bin. Below, the line is fitted to the observations in the block. Its error there is of the same order as the noise in one bin, and [`local_lines_uniform`](../lean/Greedy/BlockTheorem.lean) does not allow that.
* The greedy trees are complete. They have no smallest width and no rule that rejects cuts far from the middle.
* The running time and the number of bins are not in Lean.

Ties may be broken in other ways ([`fit_bound`](../lean/Greedy/RuleBound.lean)). The price $\frac1n$ per block makes the chosen number of blocks $o(n^{1/3})$ in mean, so the number $K$ of starts tends to infinity in probability.

**Why the choice works without a test.** For fixed large $A$ let $M$ be about $n^{1/3}/A$. By `local_lines_uniform`, the pool of $M$ has a histogram with scaled excess at most $\varepsilon(A)$ for large $n$, and $\varepsilon(A)\to0$. Its price is $n^{2/3}\frac Mn\le\frac1A$. The minimizer has at most this sum, up to the scaled error of the spline, which tends to zero. So its excess plus its own price has upper limit at most $\varepsilon(A)+O(1/A)$ for every $A$, and both tend to zero ([`fit_bound`](../lean/Greedy/RuleBound.lean)).

**Why the rule is measurable.** For a fixed count, the gain of a cut is a continuous function of its place, zero at the ends of the bin. The leftmost maximum of a continuous function that is measurable in the sample is measurable ([`argmax_meas`](../lean/Greedy/RuleArgmax.lean)). So each cut of a tree is a measurable function of the sample ([`exists_step`](../lean/Greedy/RuleStep.lean)), the pool is a countable family of such points ([`mem_blockPool`](../lean/Greedy/RuleWalk.lean)), and there are countably many partitions to choose from ([`exists_choice`](../lean/Greedy/RuleChoice.lean)).

The Lean proof of `local_lines_uniform` is also different from the one below. It needs no Brownian limit for the trees and no moving of grid knots by distances. Fix a mesh of blocks with $m$ nodes each. If all nodes of a mesh block have a greedy cut just below them, these cuts keep the mesh optimum up to a small factor ([`mesh_env`](../lean/Greedy/BlockSharp.lean)). This holds for nearly all mesh blocks, by the count of odd parts ([`cover_place`](../lean/Greedy/BlockCover.lean)). The rest is filled with bins that end near cuts of the tree from one part. The mean loss of such a bin on a rare event is small ([`charge`](../lean/Greedy/BlockPrice.lean)). In blocks where the slope is small, only these bins are used ([`crude_env`](../lean/Greedy/BlockClass.lean)).

**The paper proof.** The statistical benefit of [pooling cuts](greedy-many-theory.md) extends beyond lines. The proof uses only the elementary pilot and oscillation estimates of [the block construction](greedy-general.md) and the established free and grid constants. In particular it needs no Brownian entrance theorem and no conjecture about periodicity.

Let $f$ be any fixed density in $H^1[0,1]$. Let $T=n^{1/3}$, $I(f)=\int_0^1(f|f'|)^{2/3}$ and $L_*$ be the unrestricted empirical histogram infimum against $f$. There is a sample-only histogram $H$ satisfying
$$
 \boxed{\quad T^2 E[\|H-f\|_2^2-L_*]\to0,\qquad
 T^2 E\|H-f\|_2^2\to C_* I(f).\quad}
$$
All retained interior cuts except $o_P(T)$ block boundaries were actually chosen by greedy splitting. There are $O(T\log\log n)$ bins at most. In the real arithmetic model the worst-case work is $O(n\log n)$, including sorting. The result is pointwise in $f$, allowing zeros and flat pieces.

## Algorithm

For $f\in C^{1,\alpha}$ with any unknown $\alpha>0$ take $M=\lfloor T/\log T\rfloor$ equal blocks. For general $H^1$ use the following sample-based refinement of these blocks. Work at sufficiently large $n$ throughout.

* At level $h$ use $M2^h$ equal blocks of width $w$, with $L=Tw\ge1$. Apply the first-passing resolution test of [the block note](greedy-general.md#choosing-a-resolution-without-knowing-the-smoothness) on these partitions. In brief, project each of two half-samples separately on blockwise affine functions at this level and at one common much finer nested level of dimension between $T^{3/2}$ and $2T^{3/2}$. Take the first $h$ where the inner product of the two fine-minus-current differences, multiplied by $L^2 T^2$, is at most one. Default to the last level. The test can also be used for smooth densities.
* On **all** observations, fit on every chosen block $D$ the affine line $\widehat g_D$ with value $N_D/(nw)$ at the midpoint $z_D$ and slope $\widehat b_D=12\sum_{X_i\in D}(X_i-z_D)/(nw^3)$. Use one-sided count conventions and masses relative to the full sample. Reflect decreasing lines. If a line is constant, that block can stay whole.
* In each block take the first $K=\max(1,\lfloor\log L\rfloor)$ positive odd starts. For each $j$ start with $j$ equal parts. Recursively choose the best improving split against $\widehat g_D$, stopping at widths below $1/T$ or when the best split falls outside the middle half (reject that split). Stop also when no split improves. Keep every accepted split as a candidate, **omitting** the forced $j$-division points. Keep the two block endpoints. Retain all distinct (position, cumulative count) pairs. If storing only one assignment per position, give priority to the one-start path.
* Take a shortest path through these candidates from one end of the block to the other, minimizing squared error against $\widehat g_D$. Concatenate the resulting empirical histograms.

Any slower diverging $K(L)$ also works. A finite constant number of starts has no such general guarantee, as the bin budget alone shows. When the preferred block size is known in advance there is no sample splitting.

## Reduction to deterministic blocks

Let $g_D$ be the true affine projection on $D$, with slope $b_D$. Write $g$ and $\widehat g$ for the assembled projections. The level selection proof in [the block note](greedy-general.md) uses only nesting, the dyadic ratio and comparable widths. It applies verbatim with equal blocks. With probability $1-O_f((1+\log T)^7 T^{-1/2})$, the level belongs to a deterministic set of at most two levels, each satisfying
$$
 L\to\infty,\qquad L^2 T^2\|f-g\|_2^2\le5/4 .
$$
For the smooth version the unrefined level already satisfies these conditions. Set $A_D=n\|f-g_D\|_{2,D}^2$, $B_D=n\|\widehat g_D-g_D\|_{2,D}^2$. On the indicated deterministic levels $\sum w A_D=O(1/L)$, $\|B_D\|_{L^p}\le C_{p,f}$ (a moment bound for any fixed $p$), and $T^2\|f-\widehat g\|_2^2\to0$ in each fixed $L^p$. The slopes $b_D$ converge as step functions to $f'$ almost everywhere and in spatial $L^2$.

Put
$$
 Y_D=\frac{T^2}w\|H-\widehat g_D\|_{2,D}^2 .
$$
The one-start truncated path is feasible. Thus for every $1\le R\le L$,
$$
 \|Y_D\|_{L^p}\le C_{p,f}\left((1+A_D)/R+R^2(b_D^2+L^{-3})\right). \tag{1}
$$
Indeed the proof of (4) of [the block note](greedy-general.md#block-estimates) bounds the tree stopped for analysis at $R$, and the actual truncated tree only continues it by improvements down to the threshold 1. This also gives the same polylogarithmic moment bound for the global loss on every tested level. The exceptional event above can be discarded in expectation by Cauchy–Schwarz. It suffices on each deterministic admissible level to prove
$$
 \sum_D w E\Big[(Y_D-C_*(f(z_D)|b_D|)^{2/3})_+\Big]\longrightarrow0 . \tag{2}
$$
Taking the sum of these positive excesses over the at most two possible levels handles selection without independence. The deterministic Riemann amplitudes converge in integral by uniform integrability. The pilot-to-truth replacement costs $o(1)$ in scaled expected loss by Cauchy–Schwarz. The unrestricted lower bound then gives both conclusions.

## Local comparison on a good block

Consider a deterministic sequence of blocks with $A_D\le L^{-1/2}$, $b_D\to b\ne0$, $f(z_D)\to v>0$. Work in coordinates $t=T(x-\inf D)$ on $[0,L]$. Let
$$
 Z(t)=\frac{N[\inf D,x)-n\int_{\inf D}^x f}{T},
 \qquad U(t)=Z(t)+T^2\int_{\inf D}^x(f-\widehat g_D).
$$
The pilot cost in units of $n$ is $\widehat b_D^2 l^3/12+(\Delta U)^2/l$ on a bin of rescaled length $l$. The sum divided by $L$ is $Y_D$ for the chosen fit. The oscillation of $U$ on any deterministic subwindow of length $d$ is bounded in $L^p$ by $C_p(\sqrt d+(d/T^{p-2})^{1/p})$ for $p\ge2$, since the drift has oscillation at most $\sqrt{2d(A_D+B_D)}$. On fixed windows that drift even vanishes in probability. Its deterministic part is bounded by $\sqrt{d A_D}$, and its random affine part by $C d\sqrt{B_D/L}$ using equivalence of norms on affine functions.

**Coverage.** For the distance $D_S(t)$ to the pooled candidates within the block, for any fixed $r>0$ and finite $p$,
$$
 L^{-1}\int_0^L\Pr(D_S(t)>r)\,dt\to0,\qquad
 \sup_{t} E D_S(t)^p\le C_{p,b,f}.
 \tag{3}
$$
Here and below constants in the moment estimates can depend on $b,v$. On $|\widehat b_D-b|\le |b|/2$ the midpoint bound of [the linear proof](greedy-many-theory.md#1-how-accurate-are-the-coarse-greedy-cuts) applies with oscillation of $U$ divided by $|\widehat b_D|$. The complement has probability $O_s(L^{-s})$ for every fixed $s$ once $L$ is large, by the $L^{-3/2}$ slope moment bound relative to $b_D$. There $D_S\le L$. For any large fixed $a$, nominal parents with length in $[a,2a)$ therefore have their greedy cut within $C_b a^{-1/4}$ of their midpoint except with probability $O_{b,p}(a^{-p/4})+o(1)$ by the same ancestor induction. At any fixed number $k$ of odd starts, all such generations eventually exist nominally. The distinct integer frequencies on the block scaled to $[0,1]$ give the same missed fraction at most $16 a^2/(k r^2)$ for nominal midpoints within $r/2$. Select just the first qualifying parent at each covered point. Let $n$, then $k$, then $a$ tend to infinity. The one-start distance estimate by the terminal length uses only the same oscillation bounds, giving the second part of (3).

**Benchmark.** Fix a grid spacing $\Delta>0$ in rescaled coordinates and an integer $m\ge1$. Subdivide $[0,L]$ into $m\lceil L/(m\Delta)\rceil$ equal cells with spacing tending to $\Delta$. Require every $m$th site to be used, and minimize the pilot cost over grid subsequences separately on each group of $m$ cells. Let $V_D$ be the sum divided by $L$. Then
$$
 V_D\longrightarrow M(|b|,v,\Delta,m)/(m\Delta)\quad\text{in }L^2,
 \tag{4}
$$
where $M$ is the expected optimal cost on $m$ Brownian grid cells of variance rate $v$ and slope $|b|$, as in [the grid theorem](grid-general.md). Indeed on any one group the centered count increments divided by $T$ converge to independent centered normals of variances $v\Delta$, by the bounded triangular array CLT. For two disjoint groups the joint limit is also independent since all off-diagonal covariances are $O(1/T)$ and the largest individual scaled summand is $O(1/T)$. The shared drift vanishes on these groups and the slope converges. Their minima are continuous functions of finitely many arguments. The unsplit costs bound the minima in every fixed moment, by the oscillation estimates. These conclusions are uniform over groups and distinct pairs by taking arbitrary sequences of indices. Averaging over the diverging number of groups proves (4).

**Moving the grid knots.** For $r<\Delta/10$ retain a maximal $r$-separated subset of the candidates containing both endpoints. Send grid sites monotonically to their nearest retained points and delete repetitions. Write $V'_D$ for the resulting pilot cost per length. The comparison of [Section 3 of the linear proof](greedy-many-theory.md#3-why-average-coverage-suffices-for-the-oracle-risk) gives
$$
 Y_D\le V'_D,\qquad \limsup_n E[(V'_D-V_D)_+]\le C_{b,v,\Delta,m}\sqrt r .
$$
To check the random slope here, on images with relative length error at most $\sqrt r$ caused by total endpoint displacement at most $\sqrt r$ times the length, the bias comparison is multiplicative for **every** slope. The endpoint noise errors use $U$ in place of $Z$, whose fixed-window second moment of oscillation is $O(d)$ for length $d$. By (3) and the Lipschitz distance argument the average probability of displacements over $2r$ vanishes. On the remaining exceptional bins the upper bound charged to a displaced endpoint $i$ involves $\widehat b_D^2(C_r e_i)^3$ and $r^{-1}$ times the squared oscillation of $U$ in radius $C_r(1+e_i)$, where $e_i$ is its displacement. Both have bounded second moment for fixed $r$ by (3), the slope moments and dyadic summation. This bounds the positive part pathwise before taking expectations. The comparison grid and its group boundaries need not survive in the fitted histogram.

Let $r\downarrow0$, then choose $m$ with $M/(m\Delta)$ arbitrarily close to its infimum, then $\Delta\downarrow0$. The grid constants converge to $C_*(v|b|)^{2/3}$. By (4) this proves vanishing expected positive excess along our good sequence.

## Integration and work

If instead $b_D\to0$ on good blocks, take $R$ fixed and then growing in (1). At almost every zero of $f$ its derivative is zero. Thus for almost every location the good-block contributions tend to zero, including along subsequences where the block is good. They are bounded by $C(1+b_D^2)$ in expectation, uniformly integrable in space. Blocks with $A_D>L^{-1/2}$ have total length $O(L^{-1/2})$ and negligible contribution by (1) at $R=1$ and $\sum w A_D=O(1/L)$. This proves (2).

The resolution test has $O(1+\log\log n)$ levels and the finest dimension is $O(\sqrt n)$. Each level can be computed in $O(n)$ work by accumulating counts and first moments and using nesting for the inner products. Each start has $O(L)$ leaves per block because of the width threshold, the middle-half rule and $j=O(1+\log L)$. Its depth is $O(1+\log L)$. Even scanning entire parents in sorted sample order, all starts over all blocks cost $O(n(1+\log\log n)^2)$ after sorting, with initial boundaries found by ordered scans. Each affine observation gap needs just a bounded-degree optimization. Sorting the candidates locally and doing full shortest paths costs $O(TL(1+\log L)^2)$ in total. Since $L=O(\log T)$, all work fits within sorting order. On the admissible levels $T/L=o(T)$, as claimed for the block boundaries.

This is an existence result for a usable algorithm. The proof does not prescribe a good finite-sample block width or start count. The experiments in [the comparison](greedy-many.md) use a single fitted **global line**, so do not test the nonparametric pilot or its resolution selector.
