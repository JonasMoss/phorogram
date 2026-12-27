# Summing optimised Brownian block costs

[Local.optimized_sum_limit](lean/Penalised/SumLimit.lean) proves the Brownian
summation step after equation (16) in the [H¹ notes](entries/width-and-price.md)
for least squares. The convergence is in mean square. The result includes
densities with zeros and uses no empirical risk-limit hypothesis.

## The theorem

Let $f$ be an $H^1[0,1]$ density, $n^{1/3}w_n\to c>0$, $p\ge0$,
$|q|\le 1/2$ and $[a,b]\subset[0,1]$. For each positive integer $J$, take
ordered deterministic blocks of length $Jw_n$ in $[a,b]$, with disjoint
interiors. Assume that each interior point is eventually covered for fixed
$J$. The convention for integrating over a block is $(x_i,x_i+Jw_n]$.
The [complete grid](lean/Penalised/SumGrid.lean) starting at $a$ satisfies
these conditions even if it misses a terminal strip.

Write $w=w_n$, $F_i=f(x_i)$, and set

$$
\theta_i=\sqrt{nw^3/F_i}\,\frac1{Jw}\int_{x_i}^{x_i+Jw} f'(u)\,du,
\qquad \theta(y)=c^{3/2}f'(y)/\sqrt{f(y)} .
$$

At zero density use slope zero. The corresponding contribution has weight
zero. Let $V_J(\theta,p,q;P)$ be the [optimised cost](lean/Penalised/Value.lean)
on a Brownian path $P$. The paths $P_i$ have Wiener law and their
restrictions to $[0,J]$ are independent. Define

$$
S_{n,J}(q)=w\sum_i F_i V_J(\theta_i,p,q;P_i),\qquad
H_J(\theta,p,q)=\mathbb E V_J(\theta,p,q;P)/J.
$$

For each fixed $J$, the mean-square limit as $n\to\infty$ is
$\int_a^b f(y) H_J(\theta(y),p,q)\,dy$. Consequently

$$
\lim_{J\to\infty}\limsup_{n\to\infty}
\mathbb E\left|S_{n,J}(q)-
\int_a^b f(y)H(\theta(y),p,q)\,dy\right|^2=0.
$$

The Lean statement uses eventual bounds for every positive tolerance.
The threshold in $n$ can depend on $J$ and the block family. It works
uniformly over probability spaces satisfying the path-law hypotheses.
[Local.wiener_sum_limit](lean/Penalised/SumCoupled.lean) instantiates the
full grid on a product of Wiener spaces. The theorem does not assert a
limit for arbitrary simultaneous growth of $J$ and $n$.

## The variance improvement

[Local.value_variance](lean/Penalised/SumVariance.lean) gives a constant
$K$ for fixed $J,p,q$ such that

$$
\operatorname{Var} V_J(\theta,p,q;P)\le K(1+\theta^2).
$$

For each tiling subtract its cost on the zero path. The quadratic
deterministic bias cancels, leaving a noise term and a cross term linear
in the slope. A common bound over tilings also controls the difference
of their minima. Brownian fourth moments make the bound square-integrable.
Subtracting the deterministic zero-path minimum preserves variance.

[Window independence](lean/Penalised/SumIndep.lean) passes to the minima.
The [slope estimate](lean/Penalised/SumSlope.lean) bounds
$w\sum_i F_i^2(1+\theta_i^2)$ by a constant using the derivative energy.
Thus [sum_mse](lean/Penalised/SumConcentration.lean) proves
$\mathbb E|S_{n,J}-\mathbb E S_{n,J}|^2\le K' w_n$.
The bound concerns fluctuations around the finite-sample mean. The
deterministic approximation of that mean has no claimed rate.

## Convergence of the means

[Semiconcavity](lean/Penalised/SumContinuous.lean) gives continuity of the
expected optimum in the slope at each fixed horizon. The derivative
averages converge at differentiability points even for nonnested blocks.
At an interior zero the derivative vanishes, so the weighted cost tends
to zero even if the slopes grow without bound.

For a point $y$ in a block, let $r_i$ denote the average derivative there.
The absolute weighted cost per unit length is bounded by

$$
K(1+|f'(y)|^2)+K|f'(y)-r_i|^2 .
$$

The second term has vanishing integral by the existing block averaging
theorem. [SumDom](lean/Penalised/SumDom.lean) proves the needed version of
dominated convergence with this extra error. [blockMeans_limit](lean/Penalised/SumAverage.lean)
then gives the deterministic limit. [patchMean_limit](lean/Penalised/SumProfile.lean)
takes the subsequent limit in $J$.

## Random centring and the risk constant

The direct empirical comparison uses a Brownian cost with the random
baseline subtracted. The baseline is independent of the tilt in the sense
that its formula is unchanged when $q$ changes. For two tilts evaluated
on the same paths, [rawSum_sub](lean/Penalised/SumBaseline.lean) cancels
it exactly. Write $R_{n,J}$ for that baseline-subtracted sum.

On the full grid, [rawSecant_limit](lean/Penalised/SumSecant.lean) proves
that the Brownian secant

$$
\frac{R_{n,J}(q)-R_{n,J}(0)}{qc}
$$

converges in mean square to $c^{-1}\int_0^1 f(y)C(\theta(y),p)\,dy$
in the order $n\to\infty$, then $J\to\infty$, then $q\to0$ from either
side. This uses the [integrated derivative](PENALISED-TRANSFER-LEAN.md).

## What remains for the empirical histogram

[coupled_patch_sum](lean/Penalised/SumCoupled.lean) supplies the Brownian
mean-square bound and the [empirical path coupling](PENALISED-CLOCK-LEAN.md)
on the same space when the reference heights stay above a fixed positive
threshold. The full-grid Brownian result has no such restriction.

The deterministic theorem `empiricalBlockSum_sub_bound` bounds the difference
of two empirical tilted sums against the Brownian difference by twice
`sumError`. The [empirical block risk theorem](PENALISED-ERROR-LEAN.md) controls this error on positive patches. [Gluing](PENALISED-GLUE-LEAN.md) transfers the limit on positive interior patches. The [whole-interval theorem](PENALISED-EDGE-LEAN.md) removes the cutoff.

## Verification

Run `lake build Penalised` and `lake env lean oracle/lean/PenalisedSumCheck.lean`.
The [audit](lean/PenalisedSumCheck.lean) prints definitions, signatures and axioms.
