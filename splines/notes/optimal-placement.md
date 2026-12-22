# Optimal deterministic histogram placement under MISE

The [histogram pilot construction](histogram-pilot.md) estimates the grid
from an independent subsample and attains the deterministic oracle limit.

## Scope and literature

The unrestricted sharp constant and locally equal construction are due to
[Kogure (1987)](https://doi.org/10.1214/aos/1176350490). See the
[literature audit](literature-histograms.md) for the exact theorem,
the possible regularity extension here, and Kogure's data-driven Rule 5.

The estimator uses ordinary bin counts divided by sample size and bin
width. The partition can depend on the true density and sample size but
is fixed before the observations. Both the number and locations of the
bins are optimized. This is an oracle benchmark.

* [Scott (1979)](https://doi.org/10.1093/biomet/66.3.605) optimizes a common bin width under integrated squared error.
* [Kanazawa](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0842-08.pdf)
  studies variable cells using Hellinger distance and sample spacings.
* [Rozenholc, Mildenberger and Gather (2010)](https://www.sciencedirect.com/science/article/pii/S0167947310001660)
  study selection among regular and irregular histograms by penalized likelihood.

These are related results. No priority claim is made for the following derivation.

## Sharp oracle theorem

Let $f$ be a density in $H^1(0,1)$, using its absolutely continuous
representative. Write $R_n(P)$ for the MISE of the empirical histogram
on a finite interval partition $P$ of $[0,1]$ with positive widths. Then
$$
\lim_{n\to\infty} n^{2/3}\inf_P R_n(P)
=\frac{3}{2\sqrt[3]{6}}\int_0^1 |f(x)f'(x)|^{2/3}\,dx. \tag{1}
$$
The infimum includes arbitrarily irregular partitions. There is no
minimum width, prescribed mesh, positive density floor, or Fisher
information assumption.

### Exact rescaling

Set $r=n^{1/3}$. For each cell $I$ let $w=|I|$, $p=\int_I f$,
$b=p/w$, $D_I=\int_I(f-b)^2$, $a=D_I/w^3$ and $q=1/(rw)$.
Extend $a,b,q$ as piecewise constants over the partition. By the
[exact binomial formula](irregular-knots.md),
$$
r^2 R_n(P)+r^{-1}\|P f\|_2^2
=\int_0^1 \left(a/q^2+bq\right)\,dx, \tag{2}
$$
where $Pf$ is cell averaging. The correction is at most $\|f\|_2^2/r$.
For $b>0$ put $t=(2a/b)^{1/3}$. The identity
$$
a/q^2+bq-3bt/2=b(q-t)^2(2q+t)/(2q^2)
$$
gives the sharp pointwise lower bound for $q>0$. If $a=0$ the infimum
is approached as $q\downarrow0$. If $b=0$ on a cell then $a=0$ as well.

### Lower bound for every sequence of partitions

Pass to a subsequence realizing the scaled liminf. If finite, the total
squared bias tends to zero. At any interior differentiability point $x$
with $f'(x)\ne0$, the width of the cell containing $x$ must tend to zero.
Otherwise a subsequence contains a fixed one-sided interval of positive
length starting at $x$. Its best constant approximation has strictly
positive error, by continuity and the nonzero derivative. This contradicts
vanishing bias. Ignore the countable union of partition boundaries.

For any shrinking intervals containing such $x$, differentiability gives
$f(y)=f(x)+f'(x)(y-x)+o(w)$ uniformly on the interval. Subtracting the
cell average and using $\int_I(y-\bar y_I)^2=w^3/12$ yields
$$
a\to f'(x)^2/12,\qquad b\to f(x).
$$
At interior points with nonzero derivative $f(x)>0$ by nonnegativity.
The pointwise bound in (2) and Fatou's lemma now give the right side of
(1) as a lower bound. At points of zero derivative the desired integrand
is zero and no shrinking argument is needed. This applies to approximate
minimizers within $o(n^{-2/3})$ of the infimum.

### Matching partitions

First fix any continuous intensity $q$ bounded above and bounded away
from zero, with $Q=\int q$. Choose $m=\lceil rQ\rceil$ and partition into
equal $q$-mass cells. The mesh is $O(1/r)$ and the cell intensity
$q_n=1/(rw)$ equals $m/(rQ)$ times the average of $q$ on its cell.
Hence $q_n\to q$ uniformly. The variance integral $\int b q_n=\int f q_n$
converges to $\int f q$.

The bias limit for $C^1$ targets follows from the same linear expansion,
now uniform by uniform continuity of the derivative. For general $H^1$
targets, the difference of the scaled root biases of $f$ and a smooth
$g$ is at most
$$
r\|(I-P)(f-g)\|_2\le r\,\operatorname{mesh}(P)\|f'-g'\|_2.
$$
The bound follows cellwise by Cauchy–Schwarz applied to increments.
The limiting root bias $\|f'/q\|_2/\sqrt{12}$ is also continuous in
$H^1$. Smooth approximation thus yields
$$
\lim_n r^2 R_n(P_n(q))=J(q)=
\int_0^1\left(\frac{f'^2}{12q^2}+fq\right)\,dx. \tag{3}
$$

The pointwise minimizing intensity on $\{f>0\}$ is
$$
q_*(x)=\left(\frac{f'(x)^2}{6f(x)}\right)^{1/3}.
$$
Set it to zero on $\{f=0\}$, where $f'=0$ a.e. Clip it to $[1/L,L]$
for $L\ge1$. These are the pointwise minimizers on that interval, so
their costs are dominated by $f'^2/12+f$ and converge to the desired
minimum. For fixed $L$ approximate the clipped function by continuous
functions in $L^1((f'^2+f)dx)$, clipping again to the same bounds.
The two maps $u\mapsto u^{-2},u\mapsto u$ are Lipschitz there, so the
costs converge. This proves that the infimum of (3) over continuous
positive intensities is exactly the right side of (1). Taking a limsup
for each fixed intensity proves the upper bound. A diagonal sequence
of these grids attains it. $\square$

## Interpretation and examples

When $q_*$ is continuous and strictly positive, use its quantiles directly.
Then $m\sim n^{1/3}\int q_*$ and normalized knot density is $q_*/\int q_*$.
The local width is asymptotic to $(6f/(n f'^2))^{1/3}$. With zeros or
singularities the proof gives regularized designs. It does not assert that
every optimal sequence has the same bin count. With a prescribed count
$m\sim c n^{1/3}$ the functional instead has the constraint $\int q=c$.

The cube root involves the Fisher information integrand for translation.
The sharp MISE constant involves a different integral. Minimizing (3) over
constant intensities gives $3\|f'\|_2^{2/3}/(2\sqrt[3]6)$. The ratio of
irregular to regular constants for nonconstant $f$ is therefore
$$
\frac{\int |ff'|^{2/3}}{(\int f'^2)^{1/3}}\le1
$$
by Hölder. Equality holds exactly when $f'^2$ is proportional to $f$ a.e.
For example $f(x)=3x^2$ has constant optimal intensity. The uniform
density is a separate degenerate case with zero risk using one bin.

For $f(x)=2x$, $q_*=(3x)^{-1/3}$ and the suggested endpoints are
$t_j=(j/m)^{3/2}$. This singular design can be checked directly.
For any partition here $D_I=w^3/3$ and $b$ is the sum of the two endpoints.
For $t_j=T(j/m)$ with $T(u)=u^{3/2}$ the mean value theorem gives
$m^2\sum w^3\to\int_0^1 T'^3=27/20$ and
$m^{-1}\sum b\to2\int_0^1 T=4/5$. Thus the leading risk is
$9/(20m^2)+4m/(5n)$, minimized at $m\sim(9n/8)^{1/3}$.
It attains (1), with ratio $3\cdot2^{2/3}/5$ to the best regular grid.
Here $\int f'^2/f$ diverges.

## Verification boundary

[Placement.lean](../lean/Placement.lean) verifies (2), the excess identity,
the local inequality and equality condition for $b>0$. For the single
histogram pilot, [OracleCost.lean](../lean/OracleCost.lean) verifies matching
fine-grid bounds under the stronger $H^2$ hypothesis. The unrestricted
$H^1$ limit and examples above are mathematical proofs outside Lean.
