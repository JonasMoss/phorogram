# What should a trend knot cost?

Take the [adaptive trend rule](adaptive-trends.md). Keep its lattice,
block lengths, price $6/n$ per piece and histogram optimization fixed.
Replace only the location charge. The following calculation separates
two effects that are easy to confuse.

## A jump at a boundary

Take two adjacent windows of length $h$ meeting at $x$. Write $a,b'$
for their empirical masses divided by $h$. The two-height step $S$ has
squared distance from its pooled mean
$$
 J=\frac h2(a-b')^2
 =\frac{(P_n[x,x+h)-P_n[x-h,x))^2}{2h}.
$$
This is exactly the squared coefficient of the unit Haar contrast on
the two windows. A trend knot makes the entire step representable.

How much does the knot save relative to **one affine line**? On
$[-h,h]$ the centered first moment is $(b'-a)h^2/2$ and the squared
norm of the coordinate is $2h^3/3$. Hence the slope explains $3J/4$,
leaving $J/4$. With two independent lines the residual is zero.
Thus two natural charges are the full energy $J$ of the step and
the local residual saving $J/4$. The latter is exact for this local
two-height problem. Actual histogram bins can cross trend knots and
the fitted lines can extend farther. Neither charge is an identity for
the change in global risk or an unbiased estimate of it.

Use $h=1/b$ for the dyadic regular reference size $b$ from the width
rule. This is one reference bin per side. Every admissible trend piece
has length at least $1/(2k_0)\ge h$, so the windows fit on either side.
This choice ties the test to the histogram resolution and lets us drop
the old $16/n$ cap. The block price remains exploratory.

## Why the uncapped version is sharp

**Claim.** Under the [adaptive theorem's hypotheses](adaptive-trends.md#a-sufficient-condition-for-the-whole-class)
on the design, width menu and safeguard, any fixed nonnegative multiple
of $J$ at this radius, plus any fixed nonnegative price per piece divided
by $n$, preserves both budget limits for compact $H^1$ densities.

**Proof.** In the energy comparison it suffices that the full penalty
of the original equal partition on $A$ has expectation $o(T^{-2})$.
Indeed, optimality and nonnegativity bound the loss in projected energy
by that penalty. Substitute this random bound for $Ck/n$ in the
Pythagoras step. The price per piece already meets this condition.

For the knots of the equal partition on $A$, $2k\le b$. Their windows
are disjoint up to endpoints. Decompose each Haar coefficient into
population and centered empirical terms and use $(u+v)^2\le2u^2+2v^2$.
By subtracting the local mean, Cauchy–Schwarz and Poincaré, the sum of
population squares is bounded by
$$
 C h^2\int_{U_k}|f'|^2,\qquad |U_k|\le 2k/b,
$$
where $U_k$ is the union of the windows. Since $b\asymp T$ and
$k/T\to0$ in probability, absolute continuity of the integral and
domination by $\|f'\|^2$ give the result after scaling.

For the noise, the knots are nested dyadically and $h$ is deterministic.
On $k\le\epsilon b$, dominate the sum by all knots of the largest dyadic
level at most $\epsilon b$ (take $0<\epsilon<1/2$). Each unit contrast
has variance at most $\|f\|_\infty/n$, giving scaled expectation
$O_f(\epsilon)$. On the remaining part of $A$, dominate by the level
$b/2$. Each centered empirical coefficient has fourth moment
$O_f(n^{-2}+b n^{-3})$ by expanding the fourth power, since the
single-observation contrast has squared supremum $b/2$. Thus the
scaled sum of squares has bounded second moment by Cauchy–Schwarz.
Use Cauchy–Schwarz again with $\Pr(k>\epsilon b)\to0$ and then send
$\epsilon$ to zero. This argument permits reuse of the same sample.
The remaining transfer is unchanged. This is a paper proof.

## A separate effect inside an affine block

For an affine signal $p$ on a block of length $L$, let $D$ average on
bins of lengths $l_i$ partitioning that block and $P$ project onto its
affine space. Put $E=\|p-\bar p\|^2$ and $\rho=\sum_i l_i^3/L^3$.
Integration gives $\|(I-D)p\|^2=E\rho$. Since the error has zero mean
and inner product $E\rho$ with $p-\bar p$, its affine projection has
squared norm $E\rho^2$. Thus the residual of $Dp$ sees only
$E\rho(1-\rho)$. For width limit $w$, the largest $\rho$ packs in
$\lfloor L/w\rfloor$ full widths and the remainder by convexity.

The slope diagnostic charges this maximum hidden energy using the
empirical projected slope. It ignores bin crossings and sampling noise.
The uncapped Haar theorem above makes no claim about this diagnostic.

## Paired comparison

[Raw data](../sim/penalized/geometry.csv), 100 samples per row,
budget multiplier 1. Same densities and shifts as the earlier study,
new seed 83715. The study is exploratory. We examined variants of the
radius on these same samples. Entries are mean scaled integrated squared
loss. Equal uses equal blocks. None retains the count price. Slope uses
the diagnostic above. Old is the earlier capped rule. SE is paired for
full Haar minus old.

| Law | n | Equal | None | Slope | J/4 | J | Old | SE |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Wave | 1000 | 4.149 | 5.957 | 7.245 | 4.206 | 4.156 | 4.208 | .042 |
| Shifted | 1000 | 5.776 | 4.988 | 5.116 | 4.616 | 4.594 | 4.633 | .025 |
| Wave | 4096 | 5.551 | 10.073 | 9.505 | 4.710 | 4.234 | 4.234 | .000 |
| Shifted | 4096 | 5.330 | 5.096 | 4.956 | 4.099 | 4.117 | 4.114 | .003 |
| Wave | 32768 | 5.685 | 4.980 | 4.914 | 4.600 | 4.626 | 4.832 | .034 |
| Shifted | 32768 | 5.433 | 4.898 | 4.770 | 4.526 | 4.549 | 4.717 | .029 |
| Rising | 4096 | .750 | .776 | .712 | .754 | .728 | .683 | .038 |
| Uniform | 4096 | .078 | .076 | .082 | .076 | .072 | .070 | .004 |

The full charge avoids the large loss at 4096 and is competitive with
the quarter charge at 32768. The latter has slightly lower mean loss
on both large waves. At 32768 the initial wave count was 16 and the
reference size 32, so the old and new windows coincide. There the
comparison with the old rule isolates removal of the cap. At other
scales the radius can change too. All adaptive fits were in the regime
requiring the distance check. No replacement occurred.
