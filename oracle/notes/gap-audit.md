# Audit of the homogeneous gap reduction

The finite tests in [the original reduction](homogeneous-gap.md) and
[the fractional variant](fractional-gap.md) are sufficient under their
stated ranges. The sign of the exact expectations remains open. This note
gives a smaller explicit error for the fractional test, and a stronger
finite interpolation rule. Neither improvement requires a new path model.

## Checking the comparison

* Work at a common scaled horizon for all vertices. At every fixed original
  tuning pair the change of units ranges over **all** long scaled horizons.
  The limiting upper score can be taken as a limsup of expected optima per
  length. The finite-horizon chord inequality passes to that limsup by
  subadditivity of limsup over a finite sum with nonnegative weights.
  For the relaxed comparison keep any one original positive floor fixed
  during this argument, and use the same upper bound for each such floor.
* The phase must be independent of the path and of the original optimiser.
  Conditional on that path and its cuts, write a length as $(m+u)h$,
  $0\le u<1$. Its rounded length is $(m+\operatorname{Bernoulli}(u))h$.
  The Bernoulli variables need no mutual independence. The cubic excess is
  $h^3u(1-u)(3m+1+u)$. For $m=0$ it is at most $lh^2$.
  For $l\ge1$ it is at most $(3+h)lh^2/4$, so in the unit-floor cases
  the cubic allowance can be multiplied by $(3+h)/4$.
  The endpoint term with original values is unbiased because it is linear
  in length. Jensen for the reciprocal applies only with a positive
  rounded floor. The relaxed calculation uses $q=1$, so after replacement
  by cell minima a collapsed edge only costs its nonnegative price and
  can be deleted. At either side of such a deletion the same cell value
  must be used.
* Extend to a two-sided Brownian motion before rounding. Conditional on phase
  the length in lattice steps is deterministic, and the recentered cell
  process has its ordinary law. In particular one may sum error bounds over
  deterministic lattice positions. One cannot treat the cells hit by the
  optimiser as independent fresh cells. Recentring preserves the combined
  trapezoid and endpoint expression. The two separate common areas have
  zero unconditional expectation.
* The long-edge split uses $E\exp(v|N(0,h)|)\le2\exp(hv^2/2)$ for
  $v\ge0$. The two endpoint drops are independent of each other. Only
  Cauchy–Schwarz is needed between their contribution and the Gaussian
  bridge term. The displayed geometric allowance at $K=14,h=1/64$ is
  about $8.67\cdot10^{-10}$, within the stated $10^{-7}$. The count of
  windows containing a complete interior edge is exactly $1+(T-l)/h$,
  including windows with equality at an endpoint. End strips have bounded
  expected absolute contribution at fixed mesh and block length.
* The exterior numerical checks give $-9.95144\ldots$ at price 40 in §1,
  $2.993571\ldots$ before rounding the §5 intercept, and the lower Mills
  bound $3.28076\ldots\cdot10^{-11}$ at $\sqrt{44}$. The gap-length
  cube in §5 uses the difference of independent window positions, so its
  third central moment vanishes even though successive gaps share a site.

## A two-edge correction for fractional tilts

Suppose the floor is one, $1/h$ is integral, $0<h<1$, $0<q<1$ and
$k=(1-q)/t$. Write $m_i$ for the minimum in cell $i$ and $u_i=m_i+d_i$
for the original ordinate at a rounded cut, so $d_i\ge0$. In the
fractional upper bound one may replace $D$ by the smaller of the old
bound and

$$
 D_2=\frac{32k(1+2h)}h\,
 \frac{\varphi(x)}{x^3(1-\exp(-3hx^2/4))^2},
 \qquad x=\frac1{2k\sqrt{1/2+h}}.
$$

This leaves the dynamic program unchanged. It applies **before** long
edges are split. For the subsequent truncation with the original constants
retain $(1+q)t\ge2$ and $0\le s\le40$.

**Proof.** For each rounded edge of length $l$ between $i,j$, the excess
of the endpoint expression at $u$ over that at $m$ is

$$
 \frac{k}{l}\{2(m_i-m_j)(d_i-d_j)+(d_i-d_j)^2\}-l(d_i+d_j).
$$

Bound the square by $d_i^2+d_j^2$. The resulting charge to endpoint $i$
is $2kd_i(u_i-m_j)/l-kd_i^2/l-ld_i$. At a shared interior cut $i$ with
left and right lengths $l,r$, set
$A=1/l+1/r$, $\alpha=r/(l+r)$, $\beta=l/(l+r)$, and

$$
 Z=\max_{\text{cell }i} W-\alpha m_{i-l/h}-\beta m_{i+r/h}.
$$

The total charge there is bounded by
$kA[2d_i(Z-lr/(2k))-d_i^2]\le kA(Z-lr/(2k))_+^2$.
This uses the same displacement on both incident edges. At a terminal
cut the one-sided version gives $k/l$ times the squared positive excess
of the central maximum minus the neighbouring minimum over $l^2/(2k)$.
Summing its expectation over all possible lengths is finite by the
one-edge Gaussian tail in the fractional note, uniformly in the horizon.
Only two terminal locations occur conditional on phase.

Translate the central cell to $[0,h]$ and put $M=\max_{[0,h]}W$.
Decompose $Z$ into three independent parts:

$$
 \alpha(W(0)-m_{i-l/h}),\quad
 M-\alpha W(0)-\beta W(h),\quad
 \beta(W(h)-m_{i+r/h}).
$$

Independence follows because each part depends on increments in a
separate interval. The first part divided by $\alpha$ has the law of
an independent $N(0,l-h)$ plus $|N(0,h)|$, by reversing increments
on the left. The last part divided by $\beta$ has the analogous law
with $r$. The central term is bounded by
$\max(M-W(0),M-W(h))$. Each of these two differences has half-normal
law of scale $\sqrt h$. Union bound over these two choices and the
eight possible signs of three half normals gives, for $z\ge0$,

$$
 P(Z>z)\le16\bar\Phi(z/\sigma),\qquad
 \sigma^2=\alpha^2l+\beta^2r+h=lr/(l+r)+h.
$$

No independence between the two central choices is used. Integrating
the tail as in the fractional note bounds the mean charge by
$32k A\sigma^2\varphi(y)/y^3$ with $y=lr/(2k\sigma)$.
Now $A\sigma^2=1+hA\le1+2h$ and

$$
 y^2=\frac{lr(l+r)}{4k^2(1+hA)}
 \ge x^2\frac{lr(l+r)}2
 \ge x^2[1+3(l+r-2)/2].
$$

The last inequality follows by expanding in $l-1,r-1$. Sum over **all**
possible central lattice sites (asymptotically $1/h$ per unit length)
and lengths $l=1+mh,r=1+nh$ for $m,n\ge0$. The two geometric sums
give $D_2$. This proof uses no independence between selected triples.

At $t=1.99$, $h=1/64$, the following are rounded evaluations of the
deterministic corrections in original risk units.

| $q$ | $t^{1/3}D/q$ from the previous geometric bound | $t^{1/3}D_2/q$ |
|---:|---:|---:|
| 0.80 | $6.40\cdot10^{-6}$ | $8.16\cdot10^{-11}$ |
| 0.75 | $1.90\cdot10^{-3}$ | $2.43\cdot10^{-6}$ |
| 0.70 | $6.25\cdot10^{-2}$ | $1.10\cdot10^{-3}$ |

## A stronger chord test

Keep one $q$ on each simplex in $(t,s)$. Let $A_i$ denote the **mean**
lower comparator at vertex $x_i$, $G_i$ its mean active gradient, and
$H_i$ a valid upper bound for the mean limiting upper score, including
all corrections. For $x=\sum_i w_i x_i$ the unnormalised excess is
bounded below by

$$
 \max_j\{A_j+G_j\cdot(x-x_j)\}
 -\sum_i w_i H_i-q r_* t^{-1/3}.
$$

Indeed each active path is a supporting function after linearisation,
and the upper score is convex. Averaging those supports with weights
$w_j$ and replacing $t^{-1/3}$ by its chord recovers exactly (2) of
the original reduction with the fractional target. Thus the displayed
test dominates the old test pointwise. To minimise it, intersect the
simplex with the half-spaces on which support $j$ is maximal, for each
$j$. On that polytope the expression is concave, so it suffices to
inspect all its vertices, including intersections and boundary points.
This works for a degenerate face as well. Additional supports from other
vertices are allowed if the same lower comparator is used.

The mapped price bands have straight chord boundaries. Consecutive
bands share boundaries and the outer chord of $40/t$ lies above its
graph, so their union covers the required domain. The improved test
requires recording the lower and upper means separately, up to a common
additive constant. A file containing only paired differences and lower
gradients does not determine all the support comparisons. Numerical
quadrature or rigorous bounds on these expectations remain necessary.
