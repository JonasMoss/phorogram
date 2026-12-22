# Removing the unit and location caps

The [audit](histogram-audit.md) found that clipping a scale in raw units can
make the unbounded estimator unusable after a change of units. The
[experimental wrapper](../sim/fancy_affine.R) uses $s=4\,\mathrm{IQR}_n$
and $c=\mathrm{median}_n$ on the line, $c=0$ on the half-line. Use type 7
empirical quantiles. Apply the [same rule](fancy-unbounded.md) in
$z=(x-c)/s$, including the same regular tails, and map the density back
with Jacobian $1/s$. This requires a positive IQR, automatic almost surely
in the density model for $n\ge3$. In exact arithmetic replacing $x$ by
$ax+b$ with $a>0$ multiplies all widths by $a$ and divides heights by $a$
($b=0$ on the half-line). The pilot sees identical standardized data.

**Claim.** For fixed $H^2$ densities on either domain the scaled ISE still
converges in $L^1$ to $C(f)$ of the [unbounded theorem](fancy-unbounded.md).
This is a written extension, without machine verification. The old
finite-choice proof for the dyadic scale alone would be insufficient.

## 1. Uniformity on compact sets of coordinates

Fix $0<d<D<\infty$ and $|c|\le D$, $d\le s\le D$, respecting the
endpoint. Work in physical coordinates where the target is always $f$.
The core has length $O(\log n)$ and eventually contains every fixed compact
subset of the domain, uniformly in these choices. Put $r=n^{1/3}$.
All statements below about good events allow arbitrary polynomial
failure exponents.

The pilot Bernstein bound holds simultaneously for all intervals in
the common core envelope. Snap both ends outward and inward to a lattice
of step $n^{-3}$ and use binomial Bernstein on the polynomially many
lattice intervals. Monotonicity and the $O_f(n^{-3})$ probability of
the differences give
$$
|P_n(I)-P(I)|\lesssim \sqrt{P(I)\log n/n}+\log n/n
$$
also for open or closed ends. This suffices for both pilot resolutions
with physical cell lengths $s/b$. The physical height and intensity
are the standardized ones divided by $s$. A standardized root slope
is $s^{3/2}$ times the physical one, and the physical noise subtraction
is $2(b/s)^3/n$. Consequently all estimates for heights, slopes and the
endpoint carry over with constants depending on $d,D$. The uniform
reference in physical coordinates is bounded above and below on these
events. The endpoint argument uses the envelope for *every* clipped
contrast and does not require controlling its selection probability.

Here are details concerning limits that could otherwise depend on the
moving grids. Along any sequence of coordinates and good outcomes the
population root slopes converge locally a.e. by differentiability on
$\{f>0\}$ and the variation bound on neighborhoods of radius $O(1/K)$
at Lebesgue points on the zero set. Uniform local integrability follows
from the same variation bound. The ordinary population incident slopes
converge to $f'$ in $L^2$ by the $O(K^{-2}\|f''\|_2^2)$ integrated squared
oscillation bound plus the disappearing exterior. Neighbor height
averages converge to $f$ in $L^1$ by bounded overlap and approximation
by compactly supported continuous functions. Thus the weighted tightness
argument for $fU$ applies unchanged. With physical $Q=1/(r w)$ the
proof of the approximation bound also applies, including dominated
convergence for $r^2 w^4 |f''|^2$. These sequential arguments prove
uniform convergence of the core approximation error and $\int fQ$
over the indicated choices on the good events.

For core sampling use the [quantitative net bound](uniform-sampling.md)
in physical coordinates with step comparable to $n^{-4/5}$. Allow
the two outer endpoints to move too. There are polynomially many
snapped endpoint pairs, adding only $O(\log n)$ to log cardinality.
For each snapped grid include the two outer neighborhoods in the
prefix argument. They are disjoint from the others, with only one
incident bin each. All widths, numbers of runs and budgets satisfy
the bounds of the unbounded theorem up to fixed factors. This gives
the same uniform $o(r)$ discrepancy even if a knot equals an observation.

## 2. Exterior sampling with moving grids

In physical coordinates every exterior bin has width in $[d/r,D/r]$.
Its projection error is handled uniformly by Poincaré on tails escaping
to infinity. For counts write $Y(I)=N_I-nP(I)$. Tile the domain by fixed
blocks $J$ of width $D/r$ (anchored at zero). Put
$A_J=\sup_{I\subset J}|Y(I)|$ over subintervals with either endpoint
convention. Then
$$
\mathbb E A_J^2\le C nP(J).
$$
Indeed center using an independent ghost sample and Jensen. Randomly
swap each pair by independent signs and use $(a-b)^2\le2a^2+2b^2$.
For either sample condition on locations and sort the points in $J$.
The signed sum over a subinterval is bounded by twice the largest
absolute partial sum. The martingale $L^2$ maximal inequality bounds
its expected square by $16 N_J$ including this factor. Average over
locations.

An exterior bin meets at most two such blocks up to endpoints, and
a block meets at most $2+\lceil D/d\rceil$ bins of a given exterior
grid. Fixed lattice boundaries have zero sample mass a.s. Thus
simultaneously for all coordinate choices,
$$
r^2\sum_{\rm exterior}\frac{Y(I)^2}{n^2 |I|}
\le \frac{C_{d,D}}{n}\sum_{J\ {\rm near\ tails}} A_J^2 .
$$
Here take all blocks intersecting the complement of the common inner
interval of radius $dR-D$ about zero, restricted to the domain.
Their total probability tends to zero. This proves a vanishing expected
upper bound with no moment assumption on $X$.

## 3. Rare coordinate choices

The central quantile argument in the [regular proof](regular-unbounded.md)
gives fixed $d,D$ such that the coordinates lie in the compact set except
with probability $O(e^{-cn})$. No upper tail moment of the observations
is needed. To handle very small $s$, let $M=\|f\|_\infty$. Once $n$
is large, the sample IQR interval contains at least $\lfloor n/3\rfloor$
points by the order statistic definition. If $s<t$, at least
$k=\lfloor n/3\rfloor-1$ other points are within $t/4$ to the right
of one observation. A union bound conditional on that observation gives
$$
\Pr(s<t)\le n{n-1\choose k}(Mt/4)^k\le n(C_M t)^k .
$$
Integrating $2t^{-3}\Pr(s<t)$ up to $1/(2C_M)$ and bounding the remaining
integral trivially gives $\sup_{n\ge n_0}\mathbb E s^{-2}<\infty$.
Every standardized fit has squared norm at most $C n^{7/10}$ by the
deterministic minimum width bound, including the regular tails.
Thus physical scaled loss is bounded by a polynomial in $n$ times
$1+1/s$. Cauchy–Schwarz handles the exponentially unlikely coordinate
event and the polynomially unlikely bad pilot and sampling events.
This proves the claim.

The result also permits any same-sample choice among a fixed finite list
of positive constant multipliers on the pilot resolutions, retaining
the two nested grids in each candidate. Each scaled loss converges in
$L^1$ to the same constant, so the maximum absolute deviation is bounded
by the sum of the absolute deviations. This observation supplies no
finite-sample selection criterion. The proof does not analyze ties from
rounding, computer overflow or the code's tail-index limit.
