# Deterministic integration along one branch of CART

*Brownian model. Research draft. The required starting lower sum remains open.*

For a strict gap in the [single-root problem](cart-status.md#one-long-root), it suffices to show
$$
  B(R)\ge 3.040\qquad(2^{20}\le R\le2^{21}).
$$
Here $B$ is the original [capped score](cart-local.md#2-a-bounded-quantity-along-one-branch). Given the [audited doubling estimate](cart-audit.md), this would give $LC(R)\ge3.000117$ for every $R\ge2^{20}$. Recovering the larger gap in the audit would require 3.08. Neither target is claimed here. The [randomized test](cart-peaks.md) retains its original threshold and interpretation.

## 1. Omit the sibling

Choose a uniform location independently of the root of length $R$. Follow the nested intervals $I_j$ containing it, starting at $I_0$. Write $l_j=|I_j|$, $p_j$ for the fraction of the winning cut from the left, and $z_j$ for its standardized noise. Set
$$
 G_j=l_j^3p_j(1-p_j)/4,\qquad S_j=(G_j-z_j^2)_+,\qquad
 w_j=1_{[L/16,16L]}(l_j)\frac{L}{l_j}\min(z_j^2,G_j+S_{j+1}).
$$
The [two-child formula](cart-branch.md#3-lower-charges-with-uncertain-children) has the additional nonnegative saving from the sibling. Thus this costs only one search per level and gives a pointwise lower bound even **before** applying the cap. The next cut is needed even if the child has already left the charged band.

Only indices 0 through 55 can contribute since $2^{21}(3/4)^{56}<3.63/16<L/16$. Pay each level its increase in the capped total,
$$
 c_j=\min\left(w_j,\left(8-\sum_{i<j}w_i\right)_+\right),
 \qquad B(R)\ge E\sum_{j<56}c_j .
$$
For $c_j$ one needs only $j+2$ cut locations and noise values, and the $j+1$ intervening turns. One can stop a prefix as soon as the sum reaches 8. This gives at most 114 continuous cut variables, plus the work of evaluating one-dimensional transition kernels. The number of possible histories can still be large.

The [short-interval estimate](cart-short.md) allows stopping at length 0.67 with a terminal payment determined by length. This reduces the maximum to 52 cuts.

## 2. A finite lower sum

At each depth separately take any finite set of disjoint boxes of prefixes. They may cover only part of the law. If $m_{ji}$ lower bounds a box probability and $v_{ji}\ge0$ lower bounds its payment, then
$$
 B(R)\ge \sum_{j<56}\sum_i m_{ji}v_{ji}.
$$
One can take $v_{ji}=\min(w_j^-,(8-\sum_{k<j}w_k^+)_+)$ using **upper** bounds on past expenditure. Boxes at different levels may overlap completely. Coarser prefixes can contribute even if further integration below them is abandoned. Uniform bounds on each of a covering set of closed length intervals would suffice.

[CartSpine.lean](../lean/HaarRisk/CartSpine.lean) checks the one-child charge, depth cutoff, capped payments, finite lower sum under box hypotheses and the conditional implication at 3.040. The [mesh comparison](../sim/cart/spine/README.md) found a cost of about 0.032 to 0.034 in mean score for dropping the sibling. Those trials used shorter roots. They give no deterministic bounds or certified approximation to the starting octave.

## 3. A probability calculation for a prescribed prefix

Here is a paper route to the box probabilities. It extends the [one-cut cell argument](cart-two.md#why-the-factor-is-12hp) to simultaneous small cells. Only a **lower** comparison is needed. In particular it is possible to use strict inner restrictions without proving convergence of derivatives for arbitrary curved walls.

Remove the root's random chord. This leaves a bridge, and none of the cuts, noise contrasts or payments change. Fix the turns through $m$ cuts and specify the cut positions $t_i$ and noises $z_i$ in order from the root. For interval $I=[a,b]$, length $l$, write $P_I$ for the linear interpolant of the two noise values, $r(x)=\sqrt{(x-a)(b-x)/l}$, and
$$
 W(t_i)=P_I(t_i)+z_i r(t_i),\qquad M_i=|l r(t_i)/2+z_i|.
$$
The necessary walls on the **whole** middle half of $I$ are
$$
 P_I(x)-l r(x)^2/2-M_i r(x)
 \ \le W(x)\le\
 P_I(x)-l r(x)^2/2+M_i r(x). \tag{1}
$$
Each specified cut touches one wall. Apply every applicable ancestor wall on each of the $m+1$ gaps between consecutive sites in spatial order, including the root endpoints. Gaps are the siblings left behind and the last pair of children. At a knot require strict clearance from all other active walls. Avoid zero heights, search endpoints and coincident domain edges at other cuts. Generic open boxes inside these requirements suffice. Deterministic coincidences between unrelated domain edges can instead be treated with both restrictions.

In a gap, take a bridge with the specified endpoint values. At a touching end, move its starting or finishing value a distance $\epsilon$ into the allowed region, keeping the walls fixed. Use the probability of staying in the corridor divided by one $\epsilon$ per touching end, then pass to the limit. The two distances can tend to zero independently. Write $D_J$ for a **lower** coefficient from a finite piecewise linear corridor contained in the walls. Only at the designated contact may such a corridor have zero clearance at an endpoint. Use strict slack on the interior, including at domain edges, and a strict inward slope margin at contacts. One can take limits from stricter corridors. This construction also works with extra restrictions at fixed interior knots. Use no divisor at an original root endpoint.

A lower integration element for this turn sequence is
$$
 \left(\prod_{i=1}^m \frac{\phi(z_i)}2 \,dt_i\,dz_i\right)
 \left(\prod_{J}D_J\right)
 \left(\prod_{i=1}^{m-1} f_i\right), \tag{2}
$$
where $\phi$ is the standard normal density and $f_i$ is the length fraction of the child followed. The last product accounts for an independent uniform location. It is omitted for an untagged prescribed sequence. There is one factor $1/2$ per cut, even if a gap touches at **both** ends. There is no conditional probability denominator left over from a previous generation.

### Justification for inner corridors

Tile the position variables by cells of physical length $\delta$. First restrict to an open patch away from the excluded boundaries, with a fixed ordering, fixed winning signs and nonvanishing intervening lengths. Require each designated winner to be in the interior of its cell. Expose the path on each of these cells, leaving all intervening pieces unobserved. With only the cells in hand, determine successive restricted winners there. This is possible because the endpoints of the next candidate interval have already been exposed. Use leftmost maximizers. Earlier walls across other cells hold eventually by strict clearance. The non-winning sign is harmless on each shrinking cell of nonzero limiting height.

Here are details for passing to the lower limit.

1. Use the values $y_i$ at the **left** ends of the cells as integration variables. With respect to Lebesgue measure in these values and independent standard Brownian paths $V_i$ on $[0,1]$, set the path on cell $i$ equal to $y_i+\sqrt\delta V_i$. The density is the product of the free Gaussian transition densities across the intervening gaps, divided by $\phi_R(0)$, where the subscript denotes variance. This follows by concatenating independent increments and pinning the final value. Conditional gap interiors are independent bridges. No maximizer has been conditioned on at this stage.
2. Fix the $y_i$ and paths as the cells shrink about the prescribed positions. The restricted winning ordinates converge to $y_i$. On a cell, all terms of the signed normalized score except the local Brownian increment change by $O(\delta)$, since the inherited endpoints stay separated and bounded. After multiplying by the local normalizer and dividing by $\sqrt\delta$, the differences from the value at the left edge converge uniformly to $\sigma_i V_i$ with the prescribed sign $\sigma_i$. Thus the winning-wall gaps in raw noise units at the two ends, divided by $\sqrt\delta$, tend to $H_i$ and $H_i-\sigma_i V_i(1)$ where $H_i=\max \sigma_i V_i$. Both are positive almost surely. In particular the restricted winners are interior eventually.
3. Put the inner polygons on the actual intervening gaps, moving their contact endpoints to the actual winning wall at the corresponding cell edge. They converge to the chosen polygons. The strict slope margins near each contact and uniform clearance elsewhere put them inside the actual walls for small $\delta$. At a moving domain edge impose clearance on a neighborhood, which can be shrunk afterwards. A path satisfying these restrictions has its true winners in the designated cells, by induction down the turns. The normalized bridge probabilities of these polygons converge to their inward coefficients by the finite transition calculation below. After dividing the product by $\delta^m$, the two gaps contributed by each cut therefore supply $H_i(H_i-\sigma_iV_i(1))$.
4. The tiling sum is an integral of cellwise constant terms divided by $\delta^m$. Use Fatou for nonnegative payments strictly inside the chosen boxes. The limiting expectation of each gap pair is $1/2$ since $H_i$ and $H_i-\sigma_iV_i(1)$ have second moment one by reflection and time reversal, and their difference has second moment one. Independent cell paths give the product. At the limiting **fixed** sites the density of the $y_i$ is the ordinary bridge density. Changing to the successive $z_i$ gives $\prod_i\phi(z_i)$ by recursive conditioning at fixed positions. The fraction occupied by the tagged interval converges to $\prod f_i$. This gives (2).

This reasoning gives lower sums by prescribing a corridor on each open patch, using smaller patches for strict margins and exhausting interiors. Endpoints of boxes can always be dropped. It needs no upper domination at singular configurations. The same argument permits a measurable family of strict inner polygons varying continuously within each patch. For a non-strict limiting choice first shrink the polygon towards its interior with a positive slope adjustment at the touching ends, then use convergence of the finite transition integrals.

### Evaluating a gap coefficient

Subdivide so no single segment has two contacts. Integrate the Gaussian transition densities over intermediate ordinates, multiplying by the survival factor for each straight strip, then divide by the free transition density of the entire gap. At a contact use the inward derivative of that segment's survival factor. The unnormalized survival vanishes there, so differentiating a Gaussian prefactor gives no additional term.

For duration $d$ and positive widths $a,b$, subtract the lower line and divide by the interpolated width $w(t)$. The bridge has straight mean in time $v=tb/(d w(t))$ and the covariance of a unit bridge multiplied by $d/(ab)$. This follows directly from the covariance at two times as in `Spine.squeeze`. Put $D=ab/d$ and let $u,v$ now denote the two endpoint fractions from the same wall. The free bridge survival factor in the unit interval is the killed transition divided by the free density. The image expansion is
$$
 \sum_{k\in\mathbb Z}
 \left(e^{-2D k(k+v-u)}-e^{-2D(k+u)(k+v)}\right).
$$
It follows by odd reflection at the endpoints, or by the heat equation with zero boundary values. At a contact, reverse time or reflect space to place it at $u=0$. The inward derivative in **raw units** is
$$
 \frac{2D}{a}\sum_{k\in\mathbb Z}(2k+v)e^{-2D k(k+v)}.
$$
The series and their first derivatives converge uniformly on bounded parameter sets with $D$ bounded away from zero and $a,b$ bounded away from zero. On finite polygons with bounded ordinate ranges and positive time steps this also justifies the simultaneous two-end limit by dominated convergence. A free segment requires no survival factor. One can impose different constraints on consecutive segments, intersecting them at each knot.

## 4. Checks and limitations

The [deterministic quadrature](../sim/cart/spine/README.md#conditional-mass-check) probes the next-cut formula at a fresh node, a node with one previous contact, and nodes with two. With exact walls and the full conditional density, integrating all the next-cut possibilities should reproduce the entering coefficient. This is a diagnostic for normalization. The program interpolates walls without an enclosure and uses ordinary floating point. Its numbers are not lower sums.

In the harder two-upper-contact example the computed mass ratio moved from 0.907 to 0.997 under refinement. The diagnostic still has visible discretization error. The [restricted calculation](cart-central.md) uses rational lower bounds on a family of actual starting lengths. It illustrates the much larger problem with enumerating narrow boxes. An effective implementation will need to account for most of the incoming mass at every early level.
