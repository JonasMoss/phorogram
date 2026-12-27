# One adaptive knot has strictly positive excess noise

Consider the [unit-slope experiment](homogeneous-gap.md) on $[0,L]$.
Fix **two bins** and a minimum width $0<\delta\le L/2$. Maximise the
fitted squared energy over all cuts $u\in[\delta,L-\delta]$. A constant
price per bin does not affect this choice. Write $\hat u$ for the winning
cut and let

$$
 N(u)=\frac{W(u)^2}{u}+\frac{(W(L)-W(u))^2}{L-u}.
$$

**Theorem.** The expected excess noise satisfies

$$
 \boxed{\quad
 E N(\hat u)-2\ \ge\ e^{-(L^3-2\delta^3)/24}
 \frac{2}{\pi}\sqrt{1-\left(\frac{\delta}{L-\delta}\right)^2}.
 \quad} \tag{1}
$$

Thus the excess is strictly positive whenever the cut can move. For
$L=2\delta$ it is zero. This concerns expectation, since the realised
noise can fall below two. The proof works for any deterministic square
integrable signal with the exponent replaced as described below.

Write $B(u)=(u^3+(L-u)^3)/12$. The expected loss per length is at least $L^2/48+2/L$ plus (1) divided
by $L$, by convexity of the sum of the cubed widths. At $\delta=1.58$
and $L=2\sqrt[3]6$, the lower bounds are about $0.07649$ for excess
noise and $0.84653$ for risk per length. More generally,

$$
 \inf_{0<\delta\le 1.60,\ L\ge2\delta}
 L^{-1}E\{B(\hat u)+N(\hat u)\}>0.830 .
$$

Indeed $L^2/48+2/L$ decreases to its minimum at $2\sqrt[3]6$ then
increases, and exceeds $0.8304$ outside $[3.36,4]$. Inside this interval
it is at least $r_*>0.82547$ and the increment is at least
$e^{-8/3}(2/\pi)\sqrt{21}/44>0.00455$. The last inequality uses
$e^{-8/3}>0.069$, $\pi<22/7$ and $\sqrt{21}>4.58$.
For instance the exponential bound follows by summing the Taylor series
of $e^{8/3}$ through degree 10 and bounding the remaining tail by the
degree 11 term times $1/(1-2/9)$.

## A Gaussian identity for choosing one direction

Let $V$ be a finite centrally symmetric set of distinct unit vectors
spanning a Euclidean space of dimension $d\ge2$, $G$ standard Gaussian,
and $v(y)$ any maximiser of $v\cdot y$ over $V$. Define

$$
 T(\theta)=E[(v(G+\theta)\cdot G)^2]-1.
$$

Let $P=\operatorname{conv} V$. For a face $F$ write $C_F$ for the
closed normal cone of all $y$ for which **every** point of $F$ maximises
the linear functional with direction $y$. Write $\phi_d$ for standard
Gaussian density. Then

$$
 T(\theta)=\sum_{F:\dim F=2}2\,\operatorname{area}(F)
      \int_{C_F}\phi_d(y-\theta)\,d\mathcal H^{d-2}(y).
 \tag{2}
$$

Include $P$ itself when $d=2$, with cone $\{0\}$ and counting measure.
No assumption of triangular faces is needed.

**Proof.** All points of $V$ are vertices by strict convexity of the
Euclidean ball. On the full-dimensional cone of a vertex $v$ put
$g=y-\theta$ and $\phi=\phi_d(g)$. The integrand of $T$ is
$-\operatorname{div}(v(v\cdot g)\phi)$. Integrate over all vertex
cones. The interface between adjacent vertices $v,w$ is $C_{[v,w]}$.
Its outward normal from the $v$ side is $(w-v)/|w-v|$. Combining the
two fluxes gives

$$
 |w-v|\int_{C_{[v,w]}} m\cdot g\,\phi\,d\mathcal H^{d-1},
 \qquad m=(v+w)/2 .
$$

Here $m$ is tangent to the interface because the two norms agree.
Thus $m\cdot g\,\phi$ is the **negative tangential divergence** of
$m\phi$. Apply the divergence theorem again inside that hyperplane.
In both steps one may truncate by balls and let the radius grow, since
Gaussian tails dominate every polynomial boundary factor.

For a polygonal two-face $F$ containing the edge $[v,w]$, the inward
conormal of $C_{[v,w]}$ at its facet $C_F$ equals the outward unit
conormal $n_{F,[v,w]}$ of the edge in the plane of $F$. In fact it is
orthogonal to the edge and points towards directions for which the edge
beats the rest of $F$. To check the incidence description, in the
relative interior of a cone the maximising face is exactly the labelled
face. Requiring its vertices to tie imposes as many independent linear
equalities as its dimension, and all other vertex inequalities are
strict. A facet therefore enlarges that face by one dimension.

The total coefficient of the integral over $C_F$ is

$$
 \sum_{[v,w]\subset F\ \mathrm{edge}} |w-v|\ m\cdot n_{F,[v,w]}
 =2\operatorname{area}(F).
$$

This is the planar divergence theorem for the position vector projected
onto the direction space of $F$. Its normal component on each edge is
constant and its planar divergence is two. This proves (2).

Pairing $F$ with $-F$ replaces the factor $\exp(y\cdot\theta)$ in the
shifted Gaussian density by $\cosh(y\cdot\theta)\ge1$. Consequently

$$
 T(\theta)\ge e^{-\|\theta\|^2/2} T(0),\qquad
 T(0)=E\max_{v\in V}(v\cdot G)^2-1. \tag{3}
$$

Dimension one gives zero excess directly. The key feature is selection
of **one signed direction**, so the two integrations occur on flat
polyhedral faces.

## Continuous cut locations

Use Gaussian white noise $G(h)=\int h\,dW$ on $[0,L]$. The unit contrast

$$
 v_u=\frac{1_{[0,u]}-(u/L)1_{[0,L]}}{\sqrt{u(L-u)/L}}
$$

is orthogonal to constants. The fitted score at $u$ equals a common
term plus $(G(v_u)+\langle v_u,x\rangle)^2$, with
$\langle v_u,x\rangle=-\sqrt{Lu(L-u)}/2$. Also
$N(u)=W(L)^2/L+G(v_u)^2$ by orthogonal decomposition. On a finite mesh
including both endpoints use (3) with all $\pm v_u$ and with $\theta$
the projection of the signal $x$ onto their span. Each contrast is
constant on the outer strips $[0,\delta]$ and $[L-\delta,L]$ and has
mean zero. Subtract the global mean of $x$ and replace its values on
both strips by their strip means. This preserves all contrast inner
products, and leaves squared norm $(L^3-2\delta^3)/12$. Thus this is
an upper bound on $\|\theta\|^2$. For a general signal use the squared
norm after the same averaging and centring.

At zero signal the two endpoint contrasts already give
$T(0)\ge(2/\pi)\sqrt{1-\rho^2}$ with
$\rho=\delta/(L-\delta)$. Indeed for correlated standard normals
$A,B$, the independent sum and difference give
$E|A^2-B^2|=(4/\pi)\sqrt{1-\rho^2}$.

Finally the signed continuous maximum is almost surely unique. For
each member $h$ of a countable orthonormal basis, condition on the
noise orthogonal to $h$. As a function of the remaining standard normal
coordinate the maximum is a finite convex Lipschitz function, almost
everywhere differentiable. At a differentiability point every winning
signed vector has the same coefficient along $h$, by testing that vector
at positive and negative perturbations. The residual process is continuous
and independent of the coordinate by Gaussian independence on a countable
dense set. Intersecting over the basis gives equality of the winning
vectors, which determine the sign and the cut. Therefore mesh maximisers
converge almost surely as the mesh tends to zero. For fixed $\delta>0$
the squared noise supremum is bounded by a constant depending on
$L,\delta$ times $\sup_{[0,L]}|W|^2$, integrable by Doob's inequality.
Dominated convergence proves (1).

## Scope

The same lower bound adds across disjoint deterministic blocks if each
block is constrained to have exactly two bins. It cannot be transferred
by conditioning on the neighbouring knots of a global optimum, since that
conditioning changes the Brownian law. A separate
[many-cut argument](knot-tilt.md#many-movable-knots-near-the-largest-count)
handles the straight line for counts close to the largest feasible
count. The general homogeneous gap remains open.
