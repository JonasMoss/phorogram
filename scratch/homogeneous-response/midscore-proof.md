**Conditioning on the midpoint.** For a further lower bound in (8),
write $z=B_0(1)$ and $a=B_0(1/2)=(z+g)/2$, where $z,g$ are
independent standard normals. Conditional on them, the two half
windows have independent bridges. For each realisation of those
bridges, the full maximum $Z$ (with the fresh normal integrated out) is convex in $(z,g)$, since each
candidate at fixed time gives a convex function of both coordinates.
Contract $z$ and $g$ independently in convex order before using the conditional bridges. Use the same grid as in the
signed bridge bound with cell width $1/6$, merging the positive
atoms above three at their mean and reflecting. This contraction
also applies to the fresh normal in the piecewise linear part of
the continuation.

On each half use the two independent directional bounds proved
above, applying association conditionally on the endpoints. This
gives four independent draws for a lower bound on the maximum,
because each of the two conditional maxima dominates the maximum
of its two independent directions in stochastic order. Keep all
three deterministic candidates $0,1/2,1$ in every comparison.

On a half beginning at $r=0$ or $1/2$ with starting ordinate $a_0$
and increment $\Delta$, the tilted extremum $(M,u)$ on a standard
unit bridge gives
$$
 U=r+u/2,\qquad
 X_0=a_0+sM/\sqrt2+(\Delta-sb/\sqrt2)u.
$$
Use eight binomial trials conditional on $u$. Compute the conditional
variance and covariance terms by the displayed affine formulas.
With $p_0=EU$ and $h=1+p_0$, use
$$
 EH^3\le h^3+(3+2p_0+r+1/2)\operatorname{Var}(U),\qquad
 E\sqrt U\ge\sqrt{r+\sigma^2/2}.
$$
The first follows by bounding $U-p_0$ from above in its third
central moment. The second follows by Jensen applied to the
Euclidean norm of $(\sqrt r,\sqrt{u/2})$, with $\sigma$ the
lower bound for $E\sqrt u$ on the unit bridge. The two sign
tests now require
$$
 s\left[y+(1-U)k+(1+2\theta)X_0-2\theta z-t(1+U)-\beta\right]\ge0
$$
at $u=0,1$ with $M=m_0$. The expression is increasing in $M$
and affine in $u$, with strictly positive coefficient of $sy$.
This verifies the direction over the entire state segment as before.

The [checker](../sim/homogeneous/check-half-bridge.py) uses the
[fixed-point calculation](../sim/homogeneous/check-half-bridge.cpp)
for the conditional polynomials. For every segment choose the best
of the three deterministic candidates at its midpoint and choose
a tilt separately for each of the four directions by the midpoint
test. Combine two independent draws at a time by retaining the
larger midpoint value, keeping the whole polynomial on that segment.
After each combination round the probabilities of winning down
and return the discarded mass to the chosen deterministic candidate.
This is legitimate by independent thinning on each winning event
because that deterministic candidate was always available. The
checker rounds to multiples of $10^{-11}$, using outward intervals
and charging any uncertainty $e$ in a linear coefficient by
$e(1+y^2)$. The C++ code uses signed integers up to 128 bits with
overflow detection enabled. The final minimisations over the 80
state segments, including the two tails, are exact rational tests.
