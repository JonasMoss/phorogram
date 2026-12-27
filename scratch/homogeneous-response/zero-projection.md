### A second square in the odd projection

**Theorem (Computer-assisted).** Under the hypotheses of §6,
$R(\delta,\lambda)>0.8255>r_*$ for every $\delta\ge2.543$ and
$\lambda\ge0$. No human has read this.

Use $d=2.543$ with the same filter, $k$ and $c$ as in the preceding
projection bound. We sharpen both charges in (8).

For the first, apply Cauchy–Schwarz to the positive semidefinite
matrix $P=K_o-6vv^\top$ and the vectors $e,\xi_\perp$. We have
$e^\top Pe=D_o-6\|v\|^2$ and $e^\top P\xi_\perp=\sigma Z_0$.
The denominator is positive for all sufficiently large horizons,
as certified below in the limit. This gives
$$
 \xi^\top K_o\xi\ge D_oY_0^2+2\sigma Y_0 Z_0+
 \frac{\sigma^2}{D_o-6\|v\|^2}Z_0^2.
$$
In the limit the last coefficient exceeds $\gamma=0.0317$. Indeed
$$
 \sigma^2=\frac{\int(A-0.3039h)^2\,dm}{U}-(D_o-0.3039)^2
$$
by orthogonal projection. The checker encloses both terms and
$D_o-6U$ by the same panel method as before. Subtract $\gamma Z_0^2$
inside the positive part in $C_1'$. Increasing $\sigma$ still raises
this bound by convexity and symmetry after conditioning also on
$|Z_0|$. Interpolation now costs at most $(D_o+\gamma)/(4\cdot56^2)$
at step $1/56$ after rounding $D_o$ down.

For the second charge replace $V/2$ by
$$
 W(y)=0.20(1.602-y)_++0.32(1.36-y)_++0.09(0.85-y)_+ .
$$
We verify for all $g>0$ that
$$
 2[T(1+g)-T(1)]/g+gy^2/4+W(y)\ge k .
$$
For $g\le0.24$ the last two terms are minimised at $y=1.602$,
since $g\cdot1.602/2\le0.20$. Use (7) and $1.602^2/4\ge c$.
For $g\ge3$ use $W(y)\ge0.8321-0.61y$ and
$2[T(4)-T(1)]>0.61^2$, then complete the square. For the discarded
long bins in the trace argument this costs at most $2T(1)+0.61^2$
per bin.

On each remaining panel $[u,v]$ of length $0.001$ the checker bounds
the first term below by $2[T(1+u)-T(1)]/v$ and minimises
$uy^2/4+W(y)$ at the knots and any stationary points within the
linear pieces. The lower bound for $T(l)$ is
$$
 \rho l\sum_{j=0}^{31}
 \frac{2(-1)^j(l\Omega)^{2j}}{(2j+2)!}
 \left(\frac{0.97}{2j+1}-\frac{0.64}{2j+5}\right),
$$
by integrating the degree 64 upper Taylor bound for cosine in
$b(z/2)^2=2(1-\cos z)/z^2$. Convexity of $W$ gives the same passage
to the whole horizon as in (8). Each hinge expectation uses the
normal tail formula above with its own threshold.

The [checker](../sim/homogeneous/check-wide-projection.py) now uses
32,768 spectral panels, a $3072\times3072$ kernel grid and step
$1/56$ on the Gaussian cube, including for the preceding rows.
The two improved charges are below $0.01204$ and $0.00146$,
respectively. Using the unrounded enclosures in (8) gives the claim.

