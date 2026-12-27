### Keeping two Gaussian coordinates in the odd form

**Theorem (Computer-assisted).** Under the hypotheses of §6 the
limiting lower expected loss per length exceeds $0.8256$ for every
floor at least $2.546$, $0.8270$ from $2.55$ and $0.8304$ from $2.56$.
The calculation allows any fixed nonnegative price and an expected
score deficit $o(L)$. No human has read this.

Use the reference width $d$ in the first column below. Keep $\rho=0.99$
but raise the multiplier $a$ on its band by $0.03$. In (7) take
$k=0.8273$, $c=0.641$. The derivative calculation uses an atom of
weight $0.33$ at one. Three changes improve (8).

First, by monotonicity of $T$, the bound on $2[T(1+g)-T(1)]$ is at
least $k^2/(4c)$ once $g\ge k/(2c)$. Adding $g^2y^2/4$ gives at least
$gk|y|/(2\sqrt c)$ by AM–GM. For $0<g\le k/(2c)$ the same sum divided
by $g$ is at least $k+g(y^2/4-c)$, hence at least
$k\min(1,|y|/(2\sqrt c))$. Thus in (8) we may use $V/2$.

Second, in the finite Gaussian calculation put $e=v/\|v\|$,
$D_o=e^\top K_o e$ and $\sigma=\|(K_o-D_o I)e\|$. Write
$\xi=Y_0e+\xi_\perp$. Keep the cross term and drop only
$\xi_\perp^\top K_o\xi_\perp\ge0$. The resulting lower bound for the odd
quadratic form is $D_oY_0^2+2\sigma Y_0 Z_0$ with $Y_0,Z_0$ independent
standard normals. Here $Z_0$ is the normalised projection onto
$(K_o-D_o I)e$ if $\sigma>0$.

Third, every eigenvalue of $K_e$ is bounded by its Frobenius norm.
With an upper bound $M$ on this norm and an upper bound $J_+$ on its
trace satisfying $M<J_+<2M$, replace the even form by
$M X_1^2+(J_+-M)X_2^2$ inside the expected positive part. Indeed, for
fixed odd coordinates the expectation is convex and symmetric in the
eigenvalues and nondecreasing in each. Pad with zeros, increase the
sum to $J_+$ within the cap, and maximise over the resulting polytope.
At an extreme point at most one weight is strictly between zero and $M$.
The $X_i$ are independent standard normals independent of $Y_0,Z_0$.

Consequently it suffices to bound
$$
 C_1'=E\left(2T(1)-k-t^2/6+M X_1^2+(J_+-M)X_2^2
       -2t\sqrt U Y_0-D_oY_0^2-2\sigma Y_0 Z_0\right)_+,\qquad
 C_2'=C_2/2 .
$$
Use limiting coefficients. The kernels are continuous on the closed
frequency square, so the traces, squared norms and scalar products
converge by Riemann sums. One may take $M,J_+$ arbitrarily slightly
above their limiting bounds and pass to the limit by domination.
Reducing $D_o$ and increasing $\sigma$ can only raise the expectation,
the latter by convexity conditional on $Y_0,X_1,X_2$ and symmetry of $Z_0$.

The [rational checker](../sim/homogeneous/check-wide-projection.py)
uses the 16,384 panels above for the spectral integrals, obtaining
$H>0.74233$, $T(1)<0.67685$, $F<1.14$, $U<0.04358$ and $J<0.19435$.
For the extra quantities put $dm=a^2 b(x)^2\,d\omega/\pi$,
$h(x)=-p'(x)/2$, and let $K_o(x,y),K_e(x,y)$ be the two kernels
above with $w_iw_j$ removed. Write $A(x)=\int K_o(x,y)h(y)\,dm(y)$.
Then
$$
 D_o=\frac{\int h A\,dm}{U}>0.3019,\qquad
 \sigma^2\le\frac{\int(A-0.3039h)^2\,dm}{U}<0.03934^2,\qquad
 \iint K_e(x,y)^2\,dm(x)\,dm(y)<0.16674^2 .
$$
The middle inequality tests a fixed scalar in place of the least
squares coefficient $D_o$. Both kernels are nonnegative and increasing
in each variable by the hyperbolic integral representations above.
The checker encloses them on a $1536\times1536$ grid by opposite corners.

For $C_1'$ the checker uses unrounded interval bounds and linear
interpolation on $[-6,6]^4$ at step $1/32$. The integrand is separately
convex after adding $D_oY_0^2$, at a cost of at most $D_o/(4\cdot32^2)$.
Outside the cube use twice one plus twice the sum of the four squares
as a bound, then sum over the four tail events. The result is

| $d$ | Upper bound on $C_1'$ | Upper bound on $C_2'$ | Lower bound on $(d^3/12+H-C_1'-C_2')/d$ |
|---:|---:|---:|---:|
| 2.546 | 0.01351 | 0.00200 | 0.8256 |
| 2.55 | 0.01326 | 0.00194 | 0.8270 |
| 2.56 | 0.01267 | 0.00182 | 0.8304 |

