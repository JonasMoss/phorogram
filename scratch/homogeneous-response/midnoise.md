## 7. A lag shorter than every bin

**Theorem (Computer-assisted).** In the unit-slope experiment, at
any fixed price $\lambda\ge0$ the limiting lower mean loss per length
exceeds the entry in the second row for any fixed floor $\delta\ge d$.
We allow an expected score deficit $o(L)$ and require empirical bin
heights.

| $d$ | 1.585 | 1.6 | 1.7 | 1.8 | 1.9 | 2 | 2.1 | 2.2 | 2.3 | 2.4 | 2.5 |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| Risk | 0.5752 | 0.578 | 0.595 | 0.615 | 0.636 | 0.659 | 0.683 | 0.710 | 0.738 | 0.768 | 0.799 |

No human has read this. The key is that on an interval shorter than
the floor the fitted height changes at most once. Thus the mean
square of a moving average of the error is determined by its risk
and a single extra number, the sum of squared jumps per length.
We use two estimates for the latter, one from the Gaussian response
on intervals containing a cut and one from the geometry of long bins.

### Two measurements of the same jumps

Write $g$ for the fitted heights, $e(x)=g(x)-x$, and $R_L=E\|e\|^2/L$.
Continue $e$ periodically and $g(x+L)=g(x)+L$. Include the seam
among the cuts, and let $J_i$ be the jump after bin $i$, so
$\sum_i J_i=L$. Set $M=E\sum_i J_i^2/L$. For lag $u\in[0,d]$
the increment of $g$ is either zero or the unique jump, up to a
null set of starting points. In particular
$$
 L^{-1}E\|g(\cdot+u)-g\|^2=uM,\qquad
 L^{-1}E\|e(\cdot+u)-e\|^2=uM-u^2.
$$
For the centred average $A$ over width $d$ and the forward difference
$D$ at lag $d$, integrating the second identity gives
$$
 L^{-1} E\|Ae\|^2=R_L-dM/6+d^2/12,\qquad
 L^{-1} E\|Dg\|^2=dM.
$$
Here the distance between two uniform points in the averaging interval
has first two moments $d/3,d^2/6$.

Let $\nu$ be the expected length-weighted width law, giving a bin
of width $l$ weight $l/L$ before expectation. Put
$b_l(\omega)=\operatorname{sinc}(\omega l/2)$,
$\langle f\rangle=\pi^{-1}\int_0^\infty f(\omega)\,d\omega$ and
choose
$$
 p=\rho b_d^2+(1-\rho)b_{l_0}^2,\qquad 0<\rho<1,\quad l_0>d .
$$
Take $H$ to be white noise filtered on the circle by $p$, omitting
the constant mode. Set
$$
 \begin{aligned}
 U_l&=\langle b_d^2 p b_l^2\rangle,&
 V_l&=\langle (1-\cos(d\omega))p b_l^2/3\rangle,\\
 U&=\rho U_d+(1-\rho)U_{l_0},&
 V&=\rho V_d+(1-\rho)V_{l_0}.
 \end{aligned}
$$
Then $E\|AH\|^2/L=U+o(1)$, $E\|DH\|^2/L=6V+o(1)$ and the
[response inequality](#theorem) with multipliers $b_d^2p$
and $2(1-\cos(d\omega))p$ respectively gives
$$
 L^{-1}E\langle Ae,AH\rangle\ge\int U_l\,d\nu-o(1),\qquad
 L^{-1}E\langle Dg,DH\rangle\ge6\int V_l\,d\nu-o(1).
$$
Indeed $Dg=De+d$ and $DH$ has mean zero on the circle. Divide
the second multiplier by four before applying the response argument.
The multipliers are square integrable with uniformly bounded sums
of squares per length. The Riemann sums for the trace converge
uniformly over $l\ge d$. On bounded sets of lengths this follows by
continuity on compact frequency intervals and an integrable
$O(\omega^{-2})$ tail. For large $l$ use
$b_l^2\le\min(1,4/(\omega l)^2)$, whose integral and right sum are
$O(1/l)$.

Completing the square against $AH$ yields
$$
 R_L\ge dM/6-d^2/12+\int(2U_l-U)\,d\nu-o(1).
$$
For the lag difference complete the square against $c+kDH$, for
$k>0$. On intervals with no cut the left endpoint contributes
$(c+kDH)^2$ to the remaining square. Such starts occupy a mean
fraction $1-d\int l^{-1} d\nu$. Charge $r^2$ on this set for
$0<r<c$ and pay the shortfall over the whole circle. With $Z$ a
standard normal define
$$
 \begin{aligned}
 C&= E(r^2-(c+k\sqrt{6V} Z)^2)_+,\\
 F_l&=2kV_l-k^2V+\tfrac16\left[r^2(1-d/l)-C-(d-c)^2\right].
 \end{aligned}
$$
By stationarity of the filtered field, convergence of its variance
and $\int Dg=dL$, this gives
$$
 dM/6\ge d^2/6+\int F_l\,d\nu-o(1).
$$

### Jumps next to long bins

For $a\ge d$ and $t>0$ put
$$
 G_l=2a-a^2/l+\frac{(l+d-2a)_+^2}{2l(1+1/(td))}+tl^2/12.
$$
We claim $M+tR_L\ge\int G_l\,d\nu$. To see this, write $l_i$ for
lengths and $w_i$ for the height minus the midpoint. With cyclic
indices,
$$
 J_i=(l_i+l_{i+1})/2+w_{i+1}-w_i.
$$
Test each $J_i^2$ at $a+h_i+h_{i+1}$ using $z^2\ge 2zy-y^2$,
where $h_i=(l_i+d-2a)_+/(2(1+1/(td)))$. Since $0\le h_i\le l_i-d$,
the terms $h_i(l_{i+1}-d)+h_{i+1}(l_i-d)$ pay for $2h_i h_{i+1}$.
Summing leaves
$$
 \sum_i J_i^2\ge 2aL-a^2m+
 2\sum_i [h_i(l_i+d-2a)-h_i^2+(h_{i-1}-h_{i+1})w_i].
$$
Bound the last cross terms below by
$-t\sum_i l_i w_i^2-2\sum_i h_i^2/(td)$ by Young's inequality
and nonnegativity of $h_i$. Substitute the chosen $h_i$ and add
$t\|e\|^2=t\sum_i(l_i w_i^2+l_i^3/12)$ to prove the claim.

### A scalar test on all widths

Combine the lag bound with weight $\beta\in(0,1)$ and the long-bin
bound with weight $1-\beta$. Put $q=(1-\beta)d/6$. The result is
$$
 (1+qt)R_L\ge \int
 [2U_l-U+d^2/12+\beta F_l+q(G_l-d)]\,d\nu-o(1).
$$
The [rational checker](../sim/homogeneous/check-lag.py) verifies
that the integrand uniformly exceeds $(1+qt)$ times the claimed
risk at every $l\ge d$ for the listed parameters. Here are details
of the check.

With $p=b_j^2$ for $j=d,l_0$, set $x=\min(l,j)$, $y=\max(l,j)$,
$h=(d+x-y)_+$. The two integrals are
$$
 \begin{aligned}
 U_l&=1/y-x/(3y^2)-(xd^2/6-d^3/30-h^5/(60d^2))/(xy)^2,\\
 V_l&=(xd^2-d^3/3-h^3/6)/(3(xy)^2).
 \end{aligned}
$$
Indeed $B(u)=\langle b_l^2 b_j^2\cos(u\omega)\rangle$ is the
convolution of the triangular densities $(z-|u|)_+/z^2$ for
$z=x,y$. Direct integration gives $B(0)=1/y-x/(3y^2)$ and
$B'(0)=0$ by symmetry. Differentiating the narrower triangle twice
gives $B''(u)=[-2x+2u+(u+x-y)_+]/(xy)^2$ for $0\le u\le d$.
Average $B$ against the width-$d$ triangular density for $U_l$ and
take $(B(0)-B(d))/3$ for $V_l$. Mix the two choices of $j$ linearly.

For $C$ round $k\sqrt{6V}$ down to a multiple of $10^{-9}$, costing
at most $2r\cdot10^{-9}$ by the Lipschitz constant and $E|Z|<1$.
Integrate on the interval where the payoff is positive, using the
degree 240 upper Taylor polynomial in $z^2/2$ for $e^{-z^2/2}$
and $1/\sqrt{2\pi}<0.398942281$.

Multiply the desired difference by $l^2$. The result is polynomial
of degree at most five between the breakpoints
$d,2d,2a-d,l_0,l_0-d,l_0+d$ in range. On the final unbounded
interval its degree is at most four. Use the reciprocal variable
there and multiply the polynomial at $1/z$ by $z^4$. Its value at
zero is $qt/12>0$. The checker tests positivity by bisecting until
all degree-five Bernstein coefficients are positive, computing them
by Lagrange interpolation at six equidistant nodes. This gives
uniform slack on bounded sets, and the original difference grows
quadratically at infinity.
