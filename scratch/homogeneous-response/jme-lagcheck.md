For $E(r^2-Z^2)_+$ round $k\sqrt{6V}$ down to a multiple of
$10^{-9}$, costing at most $2r\cdot10^{-9}$ by the Lipschitz
constant and the first absolute moment of a standard normal.
Integrate on the interval where the payoff is positive, using the
degree 240 upper Taylor polynomial in $z^2/2$ for $e^{-z^2/2}$
and $1/\sqrt{2\pi}<0.398942281$. For the gap term round
$\sigma=\sqrt{6V}$ up, which increases the expected squared
shortfall. With $x=y/\sigma$ it equals
$$
 (\sigma^2+y^2)\left(\tfrac12-\int_0^x\varphi(t)\,dt\right)
 -y\sigma\varphi(x)
$$
for the standard normal density $\varphi$. Use its lower bound
from the degree 49 Taylor polynomial in $t^2/2$ and
$1/\sqrt{2\pi}>0.3989422$.

To compute $E Y$, let $C(u)$ be the covariance of $Z$ at lag $u$.
Set $P(u)=\langle p^2\cos(u\omega)\rangle$, so
$C(u)=k^2(2P(u)-P(u-d)-P(u+d))$. For each term in $p^2$ use
$$
 \langle b_i^2 b_j^2\cos(u\omega)\rangle
 =\sum_{m,n=-1}^1 e_m e_n\frac{(u+mi+nj)_+^3}{6i^2j^2},
 \qquad (e_{-1},e_0,e_1)=(1,-2,1),
$$
by convolving the two triangular densities, or taking four
derivatives and using vanishing at $-\infty$. The half-sum and
half-difference of the two variables $Z(x)-Z(x\pm s)$ are
independent centred normals by reflection, with respective variances
$$
 a_1^2=(3C(0)+C(2s)-4C(s))/2,\qquad
 a_2^2=(C(0)-C(2s))/2 .
$$
In polar coordinates for two independent standard normals the
squared radius divided by two is exponential of mean one.
Reflect to the first quadrant, split at $\pi/4$ and use the
tangent $t$ of the angle from the nearer axis. Integrating the
capped payoff over the radius gives
$$
 E Y=\frac2\pi\sum_{(i,j)=(1,2),(2,1)}
 \int_0^1 q_{ij}(1-e^{-B/q_{ij}})\frac{dt}{1+t^2},
 \qquad q_{ij}=\frac{(a_i-a_jt)^2}{2(1+t^2)}.
$$
Use zero at $q_{ij}=0$. Since the payoff increases with $q_{ij}$,
take lower bounds on each of 256 equal cells using the endpoints
and enclosing the standard deviations to $10^{-9}$. Use the
reciprocal of the degree 12 Taylor sum for $e^{B/q_{ij}}$ as an
upper bound on $e^{-B/q_{ij}}$, round the contributions down to
multiples of $10^{-9}$ and use $\pi<3.141593$.

Multiply the desired difference by $l^2(1+h(l-d)^2/(5d^2))$.
The result is polynomial of degree at most seven between the
breakpoints $d,2d,2a-d,l_0,l_0-d,l_0+d$ in range. On the final
unbounded interval its degree is at most six. Use the reciprocal
variable there and multiply the polynomial at $1/z$ by $z^6$.
Its value at zero is $qth/(60d^2)>0$. The checker tests positivity
by bisecting until all degree-seven Bernstein coefficients are
positive, computing them by Lagrange interpolation at eight
equidistant nodes. This gives uniform slack on bounded sets,
and the original difference grows quadratically at infinity.

