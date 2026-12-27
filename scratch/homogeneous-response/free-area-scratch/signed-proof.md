### Choosing the sign after observing the bridge

**Computer-assisted.** In the setting of §10, the following tests give
the additional low-price rectangles in §7. An independent AI agent
refereed the proof and checked the arithmetic. No human has read this.
The [signed bridge checker](../sim/homogeneous/check-signed-bridge.py)
uses rational arithmetic and the bounds from §§8 and 10.

| $d$ | Top price $p$ | $\alpha$ | Start floor | Stretch $u$ | Risk lower bound |
|---:|---:|---:|---:|---:|---:|
| 1.02 | 0.30 | 2.046 | 0.95 | 1.058 | 0.83 |
| 1.05 | 0.14 | 2.190 | 1.02 | 1.027 | 0.83 |
| 1.08 | 0.01 | 2.3136 | 1.05 | 1.002 | 0.83 |
| 1.09 | 0 | 2.331 | 1.08 | 1 | 0.8257 |

In (8) allow the cut to depend on the **whole** bridge. Write
$D(v,x)$ for the reward including the expected continuation and
subtracting $y^2/2$, with $U=v$, $X_0=x$ and all other parameters
fixed. The checker keeps the common price outside the lower polynomials.
The continuation uses $V(q)=q^2/2+P(q)$ as in §10. For the
centred bridge $B$ the value is now
$$
 Z=\max_{0\le v\le1}D(v,vz+B(v)).
$$
This is convex in $z$ for each bridge, so the same contraction in $z$
works. A measurable maximiser exists since the function of $v$
is continuous (take the leftmost maximiser by comparing suprema on
initial intervals). The next window still starts at a stopping time.

**Decoupling the signs.** For each $s=\pm1$ put
$$
 D_s(v,x)=\inf_{h\ge0}D(v,x+sh),\qquad
 Z_s(B)=\max\{D(0,0),D(1,z),\sup_v D_s(v,vz+B(v))\}.
$$
The infimum is continuous in $(v,x)$ by continuity and local uniform
coercivity. The two $Z_s$ are monotone in opposite directions in
the bridge and both are at most $Z$. A bridge is associated. Indeed
its values at any finite set of interior times have the law of
$(1-v)W(v/(1-v))$, increasing functions of independent increments.
Association of increasing functions of independent variables follows
by conditioning one coordinate at a time, using the covariance
identity with an independent copy in one dimension. Take an increasing
sequence of finite grids with dense union. Applying the inequality to
oppositely monotone events and passing to the limit gives
$$
 P(Z\le a)\le P(Z_+\le a,Z_-\le a)
 \le P(Z_+\le a)P(Z_-\le a).
$$
Thus we may lower bound $EZ$ by the expected maximum of the two
directional values on **independent** bridges. These independent
copies are used only for the bound. The fit still uses one path.

**Conditioning on the time.** For each sign choose a tilt $b$ and
use its extremum $(M,U)$ as in §10. In addition to a cell for
$c=2M-b$, condition on a binomial draw with four trials and success
probability $U$, independent given $U$. The extra information
sharpens the bounds on the conditional moments. Here is a recursion
for all the required integrals.

Put $a=M$, $r=M-b$ so $a+r=c$. For $k=\sqrt{2q}$ write
$(-\partial_q)^i e^{-ak}=e^{-ak}P_i(a,k^{-1})$. The polynomials
start at one and a monomial $k^{-m}$ in $P_i$ contributes
$ak^{-m-1}+mk^{-m-2}$ to $P_{i+1}$. By the hitting-time convolution
in §10, to obtain the unnormalised density in $c$ weighted by
$U^i(1-U)^j$ expand $P_i(a,k^{-1})P_j(r,k^{-1})$ and replace each
$k^{-m}$ by
$$
 I_0(c)=ce(c),\qquad I_1(c)=e(c),\qquad I_2(c)=J(c),\qquad
 I_m(c)=(I_{m-2}(c)-c I_{m-1}(c))/(m-2)\quad(m\ge3).
$$
Indeed the inverse Laplace transforms of $k^{-m}e^{-ck}$ at time one,
multiplied by $\sqrt{2\pi}$, start with the hitting-time density for
$m=0$. Integrating from $c$ to infinity raises $m$ by one, giving
the formulas by integration by parts. The density is normalised by
$e(b)$. For the cell with binomial draw $i$, take $j=4-i$, multiply
by $\binom4i$ and raise the exponent of $U$ for time moments. Expand
$a=(c+b)/2$, $r=(c-b)/2$. Integrals of $c^h I_m(c)$ from $x$ to
infinity equal $x^h I_{m+1}(x)$ plus $h$ times the corresponding
integral for $(h-1,m+1)$.

**Checking the direction.** Use the conditional notations $x=EX_0$,
$p_0=EU$, $h=1+p_0$, $k=(y+x)/h$ and $\sigma$ from §10. Evaluate the
quadratic part of the continuation with the original normal $G$ and
contract $G$ only for the piecewise linear part. Support the
piecewise linear $P$ at $z-x+\sigma G$ for each contracted normal
atom $G$. Write $\beta$ for the average supporting slope. This
gives a pointwise lower bound for the continuation, with linear
coefficient $-\beta$ in $X_0$ in addition to the quadratic part.
Its expectation gives at least $E_G P(z-x+\sigma G)$ for the
piecewise linear part. Indeed the linear terms in $X_0-x$ average
to zero, and $E\sqrt U\ge\sigma$ while the mean of the supporting
slope times $G$ is nonnegative by monotonicity.

Before taking expectations, minorise the fitted square at $H=1+U$
by
$$
 (y+X_0)^2/H\ge
 2k(y+X_0)-k^2H+(y+X_0-kH)^2/2.
$$
This gives the same quadratic lower bound in $y$ as §10. To apply it
to $D_s$ it suffices that the convex minorising expression have
derivative of sign $s$ in $X_0$ at the candidate. Substituting
$X_0=sM+(z-sb)U$ gives an affine function of $U$ after multiplying
the derivative by $s$. If $m_0$ is the cell's lower endpoint for
$M$, the two sufficient endpoint tests are
$$
 2m_0+s(k+y-z-t-\beta)\ge0,\qquad
 2m_0+s(y+z-2t-\beta)-2b\ge0 .
$$
Both tests must hold on the whole segment of states. Otherwise the
checker uses a deterministic endpoint for this cell.

**Exact check.** The vectors in the checker give $P$ in millionths
on the grid of §10. Their convexity and slope bounds are checked.
The normal cells have width $1/4$ for the first three rows and
$1/6$ for the last. The $c$ cells have width $1/6$ beginning at
$|b|$. Use 23 cells and thin each retained cell to its lower
probability by independent randomisation. On all unused mass choose
a deterministic endpoint. The supporting points for $P$ use the
rounded lower $\sigma$ and rounded locations, paying 20 times the
location error as in §10. The rounded locations are still ordered
in $G$. The bounds on $\beta$ use the slopes at those very points.

For each segment of $y$ and atom of $z$, test both endpoints and
each tilt separately for each sign at the segment midpoint. For
each sign retain the tilt with the largest estimated gain over
the preferred endpoint. For every pair of independent cell draws,
including the unused masses, keep the larger lower polynomial at the
midpoint and use it on the whole segment. Conditional expectations
justify this choice since independent bridges were used in the
bound. The checker sums these polynomials with the product masses
by sorting their midpoint values. Finally subtract $P(y)$ and the
price, and minimise the resulting quadratic exactly on each segment
including both infinite extensions. Every minimum is positive.

Use the same score-to-risk test as §10 with the risk in the table
and saving $\mathcal D_{0.8}$ at the start floor divided by $u^2$,
bounded below as in §8. Each row covers its indicated range from
the start floor up to $d$. Smaller floors follow from preceding rows
and the $0.95$ row in §10.
