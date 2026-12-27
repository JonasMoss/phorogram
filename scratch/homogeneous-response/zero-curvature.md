### What the curvature measures at zero price

**Theorem (Paper).** Let $n,v$ be the limiting noise and bias per
length in (D). In floor-one coordinates let $t=d^{3/2}$ and write
$A(t)=dP(d,\lambda)$, with price fixed. For every positive $d$
and nonnegative $\lambda$,
$$
 A''(t)+2v/d^2>0. \tag{C}
$$
The lower bound is uniform on compact parameter boxes. Consequently
at price zero,
$$
 dR_d < 2v-n,\qquad
 \partial_d(R/d^2)<-3n/d^3.
$$
In particular **every local minimum in the zero-price problem**
satisfies $n<2v$, or equivalently $v>R/3$. The strict inequality in
(C) quantifies, without an explicit constant, a gain from adapting
the cuts when the slope changes. No human has read this.

**The second difference.** In floor-one units the finite maximum
has centred scores $N-t^2B-2tX-\lambda m$. Keep the winner at slope
$t$ as a trial at each of $t\pm h$ on the same Brownian path.
Call the sum of its two deficits $D_h$. The second difference of
its own score is exactly $-2h^2B$. Thus on horizons $L$ in floor units,
$$
 \lim_{L\to\infty} ED_h/L
 =A(t+h)+A(t-h)-2A(t)+2h^2 v/d^2.
$$
Here $d^2$ is the factor converting unit-floor bias per length to
the original units. This already gives nonnegativity in (C).
For strictness we prove $ED_h/L\ge c h^2$ on long horizons, for
all $0<h<\min(1,t)$. By Brownian scaling and (D),
$dR=A-tA'+\lambda d\mu$. Differentiation at price zero therefore
gives $(dR)_d=-3t^2 A''/(2d)<3v$ as claimed.

**A block with two competing cuts.** In disjoint blocks of length 60
subtract the starting ordinate and the deterministic tangent there.
The block data $y$ have the law of Brownian motion plus $tq$,
where $q(x)=x^2/2$ in block coordinates. In energy differences for
partitions with the same endpoints, adding an affine function to
the cumulative data has no effect. In particular the slope changes
above amount to adding $\pm hq$ on a block.

Under Wiener law take the two end peak events in the
[strict response proof](#strict-response-to-the-floor-and-the-price),
at floor one. Choose $M$ so large that the same two peak times are
forced global cuts also for $y+u q$, $|u|\le2$, at every price
in the given compact box. Indeed the additional normalised error
is at most $3600/M$ on each end interval after subtracting its
starting value. The cone slope is still at least $1/2-120/M$,
so the same strict pinning tests apply.

On $[12,48]$ require $y-y(12)$ to be within $\epsilon=1/100$
in supremum norm of two triangular pulses of heights $J,-J$
centred at $30,30.5$ respectively, each vanishing at distance
$1/10$ and beyond. Denote the joint event by $E$. It has positive
Wiener probability by full support and independent increments for
every fixed finite $J$. For $y\in E$ keep the two peak times fixed.
Let $V(u)$ be the optimal **uncentred** penalised chord energy
between them for $y+u q$ at floor one. This is convex in $u$.
For sufficiently large $J$ uniformly on $E$,
$$
 V(1)+V(-1)-2V(0)>8C+1,\qquad C=\int_0^{60} x^2\,dx.
$$

Indeed at most one selected cut can lie in the pulse supports.
At $u=0$, all edges except the two adjacent to such a cut cost
at most $O_M(1)$ in total. Relative to $y(12)$ every ordinate
outside the supports is bounded by $O_M(1)$. If either adjacent
edge has length at least two, the two contribute at most
$3(J+O_M(1))^2/2$. Otherwise the neighbours are in the middle
interval and the contribution is at most $2(J+2\epsilon)^2$.
Thus $V(0)\le2J^2+8\epsilon J+O_M(1)$ for large $J$.
For $u=\pm1$ cut at the centre of the pulse of height $-uJ$ and
one unit to either side, filling the two outer gaps by one bin
each. On the two unit edges, ignoring the errors of size at most
$2\epsilon$ in each increment, the energy is
$2J^2+2J+O(1)$, since the right increment of $q$ exceeds the
left by one. Hence $V(u)\ge 2J^2+(2-8\epsilon)J-O_{M,K}(1)$,
where $K$ bounds the price. This proves the display.

**Integrate the gain.** For block data $w$ let $G_h(w)$ be the
maximum over pairs of common forced end peaks supplied by the
above tests of the positive part of
$$
  V_w(h)+V_w(-h)-2V_w(0)-2Ch^2,
$$
with zero if the tests fail. Here $V_w$ is the same local optimum
for data $w+u q$ at the certified endpoints. One can simply test
that the increments of $w$ on the two end intervals, divided by
$M$, lie within $\eta+3600/M$ of the tents and have peaks in
the smaller pinning windows with cone slope at least $1/3$.
The peaks there are unique. These tests are measurable by continuity
and compactness, and the local maxima by compact optimisation at
each feasible count. For $w=y+u q$ with $y\in E$, $|u|\le2$, both
tests pass and $V_w(v')=V(u+v')$.

The actual $D_h$ dominates the sum of $G_h$ over complete blocks.
Indeed within each certified pair we may reoptimise independently.
The old partition has local second difference of uncentred energy
at most $2Ch^2$ by Cauchy–Schwarz on the increments of $q$.
The sum of the two local gains is nonnegative, giving also the
positive part bound.

For a convex function the second difference with step $h$ is the
integral of $(h-|x-u|)_+$ against its second derivative measure
at $x$. Thus for each $y\in E$ and $h<1$,
$$
 \int_{-2}^2 G_h(y+u q)\,du
 \ge h^2[V(1)+V(-1)-2V(0)-8C]\ge h^2 ,
$$
since the integrated triangular kernel equals $h^2$ on $[-1,1]$.
Integrate over $E$ under Wiener law and change variables by $u q$.
All translated paths lie in a fixed bounded set in supremum norm.
On it the translated Wiener densities are uniformly bounded above,
and the density for $tq$ is bounded below by a positive constant
on the parameter box, as in the strict response proof.
Consequently the expected block gain is at least a positive
constant times $h^2$, proving (C).

### Propagation to smaller floors

**Corollary (Paper).** At zero price and $D>d>0$,
$$
 \frac{R(d,0)}{d^2}>
 \frac{R(D,0)}{D^2}+3\int_d^D\frac{n(x,0)}{x^3}\,dx .
$$
There is also a strict version with $D=\infty$ and the first term
on the right replaced by $1/12$. No human has read this.

Integrate the differential inequality. For the infinite endpoint,
$R(D,0)\ge D^2/12$ by the width floor, and $R(D,0)/D^2$ is
decreasing. First apply the strict inequality to a finite initial
interval, then let the endpoint tend to infinity over the remainder.

