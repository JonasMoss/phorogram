### Curvature along rays of prices

**Theorem (Paper).** Fix $s\ge0$. Put $t=d^{3/2}$ and follow the
price $\lambda=st$ as $d$ varies. Write $R_s(d)=R(d,st)$ and
$n_s(d),v_s(d)$ for the corresponding noise and bias per length.
For $0<d<D$,
$$
 \frac{R_s(d)}{d^2}>
 \frac{R_s(D)}{D^2}+3\int_d^D\frac{n_s(x)}{x^3}\,dx. \tag{C}
$$
One may take $D=\infty$, replacing the first term on the right by
$1/12$. At zero price $dR'_0(d)<2v_0(d)-n_0(d)$. Every local minimum
along a ray, hence also every global minimum over all parameters,
satisfies $n<2v$, or equivalently $v>R/3$. No human has read this.

**The second difference.** Set $A_s(t)=dP(d,st)$. Then (D) gives
$dR_s(d)=A_s(t)-tA'_s(t)$. In floor-one units the finite maximum
has centred scores $N-t^2 B-2tX-stm$. Keep the winner at slope $t$
as a trial at each of $t\pm h$ on the same Brownian path and
change the price to $s(t\pm h)$ too. Call the sum of its two deficits
$D_h$. The second difference of its own score is exactly $-2h^2B$.
Thus on horizons $L$ in floor units,
$$
 \lim_{L\to\infty} ED_h/L
 = A_s(t+h)+A_s(t-h)-2A_s(t)+2h^2 v_s(d)/d^2.
$$
Here $d^2$ converts unit-floor bias per length to the original units.
We prove below that on compact intervals in $t>0$ the left side is
at least $c h^2$ for some $c>0$ and all sufficiently small $h>0$.
This is a strict lower bound on the gain from adapting the cuts.

Consequently $A_s''+2v_s/d^2\ge c$ in the distributional sense.
Indeed integrate the inequality divided by $h^2$ against a smooth
nonnegative test function supported in the interval's interior and
move the second difference onto that function. Since $A_s$ is $C^1$,
differentiating $dR_s=A_s-tA_s'$ in distributions gives
$$
 (dR_s(d))'\le 3v_s(d)-3c d^2/2 .
$$
Equivalently one can first smooth $A_s$ in $t$ by a nonnegative
mollifier and pass to the limit locally using continuity of $v_s$.
At $s=0$ this holds pointwise by smoothness. In general it means
$R_s'(d)\le (2v_s-n_s)/d-3cd/2$ in distributions. Thus $R_s$
strictly decreases near any point with $2v_s\le n_s$, by continuity
of the right side and of $R_s$. Dividing by $d^2$ and accounting
for its derivative gives (C) by integration. Use $R_s(D)\ge D^2/12$
for the infinite endpoint, keeping strictness on a finite initial
interval.

**A block with two competing cuts.** In disjoint blocks of length 60
subtract the starting ordinate and the deterministic tangent there.
The block data have the law of Brownian motion plus $tq$,
where $q(x)=x^2/2$ in block coordinates. In energy differences for
partitions with the same endpoints, adding an affine function to
the cumulative data has no effect. In particular the slope changes
above amount to adding $\pm hq$ on a block.

Under Wiener law take the two end peak events in the
[strict response proof](#strict-response-to-the-floor-and-the-price),
at floor one. Choose $M$ so large that the same two peak times are
forced global cuts also for $y+u q$, $|u|\le2$, at every price up
to a fixed bound $K$ on $st$ in the compact interval. Indeed the
additional normalised error is at most $3600/M$ on each end interval
after subtracting its starting value. The cone slope is still at
least $1/2-120/M$, so the same strict pinning tests apply.

On $[12,48]$ require $y-y(12)$ to be within $\epsilon=1/100$
in supremum norm of two triangular pulses of heights $J,-J$
centred at $30,30.5$ respectively, each vanishing at distance
$1/10$ and beyond. Denote the joint event by $E$. It has positive
Wiener probability by full support and independent increments for
each finite $J$. For $y\in E$ keep the two peak times fixed.
Let $V(u)$ be the optimal **uncentred** chord score between them
for $y+u q$, keeping price $st$ fixed for the moment. This is
convex in $u$. For sufficiently large $J$ uniformly on $E$,
$V$ has a derivative jump at least $J$ somewhere on $(-1,1)$.

Indeed at most one cut can lie in the pulse supports. At all
$|u|\le1$ cutting at either pulse centre and one unit to either
side, filling the two outer gaps by one bin each, gives score
$2J^2+O_{M,K}(J)$ by the two unit edges. All ordinates outside
the supports are $O_M(1)$ relative to $y(12)$. Hence every optimum
must use a pulse at an ordinate of absolute value at least $J/2$
relative to $y(12)$, and both adjacent bins must have length below
two. Otherwise even the two incident edges contribute at most
$3(J+O_M(1))^2/2$ and the others $O_M(1)$ in total.

For any such optimum its score polynomial in $u$ has derivative
$2\sum_I \mathrm{mid}_I\Delta_I(y+u q)$. The exceptional ordinate
enters with coefficient minus the sum of the two adjacent lengths,
so the derivative has the opposite sign from the pulse and magnitude
at least $J-O_M(1)$ throughout $[-1,1]$. At zero the same partition
has score at most $2(J+2\epsilon)^2+O_M(1)$ since the neighbours
are in the middle interval. At $u=\pm1$ the optimum must choose
the pulse of height $-uJ$. Indeed the wrong sign gives at most
$2(J+2\epsilon)^2-J+O_M(1)$ by the derivative bound. The trial at
the correct centre gives at least
$2J^2+(2-8\epsilon)J-O_{M,K}(1)$ since the right increment of $q$
exceeds the left by one. Compactness at finitely many counts makes
each set of $u$ admitting an optimum using a given closed pulse
support closed. They cover $[-1,1]$ and must intersect in its
interior. The two derivatives there differ by at least $J$,
proving the jump.

**Integrate the gain.** For block data $w$ test that on the two end
intervals the increment paths divided by $M$ are within
$\eta+3600/M$ of the tents and have peaks in the pinning windows
of radius $1/32$ with cone slope at least $1/3$. These tests are
measurable by compactness, and the peaks there are unique.
If successful let $V_w(b)$ denote the optimal chord score on the
segment between those peaks for data $w+bq$ at price $st$,
and set $C=\int_0^{60}x^2\,dx$. Define
$$
 G_h(w)=\big[V_w(h)+V_w(-h)-2V_w(0)-2Ch^2-120s h\big]_+ ,
$$
using zero on failure. These maxima are measurable by compact
optimisation at each feasible count. The actual $D_h$ dominates
the sum of $G_h$ over complete blocks. Indeed within each certified
pair we may reoptimise independently. The old partition has local
second difference of uncentred energy at most $2Ch^2$ by
Cauchy–Schwarz on the increments of $q$. Changing price by $\pm sh$
costs at most $60sh$ each time, since counts are bounded by 60.
The two local gains are nonnegative, giving the positive part bound.

For $w=y+u q$ with $y\in E$, $|u|\le2$, both tests pass and
$V_w(b)=V(u+b)$. The second difference of a convex function at
distance at most $h/2$ from a derivative jump of size $J$ is at
least $hJ/2$, by subtracting a hinge of slope $J$ at that jump.
Choose $J$ also so large that $J/2-120s>2$. For all sufficiently
small $h$, the interval of length $h$ around the jump lies in
$[-2,2]$ and $G_h\ge h$ on it. Therefore
$$
 \int_{-2}^2 G_h(y+u q)\,du\ge h^2 .
$$
Integrate over $E$ under Wiener law and translate by $u q$.
All translated paths lie in a fixed bounded set in supremum norm.
On it the translated Wiener densities are uniformly bounded above,
and the density for $tq$ is bounded below by a positive constant
on the parameter interval, as in the strict response proof.
Consequently the expected block gain is at least a positive
constant times $h^2$, proving the required bound.

