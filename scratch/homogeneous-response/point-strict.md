### Strict response to the floor and the price

**Theorem (Paper).** For the limiting centred score per length
$P(d,\lambda)$ and bin count per length $\mu=-P_\lambda$,
$$
 -d P_d(d,\lambda)>0
 \quad(d>0,\ \lambda\ge0).
$$
The lower bound is uniform on compact parameter sets. For each $d$,
$\mu(d,\lambda)$ is strictly decreasing in $\lambda$. On any compact
rectangle in $d>0,\lambda>0$ there is a $c>0$ such that
$$
 \mu(d,\lambda)-\mu(d,\lambda+h)\ge ch
$$
whenever both prices lie in that rectangle and $h>0$.
No human has read this.

In particular the score identity gives the pointwise test
$P+3\lambda\mu\ge 3r_*\implies R>r_*$. Strictness of the floor
derivative by itself gives no numerical lower bound of the size needed
when the test fails.

**Two cuts common to all the comparisons.**
Fix a compact floor range in $(0,\infty)$ and a price bound $K$.
Use blocks of physical length $60s$. Subtract the tangent of the
deterministic drift at the start and the starting ordinate, use $s$
as unit of time and divide the ordinates by $\sqrt s$. Score
differences between partitions with the same endpoints are unchanged.
The resulting observation $y$ on $[0,60]$ has Wiener law translated
by $s^{3/2}x^2/2$. For $s$ in a compact subinterval of $(0,\infty)$,
its density relative to Wiener law is bounded below by a positive
constant on each sup-norm ball. This follows from the Cameron–Martin
formula since $\int_0^{60} x\,dy=60y(60)-\int_0^{60}y$.

Set $\alpha=10^{-6}$, $\eta=10^{-12}$. Put tents
$(3/2-|x-z|)_+$ at $z=6,54$ on the two end intervals of length 12.
There is a positive Wiener probability event on each such interval
where the increment path divided by $M$ is within $\eta$ of the
tent, with a peak $\tau_z$ within $1/16$ of $z$ dominating the other
values in that window by $|x-\tau_z|/2$. Here $M$ may be taken
arbitrarily large by
[`brownian_peak`](../lean/Penalised/BrownianPeak.lean).
In particular $|\tau_z-z|\le2\eta$.

Both peak times are forced cuts for every rescaled floor
$u\in[1-\alpha,1+\alpha]$ and price at most $K$. Indeed in coordinates
$x=z+uv$ the normalised tent differs from $(3/2-|v|)_+$ by at most
$5\alpha+\eta$ including the path error on $|v|\le5$.
The price in these coordinates for heights of the cumulative path
divided by $M$ is $u\lambda/M^2$. Take $M$ so large that
$112(5\alpha+\eta)+6(1+\alpha)K/M^2<1/64$.
The [three-knot and pinning argument](#why-the-local-law-is-unique)
applies with radius $1/32$, since the cone has slope $u/2>1/3$
throughout this smaller window. These conclusions hold for arbitrary
data outside the two end intervals. Write $V(y,u,\lambda)$ for the
maximum penalised chord energy between the two forced cuts.

**Averaging changes of scale.**
In $[12,48]$ put a third tent $(1-|x-30|)_+$ and require its
increment path divided by $M$ to be within $\eta$ of that tent.
Together with the two peak events this has positive Wiener probability
by independent increments and full support. Uniformly on this
event and for $0\le\lambda\le K$,
$$
 V(y,1,\lambda)-V(y,1+\alpha/2,\lambda)\ge M^2\alpha/16. \tag{1}
$$
Here are the details. Let $p$ be the sum of the three tents. Then
$\|y/M-p\|_\infty\le3\eta$. For either floor there are at most 49
bins between the peaks. Since $p$ is 1-Lipschitz, each chord energy
changes by at most $12\eta+36\eta^2$ when replacing $p$ by $y/M$.
On $p$ the loss of unpenalised energy relative to $\int (p')^2$
between the peaks is exactly the squared error of averaging $p'$
over the bins. At floor one cut at $7.5,29,30,31,52.5$.
The error is at most $16\eta$ by testing the intended slopes,
wrong only on the two peak displacements. At the higher floor at
least one of $29,30$ has no cut within $\alpha/5$. On this
neighbourhood alone the squared error is at least $\alpha/10$
by the unit change of slope. This proves (1) on taking
$6K/M^2<\alpha/100$.

Take $0<h<\alpha/4$. For each $u$ in
$[1-\alpha,1+\alpha/2]$ tile the horizon with complete blocks at
$s=d/u$, ignoring the remainder. In the fit at floor $(1+h)d$,
replace the segment between the two peaks on every successful block
by the local optimum at floor $d$. All changes can be made together.
The normalised gain on a successful block is
$V(y,u,\lambda)-V(y,(1+h)u,\lambda)\ge0$, in the same score units
as the original fit. Divide by physical length and take expectations
and the long-horizon limit. The resulting lower bound on
$P(d,\lambda)-P((1+h)d,\lambda)$ is at least a fixed positive
constant times the Wiener integral of this gain on the event, using
the density bound above and the block density $1/(60s)$.
Now integrate in $du/u$. For each path the integral of the
difference telescopes to the first and last log intervals of length
$\log(1+h)$. On the first, $u\le1$, and on the last,
$u\ge1+\alpha/2$. Monotonicity in the floor and (1) give at least
$M^2\alpha\log(1+h)/16$. Thus $-dP_d$ has a strictly positive
uniform lower bound. No pathwise derivative in the floor is used.

**Averaging changes of amplitude.**
Take $s=d$, so $u=1$, and fix $0<\lambda_0<K$. Keep the two peak
events but require the increment path on $[12,48]$ to have
supremum norm below $b$, where $0<b<1$ and $8b^2<\lambda_0$.
Call the joint event $E$. On $E$ every optimum between the peaks
at prices in $[\lambda_0,K]$ has at most 17 bins. In fact three
cuts in $[12,48]$ would allow merging two adjacent bins at energy
cost at most $8b^2$. Each outer portion has length less than 7,
so has at most seven cuts even counting the forced endpoint.

Let $q$ be zero off $[13,47]$, piecewise linear with values
alternating between zero and one on the integers there, starting
at zero. For $y_a=y+aq$, $0\le a\le A$, the forced cuts stay fixed.
At sufficiently large fixed $A$ every optimum on $y_A$ at these
prices uses more than 17 bins. Indeed cutting at all integers
$13,\ldots,47$ is feasible and attains $\int(q')^2$ on $q$.
With at most 17 bins at least one of the interior kinks has no cut
within $1/4$, losing at least $1/2$ of this energy. After division
by $A^2$ all objective values converge uniformly to those for $q$
since $y$ is uniformly bounded on $E$, bins have length at least
one, counts are bounded and $K$ is fixed.

For each feasible count $j$, let $F_j(a)$ denote the best unpenalised
energy between the peaks. These functions have a common finite
Lipschitz constant $C>0$ on $[0,A]$, uniformly over $E$, by the
same bounds. The threshold
$$
 H(a)=\max_{j>17}\min_{i\le17}
 \frac{F_j(a)-F_i(a)}{j-i}
$$
over feasible counts is $2C$-Lipschitz. Above this price every
optimum has at most 17 bins and below it every optimum has more.
Since $H(0)<\lambda_0$ and $H(A)>K$, for
$\lambda_0\le\lambda<\lambda+h\le K$ the set of amplitudes
with $\lambda<H(a)<\lambda+h$ has length at least $h/(2C)$
by continuity and the Lipschitz bound.

The Wiener probability that the two peak events occur and the
threshold at the observed path lies in this price interval is
therefore at least a constant times $h$. Indeed integrate the last
length bound over $E$, exchange integrals, and translate by $aq$.
The translated Wiener densities are uniformly bounded above on
the bounded set of resulting paths since $q'$ is a finite step
function and $a\le A$. The observation law also has a uniform
positive lower density there. All tests are measurable by compact
maximisation at fixed count and uniqueness of each peak in its
window.

Finally split both global fits at every pair of such forced peaks.
On every segment the count is nonincreasing with the price by
adding the two optimality inequalities. On each marked segment it
drops by at least one. Taking expected counts per length and
passing to the limit gives the stated lower bound. Monotonicity
then extends strict decrease to comparisons starting at zero.
