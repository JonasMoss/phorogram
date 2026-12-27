### The cost of projecting the convex minorant

**Lemma (Paper).** Fix a floor $d>0$ and a slope step $h>0$.
Write $w(z)=z(d-z)_+$ and
$$
 g(x,z)=\frac{h}{\sqrt{2\pi z}}
 \exp\left[-\sqrt{\pi/8}\sqrt z(z-h)-z(z-h)^2/24-zh^2/12
             -z(x+(z-h)/2)^2/2\right].
$$
For $r\ge0$ define the measures
$$
 \begin{aligned}
 F_x(du)&=j(-x-h)\delta_0(du)+g(-x,u)j(u-h-x)\,du,\\
 G_{x,r}(dv)&=g(x-r,v)j(v-h+x-2r)\,dv,\\
 C_r(d)&=\tfrac12\int_{\mathbb R}\iint
       (w(v)-w(u))_+\,F_x(du)G_{x,r}(dv)\,dx ,
 \end{aligned}
$$
where the densities are on the positive half-line. For $m\ge1$ and
$\rho>0$, the costs in the height lemma satisfy
$$
 \liminf_{L\to\infty} E A_L/L\ge C_0(d),\qquad
 \liminf_{L\to\infty} E V_L/L\ge
 \frac{2\rho}{d}\sum_{i=1}^m C_{i\rho}(d).
$$
An independent AI agent checked the proof and arithmetic. No human has read this.

**Charging the contacts.** The key is to charge the full cost of a
pair when the preceding pair has zero cost. In general we charge only
the increase over the preceding cost. Indeed for $a,b,c,e\ge0$
with $a+b\ge c$,
$$
 (c-e)_+\le (a-e)_++\min(b,c).
$$
If $b\ge c$ this is immediate, and otherwise use $c\le a+b$.

Fix $r\ge0$ and write $H_0=h+r$. A slope $s$ is eligible if
$T_s=T_{s+r}\in[0,L]$. Set $X_s=K(T_s)$ on eligible slopes and
zero elsewhere. Set $Y_s=w(T_{s+H_0}-T_s)$ if $s,s+H_0$ are both
eligible and zero otherwise. The pair inequality gives
$X_s+X_{s+H_0}\ge Y_s$. Apply the preceding inequality with
$c=Y_s$, $e=Y_{s-H_0}$ and integrate over $s$. Translating the
minimum term yields
$$
 \int X_s\,ds\ge\int (Y_s-Y_{s-H_0})_+\,ds .
$$
Whenever $s$ and $s+H_0$ are eligible, the preceding cost is at most
$w(T_s-T_{s-h})$, with equality if $s-H_0$ is eligible. Thus the
right side pays $(w(v)-w(u))_+$ with
$u=T_s-T_{s-h}$ and $v=T_{s+H_0}-T_s$.

At $r=0$ the left side is $A_L$. For the projection use instead
$X_s=dK(T_s)/l(T_s)$ on eligible slopes, with $l$ the containing
bin length and zero ratio at cuts. The same pair inequality holds.
Indeed for $z\le d$ in a common bin of length $l$ use
$K(x)+K(y)\ge z(l-z)$ and $l\ge d$. In separate bins use
$p(1-p/l)\ge p(1-p/d)$ for each distance $p$ to the intervening
cut and sum.

On a bin $[a,b]$ of length $l$, expanding the variance of $S'$
in terms of its increments gives the double integral against
$\nu(dx)\nu(dy)$ of
$(\min(x,y)-a)(b-\max(x,y))/l$ within that bin. Indeed this is
$l$ times the covariance of the two step functions jumping at
$x,y$ under the uniform law on the bin. Keeping the diagonal yields
$$
 V_L\ge\int \frac{K(x)}{l(x)}\nu(\{x\})\,d\nu(x).
$$
For a plateau of $s\mapsto T_s$ of length $a_0$, the diagonal
contribution is its ratio times $a_0^2$. Each $r=i\rho$ counts
a length $(a_0-i\rho)_+$ in the integral of $X_s$ for that plateau.
Since $2\rho\sum_{i=1}^m(a_0-i\rho)_+\le a_0^2$ by right rectangles,
we can sum the bounds with factor $2\rho/d$.

**Three contacts.** By translation, at $s=0$ the relevant event is
$$
 T_{-h}=x-u\ \le\ T_0=T_r=x\ <\ T_{r+h}=T_{2r+h}=x+v.
$$
On it the joint measure in $x,u,v$ dominates
$\tfrac12\,dx\,F_x(du)G_{x,r}(dv)$. Here are details extending
the two-cell calculation for (6). For $u,v>0$ take three disjoint
shrinking cells at $x-u,x,x+v$. End the left cell at $x-u$
and start the right cell at $x+v$, so the exterior outward
drifts are at least their limiting values. Use this convention
also for $u=0$. Fit the supporting lines of slopes
$-h,0,r,r+h,2r+h$ in their prescribed cells. On the first gap
require the first two lines to cross there and the path to stay
above both. On the second gap do the same for the lines of slopes
$r,r+h$. Within each contact cell its own lines lie above the
lines from the other cells. Indeed lines touching in the same
cell are ordered by slope to its right and in the reverse order
to its left. Thus these requirements and the outer survival
conditions suffice.

Condition on the three cell increments. The two crossing calculations
and exterior survivals use independent increments. Each gap of length
$z$ contributes the lower bound $2g(y,z)$ times the two facing
clearances in the limit, where $y$ is the location of the left
contact minus its supporting slope for that gap. This is exactly
the killed bridge and Jensen calculation of (6), including the
Jacobian $h$. For the right gap $y=x-r$, and for the left gap
$y=x-u+h$, giving $g(-x,u)$ by reflection. The exterior survival
coefficients are $j(u-h-x)$ and $j(v-h+x-2r)$. At each cell
the product of the two clearances divided by the cell length
has limiting mean $1/2$ under the coupling in (6), even if the
two slopes differ, since both deterministic drifts vanish on
the rescaled cell. This gives the factor $2^2/2^3=1/2$.
For $u=0$ combine the first two cells and use the outer left
slope $-h$, giving $j(-x-h)$ and the same net factor $2/2^2$.

As in (6), integrate against continuous nonnegative test functions
compactly supported on ordered distinct cell positions. Each
prescribed coincidence follows in the limit because two distinct
minimisers eventually cannot belong to the same cell. The change
from ordered positions to $x,u,v$ has absolute Jacobian one, and
likewise to $x,v$ for the atom. Bounded convergence on the event
side and Fatou on the density side give the asserted domination.
When integrating in $s$ the two eligible contacts must be in
$[0,L]$, which gives the factor $(L-v)_+$ by translation. Divide
by $L$ and take the limit to obtain $C_r(d)$.

**Numerical details.** The [checker](../sim/homogeneous/check-isotonic.py)
uses $h=3/4$, $\rho=1/32$ and $m=32$. Use full cells of side
$1/128$ in $-3\le x\le3$, $0<u\le5$, $0<v\le d$, together with
the atom at zero. Bound each $j$ at the lower argument on its cell
and the exponential as for (6), using the several-tangent survival
calculation above. Integrate $z^{-1/2}$ exactly up to outward
rounding of the two square roots. For $w(v)$ use the smaller
endpoint value, and for $w(u)$ use the larger endpoint value or
$d^2/4$ if the cell contains $d/2$. Round those costs down and up
respectively at scale $10^{12}$, all other positive factors down
at scale $10^{18}$ or finer. For each $x$ cell and lower cost
$t$ for $w(v)$, sum $(t-w(u))_+$ by accumulating the mass and
weighted mass of all left cells with upper cost below $t$.
