# A two-sided comparison for the noise selected by the knots

Paper proof draft. This gives explicit finite expectation tests. They do
not by themselves assert the sign of the excess noise.

## What to measure

In the [unit-slope experiment](homogeneous-gap.md), let $L$ denote the
original horizon and let $N=\sum_I(\Delta W_I)^2/|I|$ on the selected
partition with $m$ bins. Refitting **the same bins** on independent data
has conditional expected noise $m$. This makes $(N-m)/L$ the realised
excess over the conditional fresh-noise mean. It can have either sign
pathwise. Selection of $m$ is still allowed. A separate fixed-count
experiment is needed to isolate selection of locations at a prescribed
count.

At every horizon there is the identity
$$
 \frac{B_{\rm orig}+N}{L}-r_* =
 \frac{N-m}{L}+
 \frac1L\sum_I \frac{(l_I-d_*)^2(l_I+2d_*)}{12},
 \qquad d_*=6^{1/3}, \quad r_*=d_*^2/4.
$$
Indeed $l^3/12+1-r_*l$ factors as shown. The nonnegative width term
splits further into the excess of equal bins at the selected count and
the Jensen gap for variable lengths. With $d=L/m$, these are
$d^2/12+1/d-r_*$ and $\sum (l_I-d)^2(l_I+2d)/(12L)$.
For the full penalised search the [width term has a uniform strict
gap](knot-noise.md#a-uniform-gap-for-independent-refitting) in expectation
asymptotically. A nonnegative liminf of expected excess noise per length
at every parameter pair would therefore suffice for a uniform strict gap.
A negative excess need not imply a win over regular bins.

In fact, with $N_j$ the noise in the equal-width partition of size $j$,
$E\max_{1\le j\le L/\delta}|N_j-j|=O_\delta(\sqrt{L\log L})$.
Each $N_j$ is chi-squared with $j$ degrees of freedom, so for
$|u|\le1/4$ the centred log moment generating function is at most
$2ju^2$. Apply the exponential maximum bound over both signs and all
$j$, and take $u=\sqrt{\log L/L}$. Thus even the **same-data** regular
partition at the random selected count has expected noise $Em+o(L)$.
Replacing $m$ by $N_m$ in the limiting comparison below isolates
the change in noise from moving the knots at that count.

## Secants that remove the bias from the tilt

Rescale the floor $\delta$ to one, put $t=\delta^{3/2}$ and $s=\lambda/t$.
In floor units $B=\sum l^3/12$, $X=\sum\int_I(x-\mathrm{mid}_I)dW$.
The original $B_{\rm orig}$ equals $t^2B$, and $N,m$ are unchanged.
Define
$$
 F=N/t-tB-2X-sm,\qquad
 G_q=F-q(N-m)/t=kN-tB-2X-pm,
 \qquad k=(1-q)/t,\quad p=(\lambda-q)/t .
$$
For $-1\le q\le1$, including prices $p<0$, the unit floor ensures a
finite maximum. On testing the selected partition in $G_q$ one gets
$$
 q(N-m)/t\ \ge\ \max F-\max G_q-e,
$$
where $e$ is the fitting gap in $F$ units. This holds with the same
inequality sign for negative $q$. In particular an upper bound on the
tilted maximum gives a lower bound on excess for positive $q$ and an
upper bound on excess for negative $q$. Shrinking $|q|$ tightens the
exact secant on each side by convexity of the tilted maximum, while
amplifying all numerical errors.

Take $1.6\le t\le2.5$, $0\le\lambda\le1$, $h=1/64$, $K=14$ and $T=128$.
At the target $t=1.58^{3/2}$ the finer $h=1/128$ is also allowed.
Use the lower program $A$ from [§3 of the homogeneous reduction](homogeneous-gap.md),
without changing its price. One may add any feasible Brownian cut
candidates to this lower program. Each whole-block partition is
feasible under concatenation, and replacing the common integral by
the grid trapezoid leaves the expectation unchanged. For any shift $z$ use the sliding upper
program $U_q$ of that section with lengths $1\le l=(j-i)h\le K$ and
edge scores
$$
 e_{ij}(u,v)=h\sum_{r=i}^{j-1}(w_r+w_{r+1})
 -l(u+v)+k(v-u)^2/l-tl^3/12-p .
$$
The program weights these by $T(e_{ij}+zl)/(T-l+h)$ and divides the
optimum by $T$. Use one of the endpoint rules below. Define
$$
 D_q=E[A+z-U_q]-t h^2/12-D_{\rm end}-10^{-7}.
$$
Then, for $Ee=o(L)$ and fixed $q_-<0<q_+$ in the specified range,
$$
 \frac{t^{1/3}D_{q_+}}{q_+}
 \le \liminf_{L\to\infty}E[(N-m)/L]
 \le \limsup_{L\to\infty}E[(N-m)/L]
 \le \frac{t^{1/3}D_{q_-}}{q_-}.
$$
The factor is $t/\delta=t^{1/3}$. No differentiability or uniqueness is
required. To test excess per selected bin instead, one must distinguish
a ratio of expectations from the expectation of a ratio. The same
comparison with $(N-\beta m)$ and $p=(\lambda-\beta q)/t$ tests
$EN/Em$ against $\beta$ when $p\le2$ and the count is of linear order.

### One state per cell

Use the cell minimum as in [the fractional test](fractional-gap.md).
Set $D_{\rm end}$ equal to the minimum of the one-edge bound there
and the [two-edge bound](gap-audit.md), using $k$ above. At $k=0$
use zero. The terms in both proofs only involve the endpoint-dependent
part of the score. These allowances can be too large for small or
negative $q$.

### Two states per cell, no endpoint allowance

There is a way to avoid the tail allowance at a cost of two possible
ordinates per lattice vertex. Here $D_{\rm end}=0$. Allow the cell
minimum and maximum, keeping the same ordinate on both incident edges
at every visited vertex. A dynamic program stores two values per site.
After phase rounding the old ordinates are in the corresponding intervals.
The path score is convex in all ordinates since $k\ge0$. Hence one
of the corners of the product of the intervals is at least as good as
the original ordinates.

**A computable upper coupling.** Exact joint simulation of both extrema
can be avoided. Given the grid values, use a common independent uniform
rank per cell for both extrema. Equivalently, retain the existing sampled
minimum $v_i$ from the lower program and put
$$
 r_i=\exp\{-2(w_i-v_i)(w_{i+1}-v_i)/h\},\qquad
 M_i^*=\frac{w_i+w_{i+1}+
 \sqrt{(w_i-w_{i+1})^2-2h\log(1-r_i)}}2 .
$$
Use $v_i,M_i^*$ as the upper states. The conditional Brownian bridge
reflection formula says $r_i$ is uniform and $M_i^*$ has the required
conditional maximum marginal. These two states do not have the actual
joint distribution. Their dependence **weakly increases** the expected upper
program, which is the required direction.

To prove this, condition on the grid and every other cell. With only
ordinate $x$ available at the remaining cell, let the optimal value be
$V(x)$. This is convex, being a finite maximum of convex functions of
$x$, including paths skipping the site. The two-state optimum is
$\max(V(v_i),V(M_i))$. Inserting $V(w_i)$ into this maximum does not
change it by convexity. On $x\le w_i$, $\max(V(x),V(w_i))$ is
nonincreasing, and on $x\ge w_i$ it is nondecreasing. At each threshold,
the two exceedance events are thus lower and upper tails in the two
respective ranks. The common rank maximises their union probability,
attaining the smaller of one and the sum of their marginal probabilities.
This gives stochastic domination conditional on the grid and other cells.
Iterate using conditional independence of the bridges. This argument only
compares the expectation of the upper program. The lower program can be
coupled with it arbitrarily provided its own marginal law is preserved.

### Rounding, long edges and covering parameter triangles

The independent phase proof still works. No edge collapses, so $p$
can be negative. Jensen applies to the reciprocal term and cubic
rounding costs at most $th^2/12$ per unit length. For long edges,
use true extrema before changing their coupling. Insert the midpoint
cell minimum and keep the two exterior states unchanged. The noise
gain is nonnegative by Cauchy–Schwarz. Each exterior drop relative to
the corresponding grid value is at most the drop to the cell minimum.
The exponential argument in the original reduction, now at cubic
coefficient $t/12$, bounds expected positive excess by
$$
 8\exp\{p/4-(t-1)abl/16+h(a^2+b^2)/16\}
 \le 8\exp\{1/2-l^3/108\}
$$
for $l>K$, where $a+b=l$, $|a-b|\le h$. Indeed $t-1\ge0.6$, $p\le2$,
$ab\ge(l^2-h^2)/4$, and $a^2+b^2\le(l^2+h^2)/2$.
The upper bound holds simultaneously for both choices at each end of
the same edge. Summing over starts and lengths gives at most
$$
 \frac8h\frac{\exp(1/2-K^3/108)}{1-\exp(-3K^2h/108)}
 <10^{-7}.
$$
For $t=1.58^{3/2}>1.98$ and $h=1/128$, the preceding exponent
bound holds with $72$ replacing $108$, by the same inequalities
on $ab$ and $a^2+b^2$. Using $72$ also in the sum gives less than
$8\times10^{-13}$. The coarser exponent $108$ alone would miss the
stated tolerance at this finer mesh.
The same sliding-window argument applies with the states shared between
incident edges. Change the coupling only inside each final upper block.

On a simplex in $(t,s)$ keep $q$ fixed. For $q>0$, $G_q$ is convex
in the parameters on every path because $(1-q)N+qm\ge0$.
Apply the old chord test with the new $D_q$ and target zero to test
positivity. For $q<0$ a sufficient correction to subtract from the
chord lower bound **before division by $q$** is
$$
 |q|\left(\sum_i w_i/t_i-1/t\right)
 \le \frac{|q|}{(\min_i t_i)^3}\sum_{i<j}w_iw_j(t_i-t_j)^2,
 \qquad t=\sum_i w_i t_i .
$$
This follows by applying the chord bound to each path, using count per
unit length at most one, and then Taylor's theorem for the reciprocal.
One may also triangulate in $(t,p)$ for $q<0$, where $G_q$ and $F$
are both convex. Check the mapped boundaries separately in that case.
