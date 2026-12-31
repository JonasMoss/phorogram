# A two-sided comparison for the noise selected by the knots

For a fit that selects the count and all locations, we can prove
[positive excess noise](#positive-excess-at-the-penalised-count)
over a range of floors and prices, including
[every fixed price at sufficiently small floors](#every-fixed-price-at-sufficiently-small-floors).
The sign at general tuning remains open. A separate
[many-cut theorem](#many-movable-knots-near-the-largest-count)
handles prescribed counts near the largest feasible one with positive
slack and all locations free. At each fixed count there is an
[exact first-order formula](#exact-leading-term-at-each-fixed-count).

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
A negative excess need not imply a win over regular bins, as the
[seven-step mesh](knot-stein.md#negative-excess-with-every-cut-on-a-regular-mesh)
illustrates.
The [width variation bound](homogeneous-gap.md#how-unequal-the-widths-must-be)
gives a necessary magnitude for that deficit in any counterexample.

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

## Many movable knots near the largest count

**Paper.** An independent AI agent refereed the theorem and corollary.
No human has read this. For the straight line, optimising all
cut locations at a prescribed count $m\ge2$ gives **strictly positive excess
noise per bin** when the mean width exceeds the floor by a sufficiently
small fixed fraction. The total spare length may grow linearly with the
horizon. The proof compares the full search with the same search after
removing the noise squares. The first search can use both signs of a
noisy jump between neighbouring bins.

### Statement

Fix $t=\delta^{3/2}>0$ and work in floor-one coordinates. Write
$D=L/\delta=m(1+\epsilon)$, with $\epsilon>0$. Let the cuts be
$$
 a_i=i+s_i,\qquad 0=s_0\le s_1\le\cdots\le s_m=m\epsilon,
 \qquad l_i=1+\ell_i,\quad \ell_i=s_i-s_{i-1}.
$$
This parametrises **all** feasible partitions at count $m$. Multiply
the scores $F,G_1$ above by $t$ and remove the common price to get
$$
 A=N-t^2B-2tX,\qquad C=m-t^2 B-2tX.
$$
Here $W$ is standard Brownian motion in floor units. For any measurable
choice of feasible cuts write $e=\max A-A$ for its deficit at this
count. Then
$$
 N-m\ge\max A-\max C-e. \tag{1}
$$

For independent standard Brownian motions $W_i$ define
$$
 H_k=E\sup_{0\le u_1\le\cdots\le u_k\le1}\sum_{i=1}^k W_i(u_i),
 \qquad h_k=H_k/\sqrt k .
$$
**Theorem.** For $m\ge2$ and $0<\epsilon<1$ set
$$
 q=\lceil(m-1)\epsilon\rceil,\qquad k=\lceil(m-1)/q\rceil,\qquad
 S_{m,\epsilon}=\sqrt{m(m-1)\epsilon}\,h_k .
$$
Then, with $Z$ standard normal,
$$
 \liminf_{\epsilon\downarrow0}\ \inf_{m\ge2}
 \frac{E[\max A-\max C]}{S_{m,\epsilon}}
 \ \ge\ 2\big(E|t+\sqrt2 Z|-t\big)>0. \tag{2}
$$
Consequently there are $c_t,\epsilon_0(t)>0$ such that for **every**
$m\ge2$ and $0<\epsilon\le\epsilon_0(t)$,
$$
 \frac{E(N-m)}m\ \ge\
 c_t\sqrt\epsilon\,\big[\log(2+\min(m,1/\epsilon))\big]^{3/4}
 -\frac{Ee}{m}.
$$
This follows from (1), the lower bound in (3) below, $H_1>0$ and
$k\asymp\min(m,1/\epsilon)$. At exactly zero slack there is only one
partition and the mean excess vanishes.

The [simultaneous version](#choosing-the-count-from-the-data) below
allows a data-dependent count in a fixed band of small positive
$\epsilon$. We have no numerical threshold for the band or proof that
an unrestricted penalised optimum lies in it. Indeed, the
[spare length bound](knot-noise.md#unequal-widths-and-spare-length)
keeps that optimum away from zero slack at a fixed floor.

**Proof idea.** Each cut can move to the right of its integer position,
but the shifts must stay ordered. For $C$, a Gaussian comparison bounds
the reward for such moves by the reward for moving along independent
Brownian paths with coefficient $2t$. For $A$, restrict the search to
short enough blocks that each cut has its own disjoint strip of noise.
The increments in the fixed interior parts of the bins then supply
random coefficients independent of those strips. Their mean absolute
value approaches $2E|t+\sqrt2Z|$. The key is to keep the cost of using
shorter blocks small relative to the gain from the ordered shifts.

### How much is gained by ordered shifts?

We need two properties of the normalisation. For large $k$ put
$j=\lceil4\log_2\log k\rceil$, $n=1+\lceil k/2^j\rceil$. Then
$$
 h_k\gtrsim(\log k)^{3/4},\qquad
 h_{n-1}\ge (1-o(1))h_k. \tag{3}
$$
We use Sudakov–Fernique in the form that larger squared increment
distances for centred Gaussian processes give larger expected suprema.
We also use Gaussian concentration for a supremum of centred Gaussian
variables of variances at most $V$. Its centred log moment generating
function at $u>0$ is at most $u^2V/2$, by the $\sqrt V$ Lipschitz
bound. Consequently taking a maximum over $M$ classes costs at most
$\sqrt{2V\log M}$ above the largest class mean, without independence.
All the Gaussian comparisons below can first be made on finite nets
and then extended by continuity on compact sets. At fixed dimension
the suprema are integrable by the Brownian maximum bound and
integration by parts.

**Lower bound.** First take $k=16^r$, $r\ge1$. Construct increasing maps of
$[0,1]$ onto itself. Evaluate each at the $k$ midpoints
$(i-1/2)/k$ to obtain a trial vector $u$. Start with a linear map
and subdivide into 16 equal horizontal parts recursively for $r$ levels.
For each nonleaf interval $v$, let $T_v$ be its current vertical rise
and $k_v$ its number of midpoints. Choose a sign $\sigma_v$ and move
the middle ordinate to the fraction $(1+\sigma_v b)/2$ of the rise,
where $b=1/(2\sqrt r)$. Interpolate linearly on the two halves before
descending. Eight children have rise $T_v(1+b)/16$ and eight have
rise $T_v(1-b)/16$.

For two sign choices consider the first differing nodes along each
branch. These nodes are disjoint and their rises agree between the two
maps. On the central half of such a node the two linear interpolants
differ by at least $bT_v/2$. Subsequent changes in **each** map are at
most $(bT_v/2)\rho_0/(1-\rho_0)$ with $\rho_0=(1+b)/16\le3/32$. Hence at least
$k_v/2$ times still differ by at least $bT_v/4$. The squared increment
distance $\sum_i|u_i-u'_i|$ is at least the sum of $bk_vT_v/8$ over
the first differing nodes.

Compare with the centred Gaussian process indexed by the same sign
choices,
$$
 \frac18\sum_{v\ {\rm nonleaf}}\sigma_v\sqrt{bk_v T_v}\,Z_v
$$
for independent standard normals $Z_v$. Its increment variance in
each first differing subtree is at most
$(4/64)bk_v T_v\sum_{a\ge0}16^{-a}$, since the children sum to
$k_vT_v/16$ in the product of count and rise, for either map. This
is less than $bk_v T_v/8$. By comparison, $H_k$ is at least the mean
reward obtained by choosing $\sigma_v=\operatorname{sign}Z_v$.
The rise depends only on ancestor signs. Summing the square roots of
the products of count and rise level by level gives the bound
$$
 H_k\ge \frac{E|Z|}{8}\sqrt{bk}
 \sum_{a=0}^{r-1}
 \left(\frac{\sqrt{1+b}+\sqrt{1-b}}2\right)^a
 \ \gtrsim\ \sqrt k\,r^{3/4}.
$$
The factor in parentheses is at least $1-b^2$. For general $k$ use
the largest power of 16 below or equal to $k$ and set any remaining
times to one, which preserves the expected reward.

**Changing the number of shifts.** For $H_{2p}$ round $u_p$ down to
a multiple $v$ of $\rho=1/\lceil(\log k)^2\rceil$. Enlarge the two
time ranges to $[0,\min(1,v+\rho)]$ and $[v,1]$. For each deterministic
$v$ the expected supremum is at most
$H_p(\sqrt{v+\rho}+\sqrt{1-v})$, by Brownian scaling and the zero mean
of the starting values. Concentration with $V=2p$ gives
$$
 h_{2p}\le \sqrt{1+\rho}\,h_p+\sqrt{2\log(1+1/\rho)} .
$$
Iterate $j$ times from $p=n-1$. The total multiplicative factor is
$1+o(1)$ and the additive error is $O((\log\log k)^{3/2})=o(h_k)$.
Since $k\le2^j(n-1)<k+2^j$ and $H_k$ is nondecreasing, this proves (3).

### Upper bound after removing the noise squares

Write $r_\pi(x)=x-\mathrm{mid}_I$ on each bin. Use the
[unit ramps](bin-response.md#1-a-triangular-kernel-and-the-unused-length)
$$
 \psi(y)=-\operatorname{sgn}(y)(1/2-|y|)_+,\qquad
 \phi_\pi(x)=\sum_{i=0}^m\psi(x-a_i),\qquad U_\pi=-\int_0^D\phi_\pi\,dW .
$$
The two end ramps are truncated. By disjointness $EU_\pi^2=m/12$
for each deterministic partition. We claim
$$
 E(U_\pi-U_{\pi'})^2\le\sum_{i=1}^{m-1}|s_i-s'_i|. \tag{4}
$$
The end ramps cancel. The correlation integral
$J(v)=\int_{\mathbb R}\psi(x)\psi(x-v)\,dx$ is even. Integrating
the linear pieces gives, for $v\ge0$,
$$
 J(v)=
 \begin{cases}
  1/12-v/2+v^2/2+v^3/6 & v\le1/2,\\
  -(1-v)^3/6 & 1/2\le v\le1,\\
  0 & v\ge1 .
 \end{cases}
$$
For each interior $i$ put $v=|a_i-a'_i|$. The row sum
$\sum_{j=1}^{m-1} J(a_i-a'_j)$ is at least $1/12-v/2$.
Indeed, if $v\le1/2$, the matched term is $J(v)$ and at most one
other term is nonzero, at distance at least $1-v$. This costs at
most $v^3/6$. For $v\ge1/2$, at most two terms are nonzero and
each is at least $-1/12$ by Cauchy–Schwarz. Expanding the squared
norm proves (4).

If $q=1$, (4) and Gaussian comparison with independent motions
$W_i(s_i)$ give $E\sup_\pi U_\pi\le\sqrt{m\epsilon}H_{m-1}=S_{m,\epsilon}$.
For $q\ge2$ split the $m-1$ shifts into $q$ consecutive groups of at
most $k$ each. Now $1/2\le q/(m\epsilon)\le2$. For fixed $\eta>0$
round each group's final shift down to a multiple of $\eta$. There
are at most $\binom{q+\lfloor m\epsilon/\eta\rfloor}{q}=\exp(O_\eta(q))$
possible nondecreasing lists. For a fixed list the shifts within each
group range from the previous rounded value (initially zero) to the
current one plus $\eta$. The lengths of these ranges sum to at most
$m\epsilon+q\eta$.

By (4) and Gaussian comparison, within each deterministic class we
may bound the expected supremum by that of $\sum_i W_i(s_i)$ with
independent motions. Drop ordering between groups and use Brownian
scaling within each group. Cauchy–Schwarz on the square roots of the
range lengths and then concentration over lists give
$$
 E\sup_\pi U_\pi
 \le H_k\sqrt{q(m\epsilon+q\eta)}+O_\eta(\sqrt{mq}).
$$
Here $1\le kq/(m-1)<1+2\epsilon$ since $q\ge2$. Also
$k\ge1/(2\epsilon)$, so $h_k\to\infty$. After division by
$S_{m,\epsilon}$ the limsup as $\epsilon\downarrow0$ is thus at most
$\sqrt{1+2\eta}$ uniformly in $m$. Now let $\eta$ decrease to zero.

**Remainder.** On a bin of length $1+\ell$, $r_\pi-\phi_\pi$ is
constant at $-\ell/2$ on the first half unit, increases linearly on
the middle interval of length $\ell$, and is $\ell/2$ on the last
half unit. Integration by parts bounds its integral against $dW$ in
absolute value by $\ell\,\operatorname{osc}_I W$. Extend $W$ to the
positive half-line and put
$$
 V_j=\sup_{u\ge0}\left(\operatorname{osc}_{[j,j+2+u]}W-tu^2/48\right).
$$
These variables have moments of every order uniformly in $j$.
Indeed on $u\in[a,a+1]$ for nonnegative integer $a$, reflection
bounds the probability of exceeding $x>0$ by
$4\exp(-(x+ta^2/48)^2/(8(a+3)))$. Sum over $a$.

Bin starts have distinct integer parts $j$. In each bin use
$u=\ell$ and the cubic part of its bias to get, for $M>0$,
$$
 2t\ell\,\operatorname{osc}_I W-t^2\ell^3/12
 \le 2tM\ell+C_t(V_j-M)_+^{3/2},
$$
by maximising a linear term minus $t^2\ell^3/24$. Taking
$M=\epsilon^{-1/3}$, the sum of these upper bounds, with all
$0\le j\le\lfloor D\rfloor$ used in the last term, has expectation
$O_t(m\epsilon^{2/3})$ by the moment bounds on $V_j$. Thus, with
$a_t=1-t^2/12$ and using $\inf_k h_k>0$ from (3),
$$
 \limsup_{\epsilon\downarrow0}\sup_{m\ge2}
 \frac{E\max C-ma_t}{S_{m,\epsilon}}\le 2t. \tag{5}
$$

### Lower bound with the noise squares

First take any $2\le n\le m$ with $w=n\epsilon<1$. Concatenate
blocks of $n$ bins on deterministic intervals of length $n+w$.
Use equal widths $1+\epsilon$ on the remaining fewer than $n$ bins.
Each remaining bin contributes $1-t^2(1+\epsilon)^3/12=a_t-O_t(\epsilon)$
in expectation. We bound $E\max A$ within one complete block.

Start Brownian motion afresh at the left endpoint. The moving cuts
$i+s_i$ now have $0=s_0\le\cdots\le s_n=w$. The strip processes
$B_i(u)=W(i+u)-W(i)$, $0\le u\le w$, $0\le i\le n$, and core increments
$C_i=W(i)-W(i-1+w)$, $1\le i\le n$, are mutually independent. Each
$C_i$ is normal of variance $1-w$. The increment in bin $i$ is
$$
 C_i+D_i(s),\qquad
 D_i(s)=B_{i-1}(w)-B_{i-1}(s_{i-1})+B_i(s_i).
$$
Dropping the denominators $1+\ell_i$ in $N$ overestimates it by at
most $w\max_i\sup_s(C_i+D_i(s))^2$, of expectation $O(w\log(2n))$ by
reflection and the Gaussian tail bound. In the expanded squares,
$\sum C_i^2$ has expectation $n(1-w)$ and
$$
 \sum_i 2 C_iD_i(s)=2\sum_{i=1}^{n-1}(C_i-C_{i+1})B_i(s_i)
      +\text{a centred term common to all }s .
$$
For deterministic shifts $\sum_i E D_i(s)^2=\sum_i(w+\ell_i)=nw+w$.
The following estimate controls the cost of choosing the shifts after
seeing the strips. We claim
$$
 E\sup_s\left|\sum_i D_i(s)^2-(nw+w)\right|
       \lesssim w\sqrt n\,(\log(2n))^{3/2}. \tag{6}
$$

**Proof of (6).** Round each shift down on the dyadic grids of
$[0,w]$, keeping both endpoints fixed. At level zero there are already
several possible vectors if some interior times are $w$, so start
instead with all interior shifts zero. This initial centred sum has
mean absolute value $O(w\sqrt n)$ by independence of the bin increments
on the strips. At level $a\ge0$ there are at most
$\binom{n+2^a}{n}$ vectors by ordering. Each determines its predecessor,
and the change of any shift is at most $w2^{-a}$.

For a fixed pair of successive vectors, write each difference of squares
as a product of a sum and a difference. The two Gaussian factors have
standard deviations at most $C\sqrt w$ and $C\sqrt{w2^{-a}}$. Their
centred product has absolute moments of order $p\ge2$ bounded by
$p!(Cw2^{-a/2})^p$ by Cauchy–Schwarz and Gaussian moments. Within each
parity of the bin index the products are independent, since bin $i$
uses only strips $i-1,i$. Bernstein's inequality on each parity gives
a tail at most $4e^{-x}$ for a centred sum exceeding
$Cw2^{-a/2}(\sqrt{nx}+x)$ in absolute value. The total change is
centred since the deterministic means sum to $nw+w$ at both levels.
A union bound and integration give expected maximum absolute change
at most
$$
 Cw2^{-a/2}(\sqrt{n b_a}+b_a),\qquad
 b_a=\log\left(2\binom{n+2^a}{n}\right).
$$
For $2^a\le n$ use $b_a\lesssim2^a\log(2n/2^a)$, and for $2^a>n$
use $b_a\lesssim n\log(2\cdot2^a/n)$. In the first range the square
root terms sum to $O(w\sqrt n\,(\log(2n))^{3/2})$ and the linear
terms to $O(w\sqrt n)$. The second range costs $O(w\sqrt n)$ by
geometric summation. Continuity gives (6).

**The signed jumps.** Integration by parts gives the exact identity
$$
 -2X=2\int_0^{n+w}W(x)\,dx
       -\sum_{i=1}^n(1+\ell_i)(W(a_{i-1})+W(a_i)).
$$
The terms involving $\ell_i$ cost at most $2w\sup|W|$ in absolute
value, of expectation $O(w\sqrt n)$. The rest is
$-2\sum_{i=1}^{n-1}B_i(s_i)$ plus a centred term common to all choices.
Also $B=n/12+O(w)$ uniformly. The part of $A$ still to maximise is
therefore
$$
 2\sum_{i=1}^{n-1}(C_i-C_{i+1}-t)B_i(s_i).
$$
Condition on the cores. By symmetry of each independent strip we can
replace every coefficient by its absolute value in the expected
supremum. This expectation is convex in the vector of absolute values,
being an average of suprema of linear functions. Apply Jensen to the
whole vector, allowing dependence between neighbouring coefficients.
The resulting lower bound on the expected maximum of the last display is
$$
 2E|t+\sqrt{2(1-w)}Z|\,\sqrt w\,H_{n-1}.
$$
In particular the gain depends on the **absolute** height jump. The
event that noise reverses its sign is what makes the comparison strict.

Combining the bounds gives, on one block,
$$
 E\max A\ge na_t+2E|t+\sqrt{2(1-w)}Z|\sqrt w\,H_{n-1}
                -O_t(w\sqrt n\,(\log(2n))^{3/2}).
$$

**Uniformity in the count.** For each $(m,\epsilon)$ with
$\epsilon<1/2$ choose the $n$ giving the largest mean concatenated
score among $2\le n\le m$, $n\epsilon<1$. This is a deterministic
choice. Consider any sequence $\epsilon\downarrow0$
and $m\ge2$. It suffices to consider subsequences where $m$ is constant
or tends to infinity. For constant $m$ take $n=m$. Eventually $q=1$,
so $\sqrt w\,H_{n-1}=S_{m,\epsilon}$ and the error is $O_{m,t}(\epsilon)$.

If $m\to\infty$, then $k\to\infty$. Use $n$ from (3). We have
$n/m=o(1)$ and $w=O((\log k)^{-4})$ since $k\le 1+1/\epsilon$.
After division by $n\sqrt\epsilon=\sqrt{nw}$ the block error tends
to zero, and
$$
 \sqrt w H_{n-1}/\sqrt{nw}=\sqrt{1-1/n}\,h_{n-1}
 \ge (1-o(1))h_k .
$$
The complete blocks contain a fraction $1-o(1)$ of all bins and the
remaining bins together lose at most $O_t(m\epsilon)$ against their
baseline. In both cases we obtain
$$
 \liminf_{\epsilon\downarrow0}\inf_{m\ge2}
 \frac{E\max A-ma_t}{S_{m,\epsilon}}\ge 2E|t+\sqrt2 Z|.
$$
Together with (5) this proves (2). The argument used only the
concatenated score as a lower bound on $\max A$ and the ramp and
remainder bounds as an upper bound on $\max C$.

### Exact leading term at each fixed count

**Theorem (Paper).** Fix $n\ge2$ and $t=\delta^{3/2}>0$. In floor
units let the horizon be $n+w$ and require exactly $n$ bins.
For $v\in\mathbb R^{n-1}$ put
$$
 H(v)=E\sup_{0\le u_1\le\cdots\le u_{n-1}\le1}\sum_i v_i W_i(u_i)
$$
with the independent Brownian motions from (2). Let $G_i$ be independent
standard normals, $D_i=G_i-G_{i+1}$ and $\Sigma=\operatorname{Cov}(D)$.
Write $\Psi(\alpha)=EH(\alpha D-t\mathbf1)$. For the optimal fit or
any fit with $Ee=o(\sqrt w)$,
$$
 \begin{aligned}
 \lim_{w\downarrow0}\frac{E(N-n)}{\sqrt w}
 &=2\Psi'(1)\\
 &=2E\left[H(D-t\mathbf1)
     (D^\top\Sigma^{-1}D-(n-1))\right]\\
 &\ge 2H_{n-1}\big(E|t+\sqrt2 Z|-t\big)>0 .
 \end{aligned}
$$
Here $Z$ is standard normal. This identifies the coefficient for every
fixed count. The uniform bound (2) handles growing counts.
An independent AI agent contributed to this argument. No human has read this.

**Proof.** Replace $N$ by $\alpha N$ in $A$ and write $M_w(\alpha)$
for the expected maximum. For $\alpha$ near one the strip calculation
above gives
$$
 M_w(\alpha)=n(\alpha-t^2/12)+
        2\sqrt w\,\Psi(\alpha\sqrt{1-w})+O_{n,t}(w).
$$
Indeed the omitted terms in the square expansion have expected
absolute supremum $O_n(w)$ at fixed $n$, the core increments have
law $\sqrt{1-w}\,G_i$, and the strips rescale to $\sqrt w\, W_i$.
Keep their full expected supremum before the Jensen step.

The function $H$ has at most linear growth by the Brownian maximum
bound. Since $\Sigma$ is nonsingular, differentiating the Gaussian
density of $\alpha D$ under the integral gives the second equality.
To justify the first, test the selected fit at $1\pm h$ for $0<h<1/2$.
This sandwiches $EN$ between the left and right secants of $M_w$
at one with errors $Ee/h$. Subtract $n$, divide by $\sqrt w$, let
$w$ go to zero and then $h$ go to zero. Finally convexity gives
$\Psi'(1)\ge\Psi(1)-\Psi(0)$, and sign symmetry and Jensen as above
give the last inequality. For $n=2$, $H(v)=\sqrt{2/\pi}|v|$ and
$w=r/\delta$, recovering the
[one-cut coefficient](knot-stein.md#why-averaging-over-a-whole-cell-is-still-insufficient).

### Choosing the count from the data

**Corollary.** For fixed $t>0$, write
$\gamma=E|t+\sqrt2 Z|-t>0$. There is an $\epsilon_0(t)>0$ such that
for each fixed $0<a<b\le\epsilon_0(t)$ the following holds with
probability tending to one as $D\to\infty$. Simultaneously for all
counts $m$ with $\epsilon=D/m-1\in[a,b]$ and **every** feasible
partition at that count,
$$
 N-m\ \ge\ \gamma S_{m,\epsilon}-e.
$$
Here $e$ is the same-count deficit in (1). It is at most the global
deficit in $A-\lambda m$ for any price. Further, including counts
arbitrarily close to saturation,
$$
 \frac1D E\sup_{\substack{m,\pi\\0\le D/m-1\le\epsilon_0(t)}}
       (m-N(\pi)-e(\pi))_+\ \longrightarrow\ 0, \tag{7}
$$
where the supremum uses all feasible partitions at the indicated counts.

**Proof.** Fix $\eta$ so that $2t(\sqrt{1+2\eta}-1)<\gamma/4$.
By the uniform bounds in the proof of (2), for all sufficiently small
positive $\epsilon$ and all $m\ge2$ the mean concatenated score exceeds
the mean of the upper bound for $\max C$ by at least
$(3\gamma/2)S_{m,\epsilon}$. On a fixed band $[a,b]$ every admissible
$n$ satisfies $n<1/a$.

For each count the concatenated score is a sum of independent block
maxima and the remainder score. These variables have a uniform
exponential moment of their absolute values for a sufficiently small
positive exponent depending on the band and $t$. Block lengths and
counts are bounded, bin lengths are at least one, and integration by
parts bounds the absolute score by a constant times one plus the
squared Brownian maximum on a block. Thus deviations below the mean
by any fixed positive multiple of $D$ have exponentially small
probability by Bernstein's inequality. The same holds for upward
deviations of the full ramp supremum by Gaussian concentration.
A union bound handles the at most $D$ possible counts.

The remaining random upper bound is a constant times
$\sum_{j=0}^{\lfloor D\rfloor}(V_j-M)_+^{3/2}$.
The $V_j$ are a stationary ergodic sequence, being functions of the
shifted sequence of independent unit Brownian paths. The ergodic
theorem gives convergence of these averages to their means for each
fixed $M$. It is uniform on the compact interval of thresholds
$M=\epsilon^{-1/3}$ by monotonicity, a finite mesh and continuity of
the mean by dominated convergence. The combined errors are therefore
$o_P(D)$ uniformly. Since $S_{m,\epsilon}/D$ is bounded below by a
positive constant on the band, (1) proves the first assertion.

At each count $m$ the supremum over partitions in (7) is exactly
$(\max C-\max A)_+$, since $m-N-e=C-\max A$. Thus for (7) only
$0\le\epsilon<a$ needs further work, taking $b=\epsilon_0(t)$.
Use equal bins for the lower bound on $\max A$. Their mean score is at least
$ma_t-O_t(aD)$, with the same exponential concentration by independence.
For the upper bound, we need $S_{m,\epsilon}/D$ tending to zero
uniformly as $\epsilon\downarrow0$. Indeed the doubling estimate
above, iterated from 1 to the next power of two above $k$ with mesh
$1/\lceil(\log(2k))^2\rceil$, gives $h_k=O((\log(2k))^{3/2})$ and
$k\le1+1/\epsilon$. Thus $E\sup U_\pi/D$ tends to zero uniformly by
the ramp bound, and the ramp supremum has the same concentration as
before. At $\epsilon=0$ there is only a single centred ramp integral.
In the remainder bound use $M=a^{-1/3}$ for the whole range, so the
same random upper bound of mean $O_t(Da^{2/3})$ works for every such
count. Applying (1), taking $D\to\infty$ and then $a\downarrow0$ gives
convergence to zero in probability of the normalised supremum in (7).
It lies in $[0,1]$, which gives convergence in mean.

This simultaneous assertion makes no conditional claim on a rare
event. If a selected count lies in the band with probability tending
to one and the expected deficit is $o(D)$, the expected excess per
unit length has positive liminf, using $N-m\ge-D$ on the exceptions.
The following argument handles the penalised count directly in part
of the parameter range.

## Positive excess at the penalised count

**Computer-assisted.** An independent AI agent refereed the proof and
checked the arithmetic. No human has read this.
In the unit-slope experiment, choose **both**
the count and all cut locations by penalised least squares, with fixed
floor $\delta>0$, price $\lambda\ge0$ and expected score deficit $o(L)$.
Then
$$
 \liminf_{L\to\infty}\frac{E(N-m)}{L}\ \ge\ \frac{0.001}{\delta}
$$
in every column of the table. Each column includes all smaller positive
floors and all smaller nonnegative prices. There exists a common
$\lambda_0>0$ for the first column. We have no numerical lower bound on
$\lambda_0$, so only price zero is explicit there.

| Largest floor | 0.91 | 0.62 | 0.56 | 0.46 | 0.36 | 0.27 | 0.16 | 0.065 | 0.025 |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| Largest price | $\lambda_0$ | 1 | 1.25 | 1.5 | 1.75 | 2 | 2.25 | 2.5 | 2.6 |

The ingredient that distinguishes the first column is a constraint
on the selected **widths**. A fit at zero price can split any bin wider
than twice the floor. Except for a negligible amount of length, these
extra splits must be unavailable even for a near maximiser. This puts
a useful upper bound on the score with the noise squares removed.

### Comparing the two scores

Rescale to floor one, $D=L/\delta$, $t=\delta^{3/2}$. Put
$$
 A_{t,\lambda}=N-t^2B-2tX-\lambda m,\qquad
 C_{t,\lambda}=(1-\lambda)m-t^2B-2tX.
$$
For the selected partition $\pi$ with deficit $e$, we have exactly
$$
 N-m=\max A_{t,\lambda}-C_{t,\lambda}(\pi)-e.
$$
We can bound the second score on the selected partition itself,
so constraints from fitting $A_{t,\lambda}$ remain available.

Let $a(s,p)$ be a lower bound on the limiting lower expected maximum
of $A_{s,p}$ per length with widths restricted to $[1,2]$, allowing a
final bin in $[1,3]$. The [bridge calculation](homogeneous-gap.md#10-choosing-the-tilt-after-seeing-the-window-increment)
supplies these values. For $t\ge s\ge0$ we can use the lower bound
$a(s,p)-(t^2-s^2)/3$ at $(t,p)$. Indeed the expectation of the restricted
maximum with the coefficient of $X$ varying and the bias term fixed at
$-s^2 B$ is convex and even in that coefficient by Brownian symmetry.
Also $B/D\le1/3+O(1/D)$ in this comparison. For $0<t<s$, subtract
$(s-t)$ times the upper bound on $-2X-(s+t)B$ per length from
[the area inequality (3)](homogeneous-gap.md#the-area-left-after-cancelling-the-noise).
In short, each certificate at slope $s$ gives a lower bound
$$
 f_s(t,p)=a(s,p)-
 \begin{cases}
 (t^2-s^2)/3 & t\ge s,\\
 1.329(s-t)(2/(s+t))^{1/3} & t<s .
 \end{cases}
$$
At any price $\lambda$ we may further subtract $(\lambda-p)_+$,
since $m\le D$.

### The explicit price ranges

The same area inequality with stretch $(2/t)^{1/3}$ gives
$$
 \limsup_D D^{-1} E C_{t,\lambda}(\pi)
 \le (1-\lambda)_++1.675 t^{2/3}.
$$
For $0\le\lambda\le1$ the price cancels against the cost of using
$p=0$ in the lower comparison. Set $f(t)=\max_s f_s(t,0)$ using
the first table below. For $1\le\lambda\le p$ use the other
table at slope zero.

| $s$ | 0 | 0.48 | 0.80 | 0.85 | 0.87 |
|:--|--:|--:|--:|--:|--:|
| $a(s,0)$ | 2.010 | 2.048 | 2.115 | 2.130 | 2.137 |

| $p$ | 1.25 | 1.5 | 1.75 | 2 | 2.25 | 2.5 | 2.6 |
|:--|--:|--:|--:|--:|--:|--:|--:|
| $a(0,p)$ | 1.000 | 0.820 | 0.640 | 0.465 | 0.290 | 0.120 | 0.050 |

The [checker](../sim/homogeneous/check-bin-response.py) verifies
$f(t)>1+1.675 t^{2/3}+0.001$ through $t=0.489$, covering
$\delta\le0.62$. In the second table it checks
$a(0,p)-\delta^3/3>1.675\delta+0.001$ at the indicated right endpoints
in floor. The left side decreases and the right side increases with
$\delta$. This proves all but the first column of the result.

### What free splits force

It remains to treat $0.62\le\delta\le0.91$, so $t$ belongs to a compact
interval in $(0,0.869]$. We claim for every $\eta>0$ that
$$
 \lim_{\rho\downarrow0}
 \sup_{t,\ 0\le\lambda\le\rho}
 \limsup_{D\to\infty}\frac1D E\sum_{l_I>2+\eta}l_I^3=0. \tag{9}
$$
The bounds on the inner limsup are independent of the choice of near
maximiser. The argument works for any compact positive slope interval.

For each bin let $J_I$ be the best unpenalised gain by making a single
feasible split, or zero if none is possible. All the splits can be
made together, so $\sum J_I\le e+\lambda D$. Fix $K>2+\eta$. In
$[j,j+K+1]$ consider all bins starting in $[j,j+1]$ with length in
$[2+\eta,K]$ and all slopes in the compact interval. Extend the path
if needed. The minimum $Z_j$ of $J_I$ over these choices is strictly
positive almost surely. Indeed the squared standardised split contrast
is continuous in these parameters and in the split location, and so
is its maximum over the moving compact interval. A zero maximum
would make $W(x)+tx^2/2$ coincide with the chord through the two
bin endpoints throughout an interval of length at least $\eta$.
Almost surely Brownian motion agrees with no quadratic on any interval,
by testing four distinct rational points at a time. The law of $Z_j$
is independent of $j$ by stationary increments and invariance of the
contrast under adding an affine function.

The integer parts of the bin starts are distinct. For any $h>0$,
the number of bins wider than $2+\eta$ is at most
$$
 D/K+\sum_{j=0}^{\lfloor D\rfloor}1_{\{Z_j\le h\}}+(e+\lambda D)/h .
$$
Divide by $D$ and take expectations. Let $D$ grow, then $\rho$ and
$h$ decrease to zero in that order, then let $K$ grow. This gives
vanishing count per length in the limits of (9).

To control the cubes take $V_j=\sup_{u\ge0}(|W(j+u)-W(j)|-u)_+$,
which has exponential tails by Brownian reflection with drift.
For a bin of length $l>2$ starting in $[j,j+1)$ the midpoint contrast
has deterministic part $t l^{3/2}/4$ and absolute noise part at most
$4(1+l+V_j)/\sqrt l$. Thus $l^3\le C(J_I+1+V_j^2)$ uniformly in
the slope interval, absorbing the term of order $l$ from squaring.
Truncate $1+V_j^2$ at a constant, using the count bound on the
truncated part and summing the excess over all integer starts.
Integrability then proves (9).

### Using the width constraint in the area bound

Choose $w=(2t/(t^2+2))^{1/3}$. Then
$$
 C_{t,\lambda}=t[-2X-(2/w^3)B]+m+2B-\lambda m.
$$
For $1\le l\le2$,
$$
 \frac76 l-1-l^3/6=(l-1)(2-l)(l+3)/6\ge0.
$$
On $[2,2+\eta]$ for $0<\eta<1$ the loss in this bound is $O(\eta)$
per bin. For larger lengths use (9). This bounds the limsup of
$E(m+2B)/D$ by $7/6+o_{\rho\downarrow0}(1)$ uniformly for the stated
parameters, by finally sending $\eta$ to zero.

For $t\le0.869$ we have $1/w^2\ge1.35$ and the
[spacing correction (5)](homogeneous-gap.md#8-what-a-fixed-floor-costs-in-the-area-bound)
at $1.35$ exceeds $0.032$. Hence
$$
 \limsup_D D^{-1} E C_{t,\lambda}(\pi)
 \le 7/6+1.297tw+o_{\rho\downarrow0}(1).
$$
The checker bounds $f(t)$ strictly above $7/6+1.297tw+0.001$ with
uniform slack. For both comparisons involving $f$, use intervals of
width $10^{-4}$. Each subtracted term in $f_s$ is largest at one
of the endpoints, and the upper comparisons increase in $t$ on this
range. Round positive cube roots upwards in units of $10^{-6}$.
There are finitely many strict tests, so the slack absorbs both the
$o_{\rho\downarrow0}(1)$ and the price $\lambda$ lost from $f(t)$ for
all sufficiently small $\rho>0$. This proves the first column after
returning to the original length $L=\delta D$.

### Every fixed price at sufficiently small floors

**Paper.** An independent AI agent refereed this proof. No human has
read this. There is also a purely analytic bound. Under the same fitting assumptions put
$q=P(Z^2\ge2\lambda+2)$ for a standard normal $Z$. Then
$$
 \liminf_L\frac{E(N-m)}L\ \ge\
 \begin{cases}
  0.06/\delta & 0\le\lambda\le1,\quad 0<\delta\le0.20+0.12\lambda,\\
  q/(4\delta) & \lambda\ge1,\quad 0<\delta\le q/4 .
 \end{cases}
$$

**Proof.** In floor units the [Brownian drift bound](homogeneous-gap.md#1-two-analytic-exclusions)
gives, for $s=t^{1/3}/2$,
$$
 D^{-1} E C_{t,\lambda}(\pi)
 \le (1-\lambda)_++t/s+\sup_{v\ge0}(ts\sqrt{12v}-t^2v)
 =(1-\lambda)_++11\delta/4 .
$$
Here the supremum contributes $3s^2$.

For prices through one, use the [full moving window](homogeneous-gap.md#a-moving-window-for-high-prices)
with $d=1$. Alternate minima and maxima, starting with a fair random
sign independent of the path. The expected cross term vanishes by
simultaneously negating the path and the initial sign. The distribution
of the widths is unchanged, with bias per length $7t^2/32$ in the
limit. In the noise calculation of (4) the rise from the preceding
minimum and the next drop used to have opposite signs. Now those
two increments have the same sign, and likewise for a maximum
followed by a minimum. Thus the second moment of the state is still
$3/2$, and the mixed term in (4) changes sign. The mean noise per
nonterminal bin in the limit is
$$
 2-\frac1{2\sqrt2}+\frac{2\sqrt2}{\pi}\operatorname{arctanh}(1/\sqrt2)
 >2.43,
$$
using the first four positive series terms in §7 and $\pi<22/7$.
The score per length therefore has liminf at least
$1.62-2\lambda/3-7\delta^3/32$. Subtracting the upper bound gives
at least $0.62+\lambda/3-11\delta/4-7\delta^3/32>0.06$ in the
first range. Indeed, take the largest allowed floor for each price
and use concavity in price to check the endpoints 0 and 1.

For $\lambda\ge1$ test every second unit interval, leaving at
least one unit at each end. Retain each tested interval whose squared
Brownian increment is at least $2\lambda+2$. Use one bin in each gap.
With $k$ successes the noise minus price is at least $2k-\lambda$.
The cross term has zero mean by sign symmetry, and $2Ek/D\to q$.

A gap between successes has length $2G-1$, where $G$ is the waiting
time in trials to the next success. For an upper bound, charge every
success for a following gap of length $2G$ on an infinite continuation,
even if the next success is outside the horizon. The event of success
is independent of this future $G$. The two actual end gaps contribute
$O_q(1)$ in expected cubed length by the geometric tail from each end,
including the possibility of no success. Thus
$$
 \limsup_D EB/D\le q(1+8EG^3)/24\le 2/q^2,
 \qquad EG^3=(6-6q+q^2)/q^3.
$$
The lower score per length is at least $q-2\delta^3/q^2$. Subtracting
$11\delta/4$ leaves at least $(1-2/64-11/16)q>q/4$ if $\delta\le q/4$.
Finally $L=\delta D$ gives both bounds in the original units.
