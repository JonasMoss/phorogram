# Learning the ordinary Sobolev design at the matching order

Proof of [Theorem 4 and the fixed-grid projection statement](ordinary-sobolev.md).
All grids in the search are deterministic before selection. Fix a density
$f\in H^s$, an integer approximation order $s\ge1$, and let
$r=n^{1/(2s+1)}$. Use $B,L$ and the search score of Theorem 4.
Write $D=\mathcal L f$, $P=P_V$ and
$$
 Q(x)=(r|I|)^{-1}\quad(x\in I),\quad
 A_V=r^{2s}\|(I-P)f\|_2^2,\quad
 T_V=r^{-1}\int f K_V,\quad C_V=A_V+T_V .
$$
The actual $Q$ is constant on each block and includes rounding. Define
$J(Q)=\int(C_sD^2 Q^{-2s}+f Q)$ and write $J_*=\mathcal C_f$.
The difference between $C_V$ and scaled fixed-grid raw MISE is at most
$\|f\|_2^2/r$.

The main issue with only $D\in L^2$ is that block averages can converge
arbitrarily slowly. A vanishing intensity floor can amplify their errors.
We use a fixed auxiliary floor for the proof, refine only sparse blocks,
and let this floor tend to zero **after** taking the sample-size limit.

## 1. A uniform comparison with ordinary splines

The grid collection has size at most $(L^2)^B=r^{o(1)}$. Its maximum
mesh is at most $L/r$ and the minimum cell width is at least
$1/(2Lr)$ eventually. Also $L/\sqrt B\to0$. Write $S$ for the degree
$s-1$ maximally smooth polynomial splines on the same knots. The
following arguments allow the same bounds up to constant factors.

**Trace.** Uniformly in the collection,
$$
 T_V=\int fQ+o(1). \tag{6}
$$
For $s\ge2$ the [fixed-design comparison](phorogram-null-spaces.md)
writes $V=\mathcal A+T S_0$, where $S_0\subset S$ has its first
$s-1$ lower traces zero and $T-I$ is Hilbert–Schmidt. The projection
onto $TS_0$ differs from that onto $S_0$ by bounded Hilbert–Schmidt
norm, independently of the partition. Adding the finite-dimensional
start changes this bound by $O_s(1)$. For $s=1$ take $V=S$.
Let $U$ be the direct sum of full spline spaces on the $B$ blocks,
permitting breaks at block boundaries. Then $S\subset U$ with
codimension $O_s(B)$, so
$\|P-P_U\|_{\rm HS}=O(\sqrt B)$. The ranks are $O(rL)$.
Since $f$ is bounded, the difference of traces against multiplication
by $f$ is $O(\sqrt{BrL})=o(r)$ by Cauchy–Schwarz. In each block
the dimension is its cell count plus $s-1$. Freezing $f$ there costs
$O(L/\sqrt B)$ on the scaled trace since
$|f(x)-f(y)|\le\|f'\|_2|x-y|^{1/2}$. This proves (6).

We also need a localized estimate. For a set $E_\delta=\{f\le\delta\}$,
$\delta>0$ fixed, put $M_b$ for multiplication by $b$. Then
$$
 r^{-1}\operatorname{tr}(M_{\mathbf1_{E_\delta}}P M_f P)
 \le\int_{\{f\le2\delta\}} f Q+o(1).
 \tag{7}
$$
Replacing both projections by $P_U$ incurs the same order of trace
error, by the Hilbert–Schmidt product inequality. Only blocks meeting
$E_\delta$ contribute. Drop the indicator on these blocks and apply
the preceding estimate. Eventually they lie in $\{f\le2\delta\}$.

**Bias and its shape at a fixed floor.** Fix $0<\epsilon<1$. Allow any
blockwise uniform grids with $\epsilon\le Q\le 2L$. On a cell with
left endpoint $x_i$, length $d_i$, set
$$
 b_V(x)=D_B(x)d_i^s\, B_s((x-x_i)/d_i)/s!,
$$
where $D_B$ is the block average of $D$ and $B_s$ is the Bernoulli
polynomial. Uniformly over these grids,
$$
 r^s\|(I-P)f-b_V\|_2=o_\epsilon(1),\qquad
 A_V=\int C_sD^2 Q^{-2s}+o_\epsilon(1).
 \tag{8}
$$
Here $o_\epsilon(1)$ tends to zero for each fixed $\epsilon$.

To prove this first work in polynomial coordinates. Write
$f=a_f+Tu$, $u^{(s)}=D$, $u$ having zero traces through order $s-2$,
as in the fixed-design proof. For histograms take $u=f$, $S_0=S$,
$T=I$, $a_f=0$. Replace $u$ by $u_B$ using the same initial derivatives
and $s$th derivative $D_B$. For $S$ and $S_0$ the scaled residual of
$u-u_B$ has norm at most $C\epsilon^{-s}\|D-D_B\|_2=o_\epsilon(1)$,
by the zero-trace mesh bound and density of continuous functions.

On each uniform block $u_B-b_V$ is a spline. The
[uniform-run argument](spline-knots.md) gives two estimates. The
projection of $b_V$ onto the broken space $U$ has squared norm bounded
by $C\sum_j |D_{B,j}|^2 d_j^{2s+1}$, with $d_j$ the common cell
width in block $j$. The same bound holds for the sum of squared
norms of local repairs making $u_B-b_V$ match $u_B$ through derivative
order $s-2$ at all block endpoints. For clarity, in the first estimate
integrate the residual against a spline using the primitive
$d_j^{2s}D_{B,j}(B_{2s}(z)-B_{2s}(0))/(2s)!$ and integrate by parts
$s$ times. Only outer traces remain by continuity and the primitive's
vanishing at knots. Polynomial endpoint bounds on the outer cells
give $C|D_{B,j}|d_j^{s+1/2}$ times the block norm. For the repairs
use the $s-1$ truncated powers from the first and last $s-1$ cells
inward, solving the scaled endpoint Vandermonde systems. Each required
scaled jet is $O(|D_{B,j}|d_j^s)$. The supports fit since the minimum
block count grows. For $s=1$ cell means already give the result.
After scaling by $r^{2s}$ both bounds are at most
$C_\epsilon(B/r)\|D_B\|_2^2=o(1)$.
The repaired approximant belongs to $S_0$. Since $S_0\subset S\subset U$,
both polynomial projection residuals are $b_V+o_{L^2}(r^{-s})$.

For the transfer to $V$, $r^s(I-P_{S_0})u$ is bounded and uniformly
weakly null by approximation of smooth interior test functions on
vanishing meshes. Compactness of $T-I$ makes its image tend to zero
in norm, so $a_f+TP_{S_0}u$ gives a competitor with residual
$b_V+o_{L^2}(r^{-s})$. To check the lower bound write $Pf=a+Tw$.
The first-cell estimate in the fixed-design proof gives trace
coefficients of $a-a_f$ bounded by
$C_\epsilon r^{-s}(2Lr)^{j+1/2}$ for $0\le j\le s-2$.
Approximating $T^{-1}a_j\in H^{j+1}$ on mesh at most $1/(\epsilon r)$
therefore gives
$$
 r^s\|(I-P_S)T^{-1}(a-a_f)\|_2
 \le C_\epsilon\sum_{j=0}^{s-2} L^{j+1/2}r^{-1/2}=o(1).
$$
Also $\|(I-P_S)(T^{-1}-I)\|_{\rm op}=o(1)$ uniformly by compactness
and the uniform mesh bound on a dense set. Apply $I-P_S$ to
$u=w+T^{-1}(a-a_f)+T^{-1}(f-Pf)$ to obtain the lower bound.
The norm of the competitor residual and that of the best residual
thus agree up to $o(r^{-s})$. Pythagoras gives agreement of the
residuals themselves to that order. This proves (8), using
$\|D_B^2-D^2\|_1\to0$ for its second assertion.

## 2. The growing collection has the desired oracle limit

For any candidate subdivide each of its cells into
$\lceil\epsilon/Q\rceil$ equal parts. Denote the refined space by $W$
and its intensity by $Q^+$. This is a proof device only. We have
$$
 V\subset W,\quad \max(Q,\epsilon)\le Q^+\le Q+\epsilon,
 \qquad 0\le T_W-T_V\le \epsilon\|f\|_\infty .
$$
The trace bound follows by adding at most $\epsilon r$ dimensions.
Since $A_W\le A_V$, equations (6)–(8) give
$$
 C_V\ge C_W-\epsilon\|f\|_\infty
 = J(Q^+)-\epsilon\|f\|_\infty+o_\epsilon(1)
 \ge J_*-\epsilon\|f\|_\infty+o_\epsilon(1).
 \tag{9}
$$
For the upper bound approximate any fixed continuous positive $q$ by
block values rounded to the nearest available level. Ceiling the block
counts adds at most $B/r$ to the field. The resulting $Q$ converges
uniformly to $q$, with a fixed positive floor eventually, so (6) and
(8) give $C_V\to J(q)$. Taking the infimum and then sending $\epsilon$
to zero proves $\min_V C_V\to J_*$. This argument requires no rate
for $D_B\to D$.

## 3. Empirical score and actual loss

Write $\xi_V=\widetilde f_V-Pf$, $\nu_n=P_n-P_f$, with $P_f$ integration
against the true density. The inverse bound in the
[fractional proof](fractional-phorograms.md) gives
$\sup K_V\le C r L^{c_s}=:D_n$ for an order-dependent exponent $c_s$.
Indeed the first-cell bound there uses the minimum width $1/(2rL)$,
and the Taylor remainder uses the maximum width $L/r$, so every
width ratio costs only a power of $L$. The same holds for the refined
grids. We also have $A_V\le C L^{2s}$ by the mesh bound.

Here is an elementary uniform second-moment argument. For any fixed
multiplier $0\le b\le1$ the random functions
$$
 Y_i=b^{1/2}\big[K_V(\cdot,X_i)-Pf\big],\qquad
 K_V(x,y)=\sum_j e_j(x)e_j(y)
$$
are centered, with squared norm at most $4D_n$ after enlarging constants.
Their covariance operator has norm at most $\|f\|_\infty$, by
$L^2$ contraction of $P$ and the multiplier. Expand the squared norm
of their sum into diagonal terms and distinct pairs. Cross-covariances
vanish unless the unordered pairs agree, by centering and independence.
For independent copies the second moment of their inner product is
at most $\|f\|_\infty\mathbb E\|Y_i\|^2$. Thus
$$
 \operatorname{Var}(\|b^{1/2}\xi_V\|^2)
 \le C(D_n^2/n^3+D_n/n^2).
$$
After multiplying by $r^{4s}=(n/r)^2$ this is $r^{-1+o(1)}$.
The expectation after scaling is
$r^{-1}\operatorname{tr}(M_b P M_f P)+O(1/r)$.
Summing the second moments over $r^{o(1)}$ candidates controls the
maximum deviation in $L^2$ by $o(1)$. In particular for $b=1$,
$$
 \max_V |r^{2s}\|\widetilde f_V-f\|^2-C_V|\to0
 \quad\text{in }L^2 .
 \tag{10}
$$

Let $S_V$ be score (5). Subtracting a common random offset gives
$$
 S_V+\|f\|^2+2\nu_n f
 =\|(I-P)f\|^2+2\nu_n(f-Pf)-\|\xi_V\|^2+2P_n K_V/n.
$$
The variance of $r^{2s}\nu_n(f-Pf)$ is at most
$\|f\|_\infty A_V/r$ and that of $\nu_n K_V/r$ is at most
$D_n^2/(nr^2)$. The same maximum argument proves
$$
 \max_V |r^{2s}(S_V+\|f\|^2+2\nu_n f)-C_V|\to0
 \quad\text{in }L^2 .
$$
The selected $C_{\widehat V}$ differs from the minimum by at most twice
this maximum. Equations (9)–(10) prove the raw part of Theorem 4, even
in $L^2$ for the scaled squared loss. In particular these losses are
uniformly integrable. The correction estimates sampling cost to leading
order. It does not depend on a pilot estimate of $D$.

### Uniform risk over Sobolev balls

For any specified $t>0$, put $\beta=\min(t,s)$ and change only the
resolution in the grid construction to $r=n^{1/(2\beta+1)}$. The
selector and its projection have worst-case risk $O_R(r^{-2\beta})$
on the $H^t$ density ball. This includes the original selector at
$t=s$. The argument below is uniform over the ball. It does not
require uniform convergence of any block derivative averages.

Use the same notation with the bias and loss scaled by $r^{2\beta}$.
Then $A_V=O_R(L^{2\beta})$. There is a reference candidate $V_0$
using level one everywhere, with comparable cells of order $1/r$.
Its scaled risk is bounded by Theorem 1, and $C_{V_0}=O_R(1)$.
For the quadratic sampling fluctuation, the covariance operator norm
in Section 3 is at most $C_R\sqrt{D_n}$ even for unbounded $f$.
Indeed for any unit direction the corresponding projected function
has $L^2$ norm at most one and sup norm at most $\sqrt{D_n}$, so its
second moment under $f$ is bounded by Cauchy–Schwarz. This replaces
the scaled variance bound by $O_R(r^{-1/2+o(1)}+n^{-1}r^{o(1)})$,
still sufficient after summation over the collection.

In the score use the common centering $2\nu_n P_{V_0}f$ in place of
$2\nu_n f$. The linear fluctuation now involves
$d=P_{V_0}f-P_V f$, with $\|d\|_2\le C_R(L/r)^\beta$. For $t>1/2$
the earlier bound applies by Sobolev embedding. For $0<t\le1/2$,
$$
 \|P_V f\|_\infty\le C_R r^{1/2-t}(\log(en))^{c_s}
$$
after enlarging the exponent. To see this, coarsen the given mesh
by recursively halving consecutive blocks of cells by count until
the leaves are single cells, reading the resulting nested partitions
from coarse to fine. At a level with about $k$ spans the maximum
width is $O(L^2/k)$ and the minimum is at least $c/(k L^2)$.
The inverse estimate is therefore $C\sqrt k$ times a power of $L$.
Successive projections differ in $L^2$ by at most $C_R (L^2/k)^t$
by the coarser mesh bound. Apply the inverse bound in the finer
space and sum over the logarithmically many levels. This proves the
display, also for $V_0$. Thus
$$
 \operatorname{Var}(r^{2\beta}\nu_n d)
 \le r^{2t-1}\|f\|_2\|d\|_2\|d\|_\infty
 \le C_R r^{-1/2+o(1)} .
$$
The diagonal trace fluctuation remains bounded as in Section 3.
Consequently both centered score and scaled loss are uniformly within
$o_{L^1}(1)$ of $C_V$, even after taking the maximum over grids.
Comparison with $V_0$ proves the assertion. In particular the same
estimator is minimax in rate at $t=s$ and sharp in the fixed-density
sense there.

## 4. What the selected knots learn

In the rest of the proof $V=\widehat V$ and $W$ is its auxiliary
refinement. Put $J_x(z)=C_sD(x)^2 z^{-2s}+f(x)z$ and let $j_*(x)$
be its pointwise infimum. By (9),
$$
 \limsup_n\mathbb E\!\int[J_x(Q^+)-j_*(x)]\,dx
 \le\epsilon\|f\|_\infty,\qquad
 \limsup_n\mathbb E(A_V-A_W)\le\epsilon\|f\|_\infty .
 \tag{11}
$$
On $f>0$ write $a=a_f(x)$. If $z/a$ is outside
$(1-\eta,1+\eta)$, $0<\eta<1$, then
$f|z-a|\le C_\eta[J_x(z)-j_*]$. Indeed divide by $fa$ and use
the strictly positive gap of $v+v^{-2s}/(2s)$ away from 1, with
linear growth at infinity. When $a=0$ the inequality holds directly.
Inside this interval $f|z-a|\le\eta f a$. Apply (11), use
$|Q-Q^+|\le\epsilon$, and send $\epsilon$ and then $\eta$ to zero.
This proves the stronger conclusion
$$
 \mathbb E\int_{\{f>0\}} f|Q-a_f|\to0 .
 \tag{12}
$$
Restrict first to $f\ge\delta$ and then let $\delta\downarrow0$ for
convergence in measure on $\{f>0\}$. A positive minimum gives
unweighted $L^1$ convergence. Since $\int Q=m/r$ and $Q$ has mass
$1/r$ in each cell, uniform continuity of continuous test functions
proves the count and weak convergence assertions of Theorem 4.

## 5. Projection for the learned design

Write $e_V=(I-P_V)f$. By nesting,
$r^{2s}\|e_V-e_W\|^2=A_V-A_W$. On $E_\delta$ the bound (8) gives
$$
 r^{2s}\|\mathbf1_{E_\delta}e_W\|^2
 \le C\int_{E_\delta} D^2 (Q^+)^{-2s}+o_\epsilon(1)
 \le C'\left(\int_{E_\delta}j_*+J(Q^+)-J_*\right)+o_\epsilon(1).
$$
The constants outside the remainder are independent of $\epsilon$.
Use (11) and send $\epsilon$ to zero. For $\xi_V$ use (7) and the
maximum argument of Section 3 with $b=\mathbf1_{E_\delta}$, then
(12). The integrable functions $j_*$ and $f a_f$ are defined as zero
on $\{f=0\}$. Consequently
$$
 \lim_{\delta\downarrow0}\limsup_n
 \mathbb E\, r^{2s}\|\mathbf1_{E_\delta}(\widetilde f_V-f)\|^2=0 .
$$

On $f>\delta$, the sampling error satisfies
$\|\xi_V\|_\infty\le\sqrt{D_n}\|\xi_V\|_2=o_P(1)$ by (10).
The exceptional event $\|\xi_V\|_\infty>\delta/2$ contributes $o(1)$
to expected scaled loss by uniform integrability. On its complement
the negative part of $\widetilde f_V$ is bounded there by
$|e_V-e_W|+(e_W-\delta/2)_+$. For fixed $\epsilon$ the second
term has scaled squared norm tending uniformly to zero: by (8)
$r^s e_W$ is within $o(1)$ in $L^2$ of a function bounded in absolute
value by $C_\epsilon |D_B|$. The squares $D_B^2$ are uniformly integrable
since $D_B\to D$ in $L^2$. Use (11) for the first term and send
$\epsilon$ to zero. Together these imply
$\mathbb E r^{2s}\|(\widetilde f_V)_-\|^2\to0$.

For any raw fit $v$ of mass one, $v_+/\int v_+$ is a density and
$$
 \|v-\Pi_{\mathcal D}v\|\le
 \|v-v_+/\textstyle\int v_+\|
 \le(1+\|f\|_2)\|v_-\|_2+\|v-f\|_2\|v_-\|_2 .
$$
Indeed $\int v_+-1=\int v_-\le\|v_-\|_2$ and
$\|v_+\|\le\|f\|+\|v-f\|$. Thus the scaled change is $o_P(1)$.
The squared loss after projection is bounded by the raw squared loss,
so uniform integrability proves the projected $L^1$ assertion. $\square$

## Fixed-grid projection

This section concerns a **fixed** continuous positive intensity $q$
and the designs of Theorem 3. Write $Z=\{f=0\}$, $A=\{f>0\}$ and
$$
 b(x,z)=D(x)q(x)^{-s} B_s(z)/s!,\quad 0\le z\le1 .
$$
Let $\tau$ be the unique nonnegative solution of
$$
 \tau=\int_Z\int_0^1(\tau+b(x,z))_+\,dz\,dx.
 \tag{13}
$$
The right side is Lipschitz with constant $|Z|<1$. The projected
scaled MISE has limit
$$
 \boxed{\displaystyle
 \int f q+\int_A C_s D^2 q^{-2s}
 + |A|\tau^2+\int_Z\int_0^1(-b(x,z)-\tau)_+^2\,dz\,dx .}
 \tag{14}
$$
This gives equality with the raw limit if $D=0$ almost everywhere
on $Z$. For local differential operators annihilating constants this
holds because an absolutely continuous function has derivative zero
almost everywhere on each level set. Apply this successively to the
Sobolev derivatives. In general (14) is at least $J_*$ by minimizing
the first two terms pointwise on $A$. Its infimum over $q$ equals
$J_*$ by the upper bound from projection and the raw infimum.

**Proof.** Let $z_r(x)$ denote relative position in the containing cell.
For these grids
$$
 r^s (I-P)f=b(x,z_r(x))+o_{L^2}(1).
$$
Indeed for smooth polynomial-coordinate targets the continuous-intensity
construction in the [spline proof](spline-knots.md) produces that
residual up to negligible norm. The leading norm agrees with the best
one, so Pythagoras proves the assertion for the projection. Extend by
smooth approximation in $H^s$ with the same initial traces, and use
the compact transfer and boundary estimates in (8), which require
only comparable widths at this step. Integrals of the first and second
powers of the positive parts of $\pm b(x,z_r)+c$, on either $Z$ or
$A$, converge to integrals averaged over $z$ for each fixed $c$.
For continuous coefficients and continuous test weights this follows
by freezing them on each cell. Approximate $D$ in $L^2$ and the
indicators in $L^1$ after bounding the coefficients, using
Cauchy–Schwarz for the squares. In particular the mean of the oscillatory
residual on $Z$ tends to zero.

For fixed $q$, (7) still controls noise on $Z$: break into
$O(\sqrt r)$ blocks of consecutive cells of lengths $O(1/\sqrt r)$,
using that $Q\to q$ uniformly. The expectation of the scaled squared
noise there tends to zero by shrinking $\delta$. The full scaled
squared noise converges in $L^2$ to $\int f q$ by Section 3 and
the unscaled noise tends uniformly to zero in probability by the
inverse bound. Put $v=\widetilde f_V$ and $u=r^s(v-f)$. Thus
$\int_A u=o_P(1)$ since $\int u=0$. For any fixed $c\ge0$,
$$
 \|(c-r^s v)_+\mathbf1_A\|_2=o_P(1).
$$
On $f>\delta$ use the vanishing unscaled sup norm of the noise and
the uniformly integrable squared scaled bias. On $0<f\le\delta$
use the same integrability and the localized noise bound just proved,
then shrink $\delta$. The conclusion is uniform for bounded $c$ by
monotonicity.

The mass equation for the projection shift $\lambda$ is
$r^s\lambda=\int(r^s\lambda-r^s v)_+$. For each fixed $c$ the right
side evaluated at $c$ tends in probability to the right side of (13),
by the estimates above on $A$ and $Z$. The difference between the
left and right sides is increasing, so bracketing the root gives
$r^s\lambda\to\tau$ in probability. On $A$ the scaled error after
projection is $u-\tau+o_{L^2(dx)}(1)$ in probability. The cross term
vanishes because $\int_A u=o_P(1)$. On $Z$ it is
$(-b(x,z_r)-\tau)_+$ up to the same error. Combine the raw loss
limit, the oscillation averages and uniform integrability from
Section 3 to get (14). $\square$

### A nonlocal check

Take $G(x)=x_++3x_+^2$, $\mathcal A=\operatorname{span}\{1\}$,
$q=1$ and $f(x)=24(1/2-x)_+^2$. This is an $H^2$ density. The
residual equation is $D+6JD=f''-6f'(0)$ with $J$ integration from zero.
Thus
$$
 D(x)=192e^{-6x}-48\mathbf1_{\{x>1/2\}}e^{-6(x-1/2)}.
$$
In particular it does not vanish on the zero half of the interval.
The [population check](../sim/sobolev_check.R) fits the original translates
by QR, then projects the fitted function onto densities. It compares
the scaled deterministic bias and shift against (13)–(14). No random
sampling is used in this part, so the variance term $1$ is omitted.

| Intervals | Scaled shift | Raw scaled squared bias | Projected scaled squared bias |
|---:|---:|---:|---:|
| 16 | 0.18779 | 4.71838 | 4.55946 |
| 64 | 0.15581 | 4.47382 | 4.37295 |
| 256 | 0.14744 | 4.43644 | 4.35148 |
| Predicted limit | 0.14473 | 4.42670 | 4.34714 |
