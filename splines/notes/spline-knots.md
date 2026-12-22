# Knot allocation beyond histograms

[Histogram specification](fancy-histogram.md) · [phorogram definitions](phorograms.md) ·
[shared implementation](../sim/spline_knots.R) · [linear checks](../sim/spline_knots_check.R) ·
[quadratic checks](../sim/quadratic_check.R) · [paired simulations](spline-study.md)

Work on $[0,1]$. This note derives an allocation for maximally smooth
polynomial splines and their smooth changes of coordinate. It gives a
count-based construction with sample reuse. The new arguments are written
mathematics. No priority claim or empirical performance claim is intended.

## 1. One criterion for several spaces

**Definition 1 (fit).** Given a knot space $V$ containing constants, use
the empirical least-squares fit $\tilde f$ and optionally project it onto
all densities by $\hat f=(\tilde f-\lambda)_+$ with integral one. For
fixed knots write $K_V(x,x)=\sum_i e_i(x)^2$ in any orthonormal basis.
Pythagoras and the variances of empirical coefficients give
$$
 \mathbb E\|\tilde f-f\|^2
 =\|(1-P_V)f\|^2+
 \frac1n\left(\int f K_V-\|P_V f\|^2\right).
$$
The projection correction cannot increase loss. With data-selected knots
the pathwise decomposition still holds, but the displayed expectation
requires a uniform argument.

**Proposition 1 (allocation principle).** Suppose a family of spaces admits
a leading squared approximation cost $b_f(x)h^{2s}$ and sampling cost
$\nu f(x)/(nh)$ per unit length on locally regular grids, with $\nu>0$
effective degrees of freedom per cell. Let $r=n^{1/(2s+1)}$ and
$q=1/(rh)$. Then the scaled cost and pointwise minimizer are
$$
 J(q)=\int\{ b_f/q^{2s}+\nu f q\},\qquad
 a=\left(\frac{2s b_f}{\nu f}\right)^{1/(2s+1)},\qquad
 \inf J=\frac{2s+1}{2s}\int \nu f a .
$$
Differentiate the strictly convex integrand wherever both coefficients
are positive. Interpret the infimum by limits elsewhere and take $a=0$
when both vanish. Use clipping to avoid infinite or zero design widths.
These formulas only apply once the two leading costs have been proved.

**Definition 2 (spline family).** Fix an integer $s\ge1$ and an increasing
$C^{s+2}$ bijection $y=u(x)$ of $[0,1]$ with $u'>0$. Use splines of
degree $s-1$ in $y$ with simple interior knots and continuity through
order $s-2$ (no constraint for $s=1$). All losses and inner products
are in physical $dx$. Write
$$
 F(y)=f(u^{-1}y),\qquad J_u(y)=u'(u^{-1}y),\qquad
 \mathcal L_{s,u} f(x)=u'(x)^s F^{(s)}(u(x)).
$$
In particular $F$ is a height, whereas $g=F/J_u$ is the density of $Y$.
The distinction matters in both pilot and fit.

Let $B_s$ be the Bernoulli polynomial defined by $B_0=1$,
$B_j'=j B_{j-1}$, $\int_0^1 B_j=0$ for $j\ge1$. Set
$C_s=\int_0^1 (B_s/s!)^2$. These constants arise from the continuity
conditions between successive pieces.

| Space in physical $x$ | $s$ | $\mathcal L_{s,u} f$ | $C_s$ | Optimal intensity per $n^{1/(2s+1)}$ |
|---|---:|---|---:|---|
| Histogram | 1 | $f'$ | $1/12$ | $(f'^2/(6f))^{1/3}$ |
| Continuous linear spline | 2 | $f''$ | $1/720$ | $(f''^2/(180f))^{1/5}$ |
| Continuous pieces $a+b e^{-x}$ | 2 | $f''+f'$ | $1/720$ | $((f''+f')^2/(180f))^{1/5}$ |
| Quadratic spline with continuous first derivative | 3 | $f'''$ | $1/30240$ | $(f'''^2/(5040f))^{1/7}$ |

Take $u=x$ or $u=(1-e^{-x})/(1-e^{-1})$. In our [one-sided notation](smooth-phorograms.md)
use $G(t)=t_+^{s-1}$ for $s\ge2$ or $G(t)=(1-e^{-t})^{s-1}$
on $t\ge0$ and zero elsewhere, with initial powers of $u$ through $s-2$
and a knot at zero. This follows from
$u(x)-u(t)=e^{-t}(1-e^{-(x-t)})/(1-e^{-1})$. For general $u$ the
space need not be a translate family. The warped linear identity is
$\mathcal L_{2,u}f=f''-(u''/u')f'$. It vanishes on every exact
piece. For a density proportional to $1+e^{-x}$, ordinary linear splines
see curvature everywhere, while the exponential space already contains
the target with one piece.

## 2. Theorem for deterministic and learned designs

**Theorem 1.** Let $f$ be a fixed $H^{s+1}$ density on $[0,1]$, possibly
vanishing. For any fixed continuous positive physical intensity $q$, use
$m=\max(1,\operatorname{round}(r\int q))$ equal-$q$-mass cells. Then
$$
 r^{2s}\mathbb E\|\tilde f-f\|^2
 \longrightarrow \int_0^1\left\{
 \frac{C_s|\mathcal L_{s,u} f|^2}{q^{2s}}+f q\right\}\,dx. \tag{1}
$$
The infimum of these limits is
$$
 \mathcal C=\frac{2s+1}{2s}\int f a,\qquad
 a=\left(\frac{2s C_s|\mathcal L_{s,u}f|^2}{f}\right)^{1/(2s+1)}.
$$
For $s=1,2$ this is also the limit of the scaled infimum over **all**
deterministic interval grids for the raw empirical fit. For $s\ge3$ we
make only the design-class claim. The count construction below satisfies
$r^{2s}\|\tilde f-f\|^2\to\mathcal C$ in $L^1$, using the entire sample.
The count construction has the same limit after projection onto
densities, including at densities with zeros. A zero constant gives
an additive limit. The unrestricted lower bound concerns raw fits only.

**Definition 3 (one sufficient count construction).** This gives a common
proof and a concrete prototype. The [recommended histogram](fancy-histogram.md)
uses its own more extensively tested pilot with the same $H^2$
assumption at $s=1$.

1. Set $B=\max(1,\operatorname{round}(n^{1/(2s+3)}))$,
   $\epsilon=1/\log(en)$. Use $B$ equal base cells in $y$. On each choose
   $\ell\in\{1,2,4,8\}$ by any rule based on the counts in $8B2^s$
   equal subcells. Use $\ell$ equal pilot windows inside this base cell.
2. On a pilot window of length $H=1/(B\ell)$ use $2^s$ equal subcells
   with midpoints $y_i$ and counts $N_i$. Put $P_i=J_u(y_i)N_i/n$,
   $w_0=(1)$, $w_{j+1}=(-w_j,w_j)$, $d_0=1$, $d_{j+1}=2^{j+2}d_j$.
   Use
   $$
   \hat F=\sum_i P_i/H,\qquad
   \hat D=d_s\sum_i w_{s,i}P_i/H^{s+1}.
   $$
   With $y_c$ the window center take the step intensity **in $y$**
   $$
   v=\operatorname{clip}_{[\epsilon,1/\epsilon]}
    \left(\frac{2s C_s\hat D^2}{(\hat F+\epsilon)J_u(y_c)}
    \right)^{1/(2s+1)} .
   $$
   Indeed $q(x)=J_u(y)v(y)$, so a physical knot density must be divided
   by the Jacobian before taking quantiles in $y$.
3. Use $m=\max(1,\operatorname{round}(r\int v\,dy))$ equal-$v$-mass
   cells in $y$. Fit in $dx$ using all observations. Only knot selection
   is count-based. Continuous splines require within-cell basis sums for
   the fit. The prototype uses banded Gram solves and inserts zero
   crossings when projecting onto densities.

**Definition 4 (sliding variant).** Keep the same count tree and scan.
At each selected resolution use every window of $2^s$ consecutive
subcells in the domain, sliding by one subcell. For each subcell replace
$\hat F,\hat D^2$ by the averages of these quantities over all windows
containing it. Evaluate $J_u$ at the subcell center. Only the level
selected for its base cell contributes to the final field. This averages
*after squaring* to limit cancellation when a derivative changes sign.
The construction still uses only the original counts. It introduces no
bandwidth or threshold. If the base grid has only one cell and stays
coarse, there is only one window, so this variant cannot resolve more
structure then.

**Corollary.** Theorem 1 applies also to Definition 4. The number of
windows remains $O_s(B)$ and the uniform pilot bound in Section 3 holds
at every point of every overlapping window. Squaring the bounded
derivative estimates and averaging preserves the error order for the
squared derivative, including on one-sided boundary windows. The design
is constant on at most $8B2^s$ subcells of comparable lengths.
The same count vector determines it. These are all the ingredients
used in the proof below.

### Proof of the design expansion

We give the details because independently projecting each cell would
generally discard the effect of continuity for degree two and higher.
Write $\rho=1/J_u$, so $dx=\rho\,dy$. Bounds in either norm are
equivalent. Work first with piecewise constant $v$ on $O(B)$ pilot
windows of lengths comparable to $1/B$, taking values in
$[\epsilon,1/\epsilon]$. The following estimates are uniform over such
designs. Here $B/r$ tends to zero polynomially.

**Approximation on a run.** Consider consecutive uniform cells of length
$h$ in $y$ and a target with constant $s$th derivative $d$ on the run.
On each cell subtract from the target
$$
 e(y)=d h^s B_s((y-y_i)/h)/s!
$$
where $y_i$ is its left edge. The remainder is a spline since the
highest polynomial term cancels and $B_j(0)=B_j(1)$ for $j\ge2$.
This last identity follows by integrating $B_j'$. The unweighted
squared residual is $C_s d^2 h^{2s}$ times the run length.

The squared best error differs from this quantity by at most
$O_s(d^2 h^{2s+1})$ even if we require matching target derivatives
through order $s-2$ at both outer endpoints of a sufficiently long run.
For the lower bound, integrate $e$ against an arbitrary run spline
$z$ by parts $s$ times on every cell. Use as $s$-fold primitive the
rescaled $d h^{2s}(B_{2s}(t)-B_{2s}(0))/(2s)!$, $t=(y-y_i)/h$.
It vanishes at knots, so the jumps of $z^{(s-1)}$ contribute nothing.
All other interior terms cancel by continuity. The end contributions
are bounded by $C|d|h^{s+1/2}\|z\|_2$ since a degree-$(s-1)$ polynomial
has endpoint derivatives of order $j$ bounded by $C h^{-j-1/2}$
times its cell norm, by rescaling a finite-dimensional space.
The squared projection of $e$ onto the run space is thus
$O(d^2h^{2s+1})$. For the matching upper bound adjust the spline on
the first and last $s-1$ cells. The functions $(j-t)_+^{s-1}$ for
$j=1,\ldots,s-1$, with $t$ distance inward in cell units, span the
endpoint jets of orders $0,\ldots,s-2$ by the Vandermonde determinant.
The needed scaled jets are $O(|d|h^s)$, so the adjustment costs
$O(d^2h^{2s+1})$ including its cross term on these cells. For $s=1$
no adjustment is needed.

**Regularity.** The smooth change of variable preserves $H^{s+1}$,
so $F$ and $g=F/J_u$ belong to $H^{s+1}$. In one dimension their
derivatives through order $s$ have continuous representatives. For
$v=F^{(s)}$ or $g^{(s)}$,
$$
 |v(y)-v(z)|\le |y-z|^{1/2}\|v'\|_{2,[y,z]}\quad(y<z).
$$
Thus a half-power modulus suffices for uniform pilot estimates, and
summing squared local errors recovers a full power in $L^2$.

**Assembly.** Cells crossing pilot boundaries occupy $O(B\log n/r)$
length. Each other run has length $O(1/B)$ and contains a diverging
number of cells. Replace $F$ by a function $F_0$ with the same initial
jets and $s$th derivative constant at a representative value of $F^{(s)}$
on each run and zero on crossing cells. Integrate this derivative $s$
times. On each run $I$ the squared top-derivative error is at most
$|I|^2\|F^{(s+1)}\|_{2,I}^2$ by the preceding bound. On crossing
cells use boundedness of $F^{(s)}$. Thus
$$
 \|F-F_0\|_{H^s}=O(B^{-1}+\sqrt{B\log n/r}).
$$
The [mesh approximation bound](phorogram-theorem.md) for polynomial
splines in $y$ makes the difference of scaled root biases at most
$O((\log n)^s(B^{-1}+\sqrt{B\log n/r}))$. It remains negligible after
squaring since either scaled root bias is $O((\log n)^s)$.
On crossing cells $F_0$ is exactly a polynomial of degree at most $s-1$.
Use the adjusted run approximants between them for the upper bound and
independent run fits for the lower bound. Freezing $\rho$ and $F^{(s)}$
on the runs costs $O((\log n)^{2s}/B)$ in total after scaling by
the Lipschitz bound for $\rho$ and the summed $L^2$ estimate above.
The total endpoint
and omitted crossing terms are $O(B(\log n)^{2s+1}/r)$. On full cells
$h=\alpha/(rv)$ with $|\alpha-1|=O(\log n/r)$ by rounding. We obtain
$$
 r^{2s}\|(1-P_V)f\|^2=
 \int C_s |F^{(s)}|^2 \rho\,v^{-2s}\,dy+o(1). \tag{2}
$$

**Variance trace.** On each pilot window consider the full restricted
spline space, allowing breaks at its endpoints, and its subspace with
zero endpoint jets of orders through $s-2$. Their direct sums bracket
$V$ by inclusion. The local dimensions differ from the number of full
cells by $O_s(1)$ since each new interior knot adds one dimension.
The trace of multiplication by $f\ge0$ increases under space inclusion
(extend an orthonormal basis). On each window bound it by the local
extrema times dimension. The total error divided by $r$ is
$O(B/r+\log n/B+\log^2 n/r)$ including rounding. The term
$\|P_V f\|^2/r$ vanishes. Thus the scaled fixed-grid sampling risk is
$\int Fv\,dy+o(1)$.

**Continuous fixed intensities.** For completeness, in (1) the cells
need not be exactly equal on runs. In $y$ their lengths are comparable
to $1/r$, and ratios of neighbors tend uniformly to one by continuity
of $v=q/J_u$. Put $d_i=F^{(s)}(y_i)$, and replace $F$ by its integrated
step derivative as above, now taking $d_i$ on each cell. The mesh bound
again controls this change. The same cell residual $e_i$ gives a
piecewise polynomial approximant whose jet mismatches of order $j$
at internal knots are $o(r^{j-s})$ uniformly. Correct each mismatch
to its right on at most $s-1$ cells using the endpoint functions above
with the actual next knot distances in scaled units. The Vandermonde
inverses are uniformly bounded. Near the right boundary extend by
fictitious equal cells and restrict back. Corrections have bounded
overlap and total norm $o(r^{-s})$. For the lower bound integrate the
uncorrected residual against a spline as above, freezing $\rho$ per
cell. Interior primitive terms multiplying $z^{(j)}$ have mismatches
$o(r^{-(s+1+j)})$ for $j\le s-2$. The endpoint inverse bound and
Cauchy–Schwarz over $O(r)$ knots give $o(r^{-s})\|z\|_2$ in total.
Outer endpoint terms are $O(r^{-s-1/2})\|z\|_2$. The error from freezing
the weight is $o(r^{-s})\|z\|_2$ as well. Thus the residual of the
corrected approximant has negligible projection and (2) follows by
Riemann sums. The same trace sandwich on $o(r)$ shrinking blocks
gives the variance. Changing variables proves (1). Clipping the
pointwise minimizer to $[1/L,L]$ and continuous approximation in
$L^1((f+|\mathcal L_{s,u}f|^2)dx)$ proves the infimum claim.

**Unrestricted lower bound for $s=2$.** Fix a coarse partition in $x$
and write $f_-$ for the infimum of $f$ on each block. On arbitrary fine
designs the trace is at least the sum of $f_-$ times the number of
whole cells contained in each block, less $O(\#\text{blocks})$.
Indeed use local splines supported on these cells, with zero outer
values. Charging the crossing cells by their lengths times their
intensity costs at most another $O(\#\text{blocks})$ in the unscaled
trace. Thus scaled variance is bounded below by $\int f_- Q+o(1)$
for fixed blocks, $Q=1/(r h_x)$ using physical widths.
For bias relax continuity and fit each cell separately. At every interior
point where $\mathcal L_{2,u}f\ne0$, bounded scaled risk forces the
containing cell to shrink, since a persistent one-sided interval would
have positive distance from $\operatorname{span}(1,u)$. The independent
cell squared error divided by its physical length to the fifth power
tends to $|\mathcal L_{2,u}f|^2/720$ by Taylor expansion in $y$ and
continuity of the Jacobian. Here $B_2/2$ is orthogonal to both constants
and lines, so the single-cell constant agrees with the run constant.
Minimize the sum of this cell coefficient divided by $Q^4$ and $f_-Q$
pointwise. Fatou and then shrinking the coarse blocks prove the lower
bound. For $s=1$ use the [histogram result](optimal-placement.md).
For $s\ge3$ independent cells can have a smaller constant, so this
argument would be insufficient.

## 3. Why the learned design works

**Pilot error.** On all finitely many pilot scales simultaneously,
binomial Bernstein and a union bound give failure probability $O(n^{-L})$
for arbitrary fixed $L$ and errors
$$
 |\hat F-F|+|\hat D-F^{(s)}|
 =O(B^{-1/2}+\sqrt{B^{2s+1}\log n/n})=:\delta_n
$$
uniformly on the windows, with constants depending on $f,u,s,L$.
Indeed $\mathbb E[N_i/n]$ integrates $g=F/J_u$ over a subcell of
length $d=H/2^s$. The weighted expected subcell heights are midpoint
samples of $J_u(y)d^{-1}\int_{-d/2}^{d/2}g(y+t)\,dt$. Its derivatives
through order $s$ differ from those of $F$ by $O(d^{1/2})$ on the range
of midpoints, by the product rule and the half-power modulus for $g^{(s)}$.
The signed stencil is a
product of forward differences at distances $H/2,H/4,\dots,H/2^s$,
divided by their product, since $d_s=2^{s(s+3)/2}$. It therefore averages
the $s$th derivative over points of the window. Replacing it by
$F^{(s)}$ at any point of the window costs $O(H^{1/2})$.
The sampling term comes
from multiplying the height error by $O(B^s)$. Nothing requires pilot
selection to be independent of these counts.

Compare $v$ with the same formula using true $F,F^{(s)},J_u$ pointwise.
Their uniform difference is $O((\delta_n/\epsilon^2)^{1/(2s+1)})$,
which vanishes even after multiplication by any fixed power of $\log n$.
This controls both terms of (2) and the variance by the floor. The true
regularized field has inactive upper cap eventually. Its bias integrand
is bounded by a constant times
$|F^{(s)}|^{2/(2s+1)}(F+\epsilon)^{2s/(2s+1)}$, and its variance
integrand by a constant times
$F\epsilon+F^{2s/(2s+1)}|F^{(s)}|^{2/(2s+1)}$.
Both converge to the optimal integrands a.e., including flat regions.
On a zero set of positive measure the derivatives vanish almost everywhere
by successive differentiation at accumulation points. Dominated
convergence proves the deterministic cost limit on every good outcome.

**Full-sample sampling lemma.** The count vector takes at most
$(n+1)^{8B2^s}$ values. For each possible deterministic grid let $e$
be an orthonormal basis vector and $Y_i=e(X_i)-\mathbb E e(X_i)$.
Write $D_0=C r\log(en)$. On each cell polynomial norm equivalence in
$y$ gives $\sup_x\|e(x)\|^2\le D_0$ by the squared evaluation norm and
the deterministic minimum width. Also
$\|\operatorname{Cov}(Y_i)\|_{\rm op}\le\|f\|_\infty$ and
$\mu=\mathbb E\|Y_i\|^2\le D_0$ after enlarging $C$.

Here is a direct uniform concentration argument. Write
$S_j=\sum_{i\le j}Y_i$. The martingale $\|S_j\|^2-j\mu$ has differences
$2\langle S_{j-1},Y_j\rangle+\|Y_j\|^2-\mu$. Stop after first passing
$\|S_j\|^2>2nD_0$. Before stopping, including the crossing increment,
absolute increments are at most $b=C\sqrt n D_0$ and the sum of
conditional variances is bounded by $V=C n^2 D_0$ using the operator
bound. For $|\theta|\le1/b$ expand the exponential of a centered
increment and bound its conditional expectation by
$\exp(C\theta^2\mathbb E_{j-1}[\Delta_j^2])$. Iteration and Markov
with both signs give deviations $O(\sqrt{Vt}+bt)$ with failure
$2e^{-t}$. Take $t=C_L B\log(en)$ and union bound over grids.
The deviation is $o(nr)$ since $B/r$ tends to zero polynomially.
Consequently the process never stopped on the good event, since a
crossing would leave the stopped martingale above $nD_0$.
Thus simultaneously
$$
 n\|\tilde f-P_V f\|^2=\mu+o(r).
$$
The grid chosen using these same observations is covered. The evaluation
bound gives polynomial loss on exceptional samples. Together with (2)
and pathwise orthogonality this proves $L^1$ convergence.

Projection can only reduce loss. When $\min f>0$, uniform consistency
on good events makes it inactive eventually. Indeed on each cell apply
the same inverse bound to the fit minus a local constant matching $f$
there. This gives a uniform error bounded by
$C\sqrt{D_0}\|\tilde f-f\|_2+C\,\mathrm{mesh}=o(1)$.
The same argument applies to the deterministic positive designs
using the single-space concentration bound above.

**Projection for the count pilots at zeros.** For fixed $\delta>0$
write $E=\{f\le\delta\}$. We show that the scaled squared error on $E$
vanishes in expectation in the successive limits $n\to\infty$ and
$\delta\downarrow0$. For the bias, the repaired approximant to $F_0$
in the assembly argument achieves the projection error up to
$o(r^{-2s})$ in squared norm. By Pythagoras its residual differs from
the projection residual for $F_0$ by $o(r^{-s})$ in norm. Replacing
$F_0$ by $F$ in the projection residual also costs $o(r^{-s})$ by the
mesh bound. Every run meeting $E$ lies in $\{f\le2\delta\}$ eventually
by uniform continuity. Summing just these runs bounds the scaled
squared bias on $E$ by the integral in (2) over $\{F\le2\delta\}$
plus $o(1)$. The pilot comparison and dominated convergence make this
vanish in the successive limits.

For the sampling error apply the sampling lemma after multiplying each
centered basis vector by the square root of the Gram matrix restricted
to $E$, a contraction. The scaled local sampling error is bounded by
$r^{-1}\operatorname{tr}(M_{\mathbf1_E}P_V M_f P_V)+o(1)$,
with $M$ denoting multiplication. Allow breaks at pilot boundaries to
get a direct sum $U$ over pilot windows. Replacing $P_V$ by $P_U$ costs
$O(B/r)$ since the nested projections differ by rank $O_s(B)$ and
all factors have bounded operator norm. Only windows meeting $E$
contribute. Dropping the indicator there and using the variance trace
calculation bounds this term by $\int_{\{F\le2\delta\}} Fv\,dy+o(1)$,
which vanishes in the same limits. Exceptional samples have negligible
expectation as before.

Outside $E$ the fit is positive on good events eventually by the sup
bound. Hence the scaled squared norm of its negative part tends to zero
in expectation. Normalizing the positive part gives a density within
$(1+\|\tilde f\|_2)\|(\tilde f)_-\|_2$ of the raw fit, since the raw mass
is one. The projection is at least as close. Its scaled change thus
vanishes in probability, and the raw scaled loss dominates the projected
one and is uniformly integrable. This proves the projected $L^1$ limit.

## 4. A budget for detecting a change in the highest pilot derivative

The [general split score](quarter-theory.md) applies with order $j=s$
to a degree-$(s+1)$ local density model. It compares one estimate of
the $s$th derivative with estimates on the two halves. Its reference
cutoff for $Z=D^2/T$ is
$$
 c_{s,n}=1+(2-4^{-s})(n-1)/(n+1).
$$
Here $D$ uses the signs $w_{s+1}$ on $2^{s+1}$ equal subcells and $T$
is the window count. Under any polynomial density of degree at most $s$
on that window the sign groups have equal mass by the forward-difference
identity, hence the same conditional fair binomial experiment. For
warped designs the scan is applied to $Y=u(X)$ and concerns its density
$g$, whereas the actual pilot reweights the counts to estimate $F$.

**Proposition 2 (selected cost).** For such a polynomial null on a fixed
window of length $H$ in the scanned coordinate, define three signs on
the $2^{s+1}$ subcells. Use $W$ for $w_s$ with each entry duplicated,
$R$ for two copies of $w_s$, and $V=(-w_s,w_s)$. For one observation
conditional on lying in the window set
$\beta=\mathbb E[RV]$, $\gamma=\mathbb E[WV]$,
$\Lambda=4^s\beta^2-\gamma^2$. Given $T=t>0$ and $|D|=|\sum V|$,
the expected increase in integrated squared derivative loss on splitting is
$$
 \frac{d_s^2 t}{n^2H^{2s+1}}
 \big[(4^s-1)+4^s Z+\Lambda(Z-1)\big]. \tag{3}
$$

**Proof.** Since the derivative is constant, exactness gives
$\mathbb E W=2^s\mathbb E R=\mu$. Given $V=\pm1$ the conditional
means of $W,R$ are $\mu\pm\gamma$ and $2^{-s}\mu\pm\beta$.
For a sign with conditional means $m\pm c$, its sum has mean
$tm+cD$ given the sign groups. The second moment after averaging over
both signs of $D$ is $t(1-m^2-c^2)+t^2m^2+c^2D^2$.
In units $d_s/(nH^{s+1})$, the coarse estimate is $\sum W$, the
average of child estimates is $2^s\sum R$ and their half-difference
is $2^s D$. Subtraction cancels the target and all $\mu$ terms after
sign averaging, giving (3). $\square$

As in the [histogram budget](quarter-budget.md), the relative cost of
a more extreme tail is largest at the largest feasible $\Lambda$, since
$(z-1)/((4^s-1)+4^sz)$ is increasing. Thus each order reduces to a
finite-dimensional extremum over nonnegative degree-$s$ polynomials
of fixed integral. This is a construction for the specified dyadic
contrast family. The extremality of central quarters among all balanced
groupings is special to the earlier problem.

**Corollary (eight cells for linear splines).** Take $s=2$.
The contrast signs are $(-,+,+,-,+,-,-,+)$. Rescale the window to
$[-1,1]$ and write its density up to scale as $a+bx+cx^2$.
The sign $RV$ is the right minus left half and $WV$ alternates at every
eighth. Both are odd, so $\beta=b/(2(a+c/3))$ and $\gamma=\beta/4$.
Nonnegativity at $\pm1/\sqrt3$ gives $\beta^2\le3/4$, attained by
$(1+\sqrt3 x)^2$. Hence $\Lambda_{\max}=765/64$. Multiplying (3)'s
bracket by 64 gives $195+1789Z$ exactly. The cutoff becomes
$(47n-15)/(16(n+1))$. With $A$ scanned windows and
$Z_t=(2\operatorname{Bin}(t,1/2)-t)^2/t$, use the most permissive
symmetric tail satisfying
$$
 Z>c_{2,n},\qquad
 A\,\mathbb E[(195+1789Z_t)\mathbf1_{Z_t\ge Z}]
 \le \mathbb E[(195+1789Z_t)\mathbf1_{Z_t>c_{2,n}}].
$$
Empty windows are ignored. The R implementation scans all sliding
eight-cell windows at resolutions $8B,16B,32B$, requesting multipliers
$2,4,8$ respectively on every touched base cell. As with the histogram,
the finite-sample cost prices hypothetical local derivative fits. Its
calibration for $g$ does not establish a risk improvement for $F$ or
for the merged spline fit.

**Corollary (sixteen cells for quadratic splines).** For $s=3$ use
$V=(-w_3,w_3)$ with $w_3=(-,+,+,-,+,-,-,+)$. The same budget works with
$$
 c_{3,n}=\frac{191n-63}{64(n+1)},\qquad
 W_3(z)=63-L+(64+L)z,\qquad L=59.02795704289747\ldots .
$$
Here $L$ is the exact worst-case $\Lambda$ for a nonnegative cubic,
specified below. Thus **the three orders need no separate test levels**.
For each, apply the preceding inequality with its own $c_{s,n}$ and
weight. The number of sliding windows is
$A=14B2^s-3(2^{s+1}-1)$. On the transformed scale this prices a split
for the density of $Y$, so using it for $F$ remains a modeling choice.

**Proof.** Normalize the null density to have mean one under the uniform
law on $[-1,1]$. The two signs $RV,WV$ are the half contrast and the
alternating contrast starting negative. Their moments against $x,x^3$
are respectively $(1/2,1/4)$ and $(1/16,127/2048)$, by direct integration.
Both annihilate even terms.

Every nonnegative cubic here is a sum of terms
$(1+x)(a+bx)^2$ and their reflections. Indeed the even nonnegative
polynomial $(1+z^2)^3 p((1-z^2)/(1+z^2))$ is a sum of squares of real
polynomials of degree at most three. Factor over the complex numbers,
taking half the multiplicity at real roots and one of each conjugate pair,
then take real and imaginary parts. Averaging the squares at $z,-z$
separates even and odd parts. Substituting back yields the claimed terms.
After normalization, feasible $(\beta,\gamma)$ therefore form the convex
hull of a curve and its negative. For $t=b/a$ (including infinity) the
curve is $(B(t),G(t))/M(t)$, with
$$
 M=1+2t/3+t^2/3,\quad B=1/2+t+t^2/4,\quad
 G=(1+2t)/16+127t^2/2048.
$$

We justify reduction to a single term since the objective is indefinite.
By reflection take a maximizer $(b_*,g_*)$ with $b_*\ge0$. At $t=1$
the half contrast is $7/8$, so $64b_*^2\ge48$ using $|\gamma|\le1$.
The maximizer must maximize the directional linear functional
$\beta-\delta\gamma$, $\delta=g_*/(64b_*)$, by differentiation along
segments. Here $|\delta|<1/50$. The reflected branch has
$\beta\le3/4$ since $3M/4+B>0$, as does the original branch for
$t\le0$ since $3M/4-B=1/4-t/2$. Both lose to $t=1$, as does infinity.
On the remaining branch the maximum of $(B-\delta G)/M$ occurs at
a unique ratio. Subtract the numerator from the maximal value times
$M$ to obtain a nonzero nonnegative quadratic with a double root.
Thus even a mixture at the maximum gives the same point of the curve.

It follows that $L=(64B^2-G^2)/M^2$ at the positive root
$t=2.560437400162078\ldots$ of
$$
 44728320+100630656t+33522048t^2-16787841t^3-5592363t^4=0.
$$
This polynomial is $2^{20} M^3$ times the derivative. Its coefficient
signs give exactly one positive root. Substitution into (3) proves the
weight. $\square$

## 5. What is implemented and what remains open?

~~~r
source("sim/quarter_hist.R")
source("sim/spline_knots.R")
p <- spline_fit(x, "linear")
e <- spline_fit(x, "exponential")
q <- spline_fit(x, "quadratic", pilot_mode="sliding")
h <- spline_fit(x, "histogram")
spline_density(e, seq(0,1,length.out=101))
~~~

Use the evaluator for every family. In particular quadratic heights
between knots require the stored polynomial coefficients. For fixed
physical knots pass the full vector including 0 and 1 as the knots
argument. The default pilot mode is aligned. The histogram option is
the shared-rule experiment. Keep using quarter_hist for the banked
histogram. See the [paired results](spline-study.md).
The powers of the pilot and final sizes follow from
the loss balances. The pilot multiplier, base alignment, clip schedule,
window dictionary, one-decision budget and projection convention are
choices. The spline prototype deliberately uses a simpler derivative
estimate and regularizer than the recommended histogram.

Run Rscript --vanilla sim/spline_knots_check.R. This independently
enumerates eight-bin multinomial experiments, checks the conditional
budget by direct summation, verifies projection mass, compares against
dense Gram fits integrated numerically, and checks the $1/720$ constant.
These are implementation and calculation checks, without formal proof
verification. Run Rscript --vanilla sim/quadratic_check.R for the
sixteen-cell analogues, the continuous first derivative, the cubic bias
constant and agreement with an independent B-spline design matrix.

**Quadratic fit.** On span $i$ of width $h$ with neighbors of widths
$h_-,h_+$ (zero at a missing neighbor), put $z=(x-t_i)/h$.
The three active open quadratic B-splines on the span are
$$
 L=\frac{h(1-z)^2}{h_-+h},\quad M=1-L-R,\quad
 R=\frac{hz^2}{h+h_+}.
$$
Thus the empirical right side uses two local moment sums and a count.
Integrating the six products gives the three bands of a symmetric
pentadiagonal matrix. Elimination takes linear work in the number of
spans. For each trial shift, split at real interior roots and integrate
the positive pieces by Simpson's identity, exact for quadratics. Solve
the monotone mass equation in one dimension. This projects onto all
densities, so a new zero crossing may break derivative continuity in
the final curve. The raw quadratic fit is $C^1$.

For the smooth one-sided class of the [rate theorem](phorogram-theorem.md),
the [fixed-design extension](phorogram-null-spaces.md) identifies the
residual and variance trace by comparison with ordinary splines. The
residual may be nonlocal. The [general plug-in theorem](phorogram-plugin.md)
gives a block count construction for that class with the same $H^{s+1}$
assumption. The [ordinary Sobolev theorem](ordinary-sobolev.md)
also gives a separate penalized selector at $H^s$.
Unbounded spline supports and unrestricted
optimality at higher degrees remain separate questions.
