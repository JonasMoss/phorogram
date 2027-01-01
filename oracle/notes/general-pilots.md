# How good must a pilot be?

**Working proof, awaiting review.** The question here is joint attainment
on a known compact interval. The inputs are [attainment, Theorem 1](attainment.md)
and the [compact oracle risk argument](one-rule.md#2-the-bandwidth).
For the cross-validated linear spline of section 4 the risk, the count and the contents are all
in Lean for every nonuniform $f\in H^1[0,1]$ (`data_driven_count` in
[SharpCount](../lean/SharpCount.lean), almost surely `data_driven_ae` in
[SplineSure](../lean/SplineSure.lean)). For the other pilots the conclusions below are
conditional on the two inputs.

The simplest recipe is to estimate the density by any method that beats
the histogram's squared error rate. Project that estimate once onto
continuous linear splines with about $n^{1/3}$ intervals. Fit the
histogram to the result. **The spline knots constrain only the pilot.**
Often one can omit the projection. Sections 2 and 3 give direct tests,
and sections 4 and 5 give a data-driven rule.

**For example**, on $[0,1]$ take an ordinary cubic spline projection
density estimate on $J$ equal intervals. Choose $J$ by the leave-one-out
criterion in section 4 among powers of two in $[n^{1/6},n^{1/3}]$.
Fit the free-knot histogram to that spline on the same sample. The claim
is oracle expected risk, count and contents for every fixed nonuniform
$H^1$ density, with count and contents in probability. For $H^2$ one can
simply take $J\asymp n^{1/5}$.

## 1. What the histogram uses

Let $f$ be a fixed nonuniform density in $H^1[0,1]$, possibly zero or
flat on subintervals. Take $X_1,\ldots,X_n$ i.i.d. from $f$ and write $d=n^{-1/3}$.
Use all $n$ observations for
both steps if desired. Minimize $\|H-g\|_2^2$ over histograms with
empirical bin masses and arbitrary real knots, up to excess loss
$\tau_n=o(n^{-7/3})$. The pilot $g$ can be signed. Adding a constant to it
leaves every comparison unchanged since every $H$ integrates to one.

These conditions are sufficient. For example, the constant-shift
invariance above already shows that (R) cannot be necessary.

* **Risk (R).** $\mathbb E\|g-f\|_2^2=o(d^2)$. In fact
  $\sqrt{L_*}\le\|H-f\|_2\le\sqrt{L_*}+2\|g-f\|_2+\sqrt{\tau_n}$,
  where $L_*=\inf_H\|H-f\|_2^2$. Taking root mean squares transfers the
  oracle's expected risk, $n^{2/3}\mathbb E\|H-f\|_2^2\to
  C\int_0^1(f|f'|)^{2/3}$, for every measurable choice of fit.
* **Count and contents.** Use (P') $\|g-f\|_2=o_P(d)$, implied by (R),
  or (P) absolute continuity and $\|g'-f'\|_2=o_P(1)$. Also use (D)
  below for the lower bound over **all** fits. By the attainment theorem,
  uniformly over fits, in probability,
  $m/n^{2/3}\to\kappa\int_0^1(f|f'|)^{1/3}$ and
  $\sum_{k\ge1}|D_k/m-e^{-k}k^{k-1}/k!|\to0$.
  Here $m$ counts occupied bins and $D_k$ counts those holding $k$ observations.

Condition (D) asks for absolute continuity and an a.e. bound
$|g'-f'|\le r_n+\nu_n$ with nonnegative terms, $r_n$ deterministic,
$\|r_n\|_1\to0$, and
$$
\int_0^1\min\{1,\sup_{|y-x|\le d}\nu_n(y)\}\,dx=o_P(1).
$$
Clip all windows to the interval. Choose representatives for the
majorants, assigning zero on exceptional null sets where needed. The
deterministic part can absorb roughness of $f'$. The random part controls slope errors near sample-dependent
candidate splits. Without (D) the cited theorem still gives the upper
count bound and the correct maximal limiting count. It leaves open the
smallest count. This distinction matters on the same sample.

### An example with ten observations

Take ten observations with counts $2,3,5$ in the three thirds. Allow just one cut, at $1/3$ or $2/3$. A pilot $g(x)=c+sx$ chooses between two histograms.

| Cut | Heights | $\int H^2$ | $\int xH$ |
|---|---|---:|---:|
| $1/3$ | $0.6,1.2$ | $1.080$ | $17/30$ |
| $2/3$ | $0.75,1.5$ | $1.125$ | $7/12$ |

The second squared distance minus the first is $0.045-s/30$. Every slope above $1.35$ gives the second cut, whatever $c$ is
(Lean, [`heights`](../lean/AttainmentExample.lean), [`table`](../lean/AttainmentExample.lean), [`distance_difference`](../lean/AttainmentExample.lean), [`second_cut_iff`](../lean/AttainmentExample.lean)).

## 2. Splines and a way to use any accurate estimator

**Proposition.** Suppose (P') holds and $g$ is a continuous piecewise
polynomial of bounded degree on intervals of length at least $c d$,
for fixed $c>0$. Then (D) holds. The knots can depend on the data.

*Proof.* At almost every $y$ take an interval $J$ of length $\delta d$
lying in one polynomial piece with $y$ as one endpoint, where
$\delta=\min(c/2,1)$. Write $\ell_y(t)=f(y)+f'(y)(t-y)$.
On polynomials of fixed degree, evaluation of the derivative at an
endpoint is bounded in the unit-interval $L^2$ norm. Rescale and apply
this to $g-\ell_y$ on $J$. Since
$|f(t)-\ell_y(t)|\le\int_J|f'(u)-f'(y)|du$ on $J$, we have
$$
|g'(y)-f'(y)|\le
\underbrace{\frac C d\int_{|u-y|\le d}|f'(u)-f'(y)|\,du}_{r_n(y)}
+\underbrace{C d^{-3/2}\|g-f\|_{2,[y-d,y+d]}}_{\nu_n(y)}.
$$
Translation continuity in $L^1$ gives $\|r_n\|_1=o(1)$.
Enlarge the last window to radius $2d$ around $x$ and integrate to get
$\int\sup_{|y-x|\le d}\nu_n(y)^2dx\le C d^{-2}\|g-f\|_2^2=o_P(1)$.
This proves (D) even for linear splines with jumps in slope. $\square$

**Corollary.** Given *any* $L^2$ pilot $q$ satisfying (R), use
$g=\Pi_J q$, the ordinary Lebesgue $L^2$ projection onto continuous
linear splines on $J=\lceil 1/d\rceil$ equal intervals. This gives all
three conclusions. Indeed, for nodal interpolation $I_J f$,
$(I_J f)'$ consists of the cell averages of $f'$, hence converges in
$L^2$ to $f'$. Applying Poincaré on each cell gives
$\|f-I_J f\|_2\le J^{-1}\|f'-(I_J f)'\|_2=o(d)$. Orthogonality gives
$$
\|\Pi_J q-f\|_2^2\le\|q-f\|_2^2+\|I_J f-f\|_2^2.
$$
Apply the proposition. The same argument works with (P') alone for
count and contents. Implementation needs only the integrals of $q$
against the hat functions and a tridiagonal mass matrix solve.
Projecting the empirical measure directly at this resolution generally
costs order $J/n\asymp d^2$ in variance. The order of the steps matters.

## 3. A direct test for smooth pilots

**Proposition.** Suppose (P') holds, $g$ is absolutely continuous, and
on each fixed closed interval $V\subset(0,1)$ its derivative has bounded
variation with
$$
d\,\mathrm{TV}_V(g')=o_P(1).
$$
Then (D) holds. In particular $d\int_V|g''|=o_P(1)$ suffices when
$g'$ is locally absolutely continuous.

*Proof.* Use the same deterministic $r_n$ as in section 2. For a.e. $y$
in the interior at distance $>d$ from the ends, estimate the slope by
the average of $g'$ with triangular weight
$w_d(u)=d^{-1}(1-|u|/d)_+$. Its deviation from $g'(y)$ is bounded by
the variation of $g'$ on the window. The two weighted slopes of $g$
and $f$ differ by at most $C d^{-3/2}\|g-f\|_{2,[y-d,y+d]}$ by integration
by parts. The weighted slope of $f$ differs from $f'(y)$ by at most
$r_n(y)$. Use the sum of the first two bounds as $\nu_n$, and use
$|g'-f'|$ at the ends. On a smaller fixed interval $V'$ inside $V$,
the integrated window supremum of the variation term is at most
$4d\,\mathrm{TV}_V(g')$ by Fubini. The other term is handled as in
section 2. The clipped integral outside $V'$ costs at most $1-|V'|$.
Exhaust the interior. $\square$

Thus, once global risk is controlled, no derivative estimate at a
boundary is needed. This is useful for the beta kernel.

## 4. Choosing the pilot from the same sample

Here is a common argument for splines, local polynomials and beta
kernels. It also permits choosing between the families. The only
derivatives needed come **after** this risk calculation.

**Lemma.** Take $N$ deterministic linear candidates
$g_j(x)=n^{-1}\sum_i K_j(x,X_i)$. Let the operators
$T_j u=\int K_j(\cdot,t)u(t)dt$ be uniformly bounded on $L^2$, and let
$\sup_t\|K_j(\cdot,t)\|_2^2\le Cn$ for all $j$ (essential sup suffices).
Choose a minimizer of
$$
\mathrm{CV}_j=\|g_j\|_2^2-
\frac{2}{n(n-1)}\sum_{i\ne l}K_j(X_i,X_l).
$$
Write $L_j=\|g_j-f\|_2^2$ and $M_j=\mathbb E L_j$ for each fixed
candidate. Then
$$
\mathbb E[L_{\hat j}+M_{\hat j}]
\le C_f\{\min_j M_j+N/n\}.
$$
Here $M_{\hat j}$ evaluates the deterministic risk table at the selected
index. This distinction is useful for controlling the selected bandwidth.

*Proof.* Suppress $j$. Put $a=Tf$, $Y_i=K(\cdot,X_i)-a$,
$v=\mathbb E\|Y_i\|_2^2$ and $B=\|a-f\|_2$. Thus $M=B^2+v/n$.
For every $u$, $\mathbb E\langle Y_i,u\rangle^2\le
\|f\|_\infty\|T^*u\|_2^2\le C_f\|u\|_2^2$.
As in [the moment expansion](pilot-expansion.md), symmetrize the ordered
pairs to get
$$
\mathrm{CV}+\|f\|_2^2=L-2(P_n-P)f-2R,\qquad
R=(P_n-P)(a-f)+W,
$$
where $P$ is the sampling law, $P_n$ the empirical measure and $W$ the
ordered-pair average of $K(x,t)-a(x)-(T^*f)(t)+\langle a,f\rangle$. The other first projection,
$T^* f$, cancels against $\langle g,f\rangle$. Centering in both arguments
and symmetrizing are contractions in $L^2(P\otimes P)$. Center first
in the second argument to obtain
$\mathbb E W^2\le C\|f\|_\infty v/n^2$, hence
$\mathbb E R^2\le C_f M/n$.

Also $\mathbb E(L-M)^2\le C_f M/n$. Indeed the linear term
$2\langle a-f,\bar Y\rangle$ has variance at most $C_f B^2/n$.
In $\|\bar Y\|^2$ the diagonal variance is bounded by
$n^{-3}\mathbb E\|Y_1\|^4\le Cv/n^2$ by the column bound. The other
terms have variance at most $2n^{-2}\mathbb E\langle Y_1,Y_2\rangle^2
\le C_f v/n^2$ by degeneracy and the covariance bound.

Set $U=\sum_{j:M_j>0}(R_j^2+(L_j-M_j)^2)/M_j$, so
$\mathbb E U\le C_f N/n$. Each error is bounded by
$\epsilon M_j+U/(4\epsilon)$, also when $M_j=0$ by the variance bounds.
After removing the common term from CV, the criterion differs from
$M_j$ by at most $3\epsilon M_j+3U/(4\epsilon)$. Compare to the best
fixed index with $\epsilon=1/6$, then bound $L_{\hat j}$ in the same
way. $\square$

## 5. Four families on one grid

**Claim.** For each of the following families alone, or their union,
use the lemma with dyadic $b$ in $[d,n^{-1/6}]$ for large $n$. Take
the selected pilot directly. Then (R) and (D) hold for every fixed
nonuniform $f\in H^1[0,1]$. A fixed finite list of polynomial degrees
or weight functions is allowed. The upper cutoff is a convenience.

The common risk calculation is as follows. Each family below has
$\|T_b f-f\|_2=o(b)$, $v_b\le C_f/b$ and satisfies the lemma.
There are $O(\log n)$ candidates. For fixed $A>1$ compare with a grid
point in $[Ad,2Ad]$. Dividing the fixed risk by $d^2$ gives at most
$o_A(1)+C_f/A$. Send $n$ and then $A$ to infinity to obtain
$\mathbb E[L_{\hat j}+M_{\hat j}]=o(d^2)$. This gives (P') as well.
For $H^2$ densities each family has bias $O(b^2)$, so deterministic
dyadic $b\asymp n^{-1/5}$ also gives (R) and the direct count argument below.

### Continuous regression splines

Use the $L^2$ projection kernel
$K_b(x,t)=\sum_j\phi_j(x)\phi_j(t)$ for an orthonormal basis of
continuous splines of fixed degree $p\ge1$ on $1/b$ equal intervals,
with any fixed continuity order from $0$ to $p-1$ at the interior knots. The
coefficients are sample averages of $\phi_j(X_i)$. The operator norm is one. By the
polynomial evaluation bound on a cell,
$\|K_b(\cdot,t)\|_2^2=K_b(t,t)=\sup_{\|u\|_2=1,\,u\text{ in space}}|u(t)|^2
\le C_p/b$. This bounds $v_b$.

For continuous linear splines use section 2. For general degrees take
the degree-$p$ B-splines $B_i$ on the open uniform knot vector (endpoints
repeated $p+1$ times, simple interior knots). With $\xi_i$ the average
of the $p$ inner knots of the support, the standard B-spline identities
$\sum B_i=1$, $\sum\xi_i B_i(x)=x$ give affine reproduction. Thus
$Qf=\sum_i f(\xi_i)B_i$ lies in the space even at maximal continuity and
$$
|Qf(x)-f(x)|\le\int_{|u-x|\le(p+1)b}|f'(u)-f'(x)|du
$$
by nonnegativity and support. Minkowski and translation continuity give
$o(b)$ in $L^2$, or $O(b^2)$ for $H^2$ by integrating
$|u-x|\|f''\|_2$ in the translation variable on valid segments.
Best approximation transfers this to the projection. Section 2 applies
to every selected spline, including cubic splines.

### Density smoothing with a second-derivative penalty

There is also a direct argument for a roughness penalty with no
minimum spacing between observations. Use the unique minimizer over
$H^2[0,1]$ of
$$
\|u\|_2^2-2P_n u+b^4\|u''\|_2^2.
$$
This is the density version of a smoothing spline, with integrated
squared fit term. Here the penalty parameter is $\lambda=b^4$.
More precisely the solution is the Green function smoother for
$I+b^4D^4$ with free boundary conditions. Between observations it solves
$u+b^4u^{(4)}=0$, so the pieces are generally nonpolynomial.

Write $\|u\|_b^2=\|u\|_2^2+b^4\|u''\|_2^2$. This is an equivalent Hilbert
norm for fixed $b$. Rescale the one-dimensional Sobolev evaluation
bound on an interval of length $b$ containing $t$ to obtain
$|u(t)|^2\le C b^{-1}\|u\|_b^2$. Thus evaluation has a representer
$K_t$ with $\|K_t\|_b^2=K_t(t)\le C/b$. The empirical minimizer is
$n^{-1}\sum_i K_{X_i}$. The population operator
satisfies $\langle T_b f,u\rangle_b=\langle f,u\rangle_2$, so it is an
$L^2$ contraction. The column bound follows, and for $Z_b=g_b-T_b f$,
$$
\mathbb E\|Z_b\|_b^2\le C/(nb).
$$

The mean $a_b=T_b f$ minimizes $\|u-f\|_2^2+b^4\|u''\|_2^2$. For
$f\in H^2$ compare with $f$ itself. For $H^1$, extend $f$ to
$H^1(\mathbb R)$ and convolve with a smooth compactly supported even
probability density at scale $b$. The result $q_b$ has
$\|q_b-f\|_2=o(b)$ by first-moment cancellation. Also
$b\|q_b''\|_2=o(1)$ by writing $bq_b''$ as convolution of the extended
derivative with a rescaled mean-zero kernel and using translation
continuity. Hence
$\|a_b-f\|_2^2+b^4\|a_b''\|_2^2=o(b^2)$.

To see $v_b\gtrsim_f 1/b$, choose an interval $U$ with $f\ge c_f>0$.
In disjoint intervals of length $b$ in $U$ place $m\asymp_f 1/b$
rescaled copies $\psi_i$ of a smooth bump of unit $L^2$ norm. Then
$\|\psi_i\|_b\le C$ and
$1=\langle T_b\psi_i,\psi_i\rangle_b$, so
$\langle T_b\psi_i,\psi_i\rangle_2=\|T_b\psi_i\|_b^2\ge c$.
By Bessel's inequality in the input variable and symmetry of the kernel,
$$
\int_U\|K_t\|_2^2dt\ge\sum_i\|T_b\psi_i\|_2^2\ge c^2 m.
$$
Subtracting $\|a_b\|_2^2$ after weighting by $f$ gives the claim.
Finally $\|a_b''\|_2=O_f(1/b)$ and
$\mathbb E\|Z_b''\|_2^2\le C/(nb^5)$ by the bounds above.
These are exactly the estimates for section 3 used below.

**Penalized cubic splines.** The same estimates hold when we minimize
over $C^2$ cubic splines on a deterministic uniform dyadic mesh of
spacing $\delta\le d$ (for example $\delta\asymp n^{-1/2}$). The
representer and variance upper bounds restrict to this subspace. For
the lower bound use disjoint normalized cubic B-splines on the
coarser mesh $b$, of support length $4b$. These belong to the finer
space since the meshes are nested. For the approximation step replace
each comparison function $q$ ($f$ or $q_b$) by its natural cubic
interpolant $S$ on the fine mesh. The minimum curvature property gives
$\|S''\|_2\le\|q''\|_2$ (integrate $\int S''(q-S)''$ twice by parts
on each cell). Since $q-S$ vanishes at the nodes and its derivative
averages to zero on each cell,
$\|q-S\|_2\le 2\delta^2\|q''\|_2$ by two Poincaré inequalities.
This preserves both rates. The deterministic mesh keeps the kernel
fixed for leave-one-out selection.

### Local polynomial density fitting

At $x$, write $u=(t-x)/b$, $p(u)=(1,u,\ldots,u^q)^T$ for fixed
$q\ge1$, and take a nonnegative $C^2$ weight $w$ supported on $[-1,1]$,
positive near zero. The tricube weight $(1-|u|^3)_+^3$ works. Put
$$
G_x=\int_{-x/b}^{(1-x)/b}w(u)p(u)p(u)^Tdu,\qquad
K_b(x,t)=b^{-1}e_1^TG_x^{-1}p(u)w(u)
$$
with $e_1$ selecting the constant. Indeed minimize
$$
\int w(u)\{\theta^Tp(u)\}^2dt-2\int w(u)\theta^Tp(u)\,dP_n(t)
$$
on the unit interval. The normal equations give this kernel for the
intercept. It is a density analogue of LOESS. Regressing ones on
the observed $X_i$ would just return one. Random nearest-neighbour spans,
robust reweighting and binned responses would need separate checks.

Each integration range contains a fixed one-sided interval near zero,
so $G_x$ is uniformly positive definite. Differentiating in $x$ costs
at most $C/b$ per derivative through order two, giving
$|\partial_x^jK_b|\le C b^{-1-j}\mathbf 1_{|x-t|\le b}$. Schur's test
and the column bound follow. The reproducing equations give
$\mu_0=1,\mu_1=0$ even at an endpoint. The [segment argument](pilot-expansion.md#where-boundary-bias-enters)
gives the stated bias bounds.

### Beta pilot

Use [the beta kernel](asymmetric-kernels.md) with $h=b$. Write
$s(x)=b\sqrt{x(1-x)}+b^2$. The facts used here are (K1)–(K3) and the
interior derivative bound in (K5). No gap estimate or transition law
is used. Row mass one and the bounded column integral give Schur's
test. Squared column norms are at most $C/b^2\le Cn$ on the grid.
Integrating the squared row norm against bounded $f$ gives
$v_b\le C_f\int_0^1s(x)^{-1}dx\le C_f/b$.

For the bias, $\mu_1=b^2(1-2x)/(1+2b^2)$. The row tail beyond distance
$u>0$ is at most $C\min(1,(b/u)^4)$ by (K1). Integrate the first-order
Taylor remainder along the segment and interchange integrals. Its
$L^2$ norm is bounded by
$$
C\int_0^1\min(1,(b/u)^4)\,\omega(u)\,du=o(b),
$$
where $\omega$ is the translation modulus of the zero extension of $f'$.
For $H^2$, on valid segments use $u\|f''\|_2$ instead, giving $O(b^2)$.
The term $\mu_1 f'$ is already $O(b^2)$ in norm. Almost surely the
observations are interior, so each realized pilot is smooth in $x$.

### Why the three smooth families need no final projection

The penalized case was checked above. For local polynomials and beta,
$v_b\ge c_f/b$ for small $b$. Choose an interior
interval where $f$ is bounded below. On a smaller interval the signed
row mass within $Ab$ of $x$ is at least half for fixed large $A$, by
support or (K1). Cauchy–Schwarz bounds the integral of $K_b(x,t)^2 f(t)$
below by $c_f/b$ there. Subtracting $\|T_b f\|^2=O_f(1)$ is harmless.
Thus for any fixed $A$, the probability of selecting any of the three
smooth families with $b<Ad$ tends to zero, by the bound on $\mathbb E M_{\hat j}$.

Fix $V$ compactly inside $(0,1)$. For local polynomials and beta,
$|\partial_x^2 K_b(x,t)|\le C_V b^{-3}\exp(-c_V|x-t|/b)$ on $V$.
With $a_b=T_b f$, $Z_b=g_b-a_b$, this gives
$$
\|a_b''\|_{2,V}\le C_V b^{-1}\|f'\|_2,\qquad
\mathbb E\|Z_b''\|_{2,V}^2\le C_{V,f}/(nb^5).
$$
For the first estimate subtract $f(x)$ inside the integral using the
constant row mass and use $\|f(\cdot+u)-f\|_2\le |u|\|f'\|_2$ on valid
segments. The second follows by squaring the kernel bound.

For all three smooth families and $b\ge Ad$
the deterministic contribution to $d\|g_b''\|_{1,V}$ is at most $C_{V,f}/A$.
The sum of $d^2\mathbb E\|Z_b''\|_{2,V}^2$ over these dyadic scales is
at most $C_{V,f}A^{-5}$. Let $A$ grow to apply section 3. In a mixed
selection use the sum of the deterministic majorants from sections 2
and 3 and the random majorant of the selected family. For a fixed
$b\asymp n^{-1/5}$ use the same estimates without summing.

## 6. Scope

These are statements about first-order oracle risk, count and contents.
They give convergence in probability for the latter two. They do not
address a computational grid of histogram knots or the tails of a gamma
pilot. The [transition law](limit-law.md) at bounded $nb^3$ asks for the
joint local limit of the sample and pilot noise. A local polynomial has
its own equivalent kernel. A fixed spline lattice can retain the
location within a cell. Neither calculation follows from (R) and (D),
and the Gaussian $\Phi$ is not assumed for either.
