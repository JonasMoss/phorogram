# Ordinary Sobolev theory for linear phorograms

[Definitions](phorograms.md) · [Arbitrary meshes](phorogram-theorem.md) ·
[Fractional orders](fractional-phorograms.md) · [Residual and fixed designs](phorogram-null-spaces.md) ·
[Learned-design proof](sobolev-oracle.md)

Sections 1–2 give the common approximation and risk theory. Then there
are two ways to choose knots. Each produces a complete estimator.

* [Section 3](#3-knot-density-for-a-fixed-generator) fixes the generator
  and derives a knot intensity for densities in $H^s$. A count pilot
  learns the design for densities in $H^{s+1}$.
* [Section 4](#4-penalized-selection-and-adaptation) compares candidate
  spaces by penalized empirical loss. This leads to adaptation when the
  smoothness is unknown. The candidates need no pilot.

## The boundary of this result

Work on $[0,1]$ with Lebesgue measure, ordinary nonperiodic restriction
spaces $H^t(0,1)$, i.i.d. data and integrated squared error. The model
is linear and contains constants. The primary density estimator projects
the unconstrained empirical fit onto all densities. No lower bound on
the density, endpoint trace conditions on the target, or smoothness
beyond the indicated Sobolev order are required.

There are two different questions.

* Over an entire Sobolev ball, what sample-size rate is unavoidable?
* For **one fixed density**, what is the first nonzero approximation
  term at the order of this generator, and can we learn the grid that
  balances it with sampling error?

Use $s$ for the integer approximation order of the space and $t$ for
the real Sobolev order of the target throughout this note.

| Regime | Uniform risk on a ball, with balanced regular grid | Fixed-density conclusion |
|---|---|---|
| $0<t<s$ | $n^{-2t/(2t+1)}$, minimax order | On that scale the bias vanishes for each fixed $f$. There is no positive universal bias constant at order $t$. |
| $t=s$ | $n^{-2s/(2s+1)}$, minimax order | Sharp design functional, attainable with the same observations used for fitting. |
| $t>s$ | $n^{-2s/(2s+1)}$ for this fixed-order regular-grid construction | Same sharp functional. Choose a higher-order space to obtain the faster minimax rate on the smoother ball. |

The comparison for choosing knot locations is the infimum of the
limits for fixed continuous positive intensities. A second result
below gives a matching lower bound for whole growing collections of
blockwise regular grids. Neither comparison asserts optimality over
every possible sequence of arbitrarily clustered knots.

## 1. Spaces, estimators and approximation

For a given generator, see [how to read the order and choose the
initial space](recognizing-phorograms.md). It includes a converse for
minimal starts and a test for when all cells use the same space of pieces.

Take ordinary histograms ($s=1$), or the following smooth one-sided
space with $s\ge2$. The generator is zero to the left of zero,
has right branch $G\in C^s[0,1]$, and satisfies
$$
 G^{(j)}(0)=0\quad(0\le j<s-1),\qquad G^{(s-1)}(0)=c\ne0.
$$
The fixed initial space $\mathcal A\subset H^s$ contains constants,
has dimension $s-1$, and its trace map of orders $0,\ldots,s-2$ at
zero is invertible. For a partition $0=x_0<\cdots<x_m=1$ put
$$
 V=\mathcal A+\operatorname{span}\{G(\cdot-x_i):0\le i<m\}.
$$
The zero knot completes the initial space to
$\mathcal N=\mathcal A+\operatorname{span}\{G\}$.
The dimension of $V$ is $m+s-1$ by the first-cell traces and successive
one-sidedness. For histograms $V$ is the full space of cell constants
and $\mathcal N$ is the constants.

For an orthonormal basis $e_j$ of $V$, write
$$
 P=P_V,\quad K_V(x)=\sum_j e_j(x)^2,\quad
 \widetilde f_V=\sum_j(P_ne_j)e_j,\qquad
 \widehat f_V=(\widetilde f_V-\lambda)_+,\quad\int\widehat f_V=1.
$$
Here $P_n$ is the empirical measure. Use the continuous representatives
where available and a consistent half-open convention for histograms.
The last operation projects onto all square-integrable densities. In
this note a subscript $V$ indexes the underlying fit, **not** a constraint
that the final density remain in $V$. The raw estimator has integral one.
On a deterministic grid its exact mean squared loss is
$$
 R(V)=\|(I-P)f\|_2^2+
 \frac1n\left(\int fK_V-\|Pf\|_2^2\right).
 \tag{1}
$$
On a data-selected grid use the pathwise orthogonal decomposition
instead of conditioning on the grid.

**Theorem 1 (uniform rates).** Set $\beta=\min(s,t)$. On any partition
of mesh $h$ the distance from a density in an $H^t$ ball of radius
$R$ to the densities in $V$ is at most $C_R h^\beta$. On deterministic
quasi-uniform grids the raw fit, projected fit, least squares constrained
to densities in $V$, and positive-part renormalization all satisfy
$$
 \sup_{\|f\|_{H^t}\le R}\operatorname{MISE}
 \le C_R(m^{-2\beta}+m/n).
$$
Only densities are included in such suprema. Take $m\asymp
n^{1/(2\beta+1)}$. These upper bounds are proved in the
[integer](phorogram-theorem.md) and [fractional](fractional-phorograms.md)
notes. In particular the inverse inequality controls the integrated
variance even when $t\le1/2$ and $f$ is unbounded.

**Matching minimax bound.** For each $t>0$ and $R>\|1\|_{H^t}$,
every estimator has worst-case MISE at least $c_{R,t}n^{-2t/(2t+1)}$.

*Proof.* Choose a smooth mean-zero bump $\psi$ supported inside $(0,1)$
with unit $L^2$ norm. For $M=\lceil n^{1/(2t+1)}\rceil$ use
$$
 f_\theta=1+\epsilon M^{-t}\sum_{j=0}^{M-1}
           \theta_j\psi(Mx-j),\qquad\theta_j=\pm1 .
$$
For sufficiently small fixed $\epsilon>0$ these are densities bounded
below by $1/2$. The perturbation, extended by zero, has $L^2$ norm
$\epsilon M^{-t}$ and $H^k(\mathbb R)$ norm at most
$C\epsilon M^{k-t}$ for an integer $k>t$ by disjoint supports.
Hölder on its Fourier integral gives $H^t$ norm at most $C\epsilon$.
This places all vertices in the ball. Changing one sign gives one-draw
chi-squared divergence at most $8\epsilon^2 M^{-2t-1}$ by the lower
density bound. For $n$ draws, one plus this divergence raises to the
$n$th power by independence. Thus total variation is at most $1/2$
by Cauchy–Schwarz for small enough $\epsilon$. Reading signs from an
estimate's coefficients along the orthonormal rescaled bumps costs at
least $\epsilon^2 M^{-2t-1}$ in squared loss per wrong sign. Pairing
vertices differing only in that sign gives average testing error at least
$1/4$ per coordinate. Sum over $M$ signs and bound the maximum by the
average. Estimators with infinite loss need no argument. $\square$

## 2. The sharp boundary in smoothness

Let $q$ be continuous and strictly positive. For resolution $r\to\infty$
take $m=\max(1,\operatorname{round}(r\int q))$ equal-$q$-mass cells.
The unnormalized intensity $q$ chooses both count and placement.

**Theorem 2 (subcritical smoothness).** For every fixed $f\in H^t$,
$0<t<s$, $h^{-t}\operatorname{dist}(f,V)\to0$ as mesh $h\to0$.
For a density, at $r=n^{1/(2t+1)}$ the raw risk satisfies
$$
 r^{2t}R(V)\longrightarrow\int f q .
$$
The projected fit has the corresponding upper bound.

*Proof.* Approximate $f$ in $H^t$ by smooth $g$. The scaled error is
bounded by $C\|f-g\|_{H^t}+C h^{s-t}\|g\|_{H^s}$. Take the limits in
that order. The variance trace limit for continuous weights follows
from the [fixed-design proof](phorogram-null-spaces.md) or directly
from cell averages for histograms. It extends to every $L^1$ weight by
density since $K_V/r$ is uniformly bounded by the inverse inequality.
The subtracted squared norm divided by $r$ vanishes. $\square$

Thus inserting a fractional derivative into the order-$s$ formula
does not give a sharp fixed-target law at the ball rate. On that scale
even the infimum over positive constant $q$ is zero. There is no
contradiction with the minimax theorem, whose difficult densities can
change with $n$.

**Theorem 3 (at and above the approximation order).** Let $f\in H^s$.
For histograms put $D=f'$. Otherwise define $D=\mathcal L f$ by
$$
 p_f\in\mathcal N,\quad p_f^{(j)}(0)=f^{(j)}(0)\ (j<s),\qquad
 D+(G^{(s)}/c)*D=(f-p_f)^{(s)}
$$
with causal convolution on the observation interval. This is a bounded
map $H^s\to L^2$ with kernel $\mathcal N$. Write $B_s$ for the Bernoulli
polynomial and $C_s=\int_0^1(B_s(z)/s!)^2\,dz$.
Then
$$
 r^{2s}\|(I-P)f\|_2^2\to\int C_sD^2 q^{-2s}.
$$
For a density at $r=n^{1/(2s+1)}$,
$$
 r^{2s} R(V)\to J_f(q):=\int(C_sD^2 q^{-2s}+f q).
 \tag{2}
$$
This is the [fixed-design theorem with proof](phorogram-null-spaces.md).
The projected risk has the same upper limit bound. Equality holds
for strictly positive densities, and more generally when $D=0$ almost
everywhere on $\{f=0\}$, as detailed below.

| Space | $s$ | $D$ | $C_s$ |
|---|---:|---|---:|
| Histograms | 1 | $f'$ | $1/12$ |
| Linear splines | 2 | $f''$ | $1/720$ |
| Continuous exponential pieces | 2 | $f''+f'$ | $1/720$ |
| $C^1$ quadratic splines | 3 | $f'''$ | $1/30240$ |

**Saturation for regular grids.** For any fixed positive smooth
density outside $\mathcal N$, the leading squared bias for $m$ equal
cells is a strictly positive constant times $m^{-2s}$ and the raw
variance is asymptotic to $m/n$. Such densities exist in every ball
of radius strictly larger than $\|1\|_{H^t}$ by small smooth
mean-zero perturbations outside the finite-dimensional kernel.
Consequently this fixed-order regular-grid raw estimator cannot improve
its worst-case exponent by tuning $m\to\infty$ on smoother balls.
This is a statement about that estimator, not a minimax obstruction for
the smoother ball.

## 3. Knot density for a fixed generator

Fix the space family and assume $f\in H^s$. Theorem 3 tells us how
much squared bias an extra knot can save locally. The sampling cost
of that knot depends on the density there. This section uses those
two quantities to choose a single grid.

**Fixed budget, pure approximation.** For $r=m$ and $\int q=1$,
the optimal approximation density is proportional to
$|D|^{2/(2s+1)}$ when $D\ne0$ in $L^2$. The infimal scaled bias is
$C_s(\int |D|^{2/(2s+1)})^{2s+1}$. This follows by Hölder.

**Free count, density estimation.** Pointwise minimization of (2)
gives the statistical intensity and oracle constant
$$
 a_f(x)=\left(\frac{2s C_s D(x)^2}{f(x)}\right)^{1/(2s+1)},\qquad
 \mathcal C_f=\frac{2s+1}{2s}
 \int (2s C_sD^2)^{1/(2s+1)} f^{2s/(2s+1)} .
 \tag{3}
$$
Use zero where only $D$ vanishes, infinity where only $f$ vanishes,
and arbitrary intensity where both vanish. The infimum over continuous
positive $q$ is $\mathcal C_f$ by clipping and weighted continuous
approximation. It need not be attained. A normalized knot density
$a_f/\int a_f$ is available only if the integral is positive and finite.
The intensity, scaled by $r$, is the number of intervals per unit length.

If $f\in\mathcal N$, one interval suffices for $O(1/n)$ raw risk.
A zero value of (3) is an additive scaled limit. In general it does
not assert a parametric rate or justify dividing by zero.

### A general plug-in theorem

**Theorem 3a.** For every order-$s$ family of Theorem 3 and every
fixed density $f\in H^{s+1}(0,1)$, the [count plug-in rule](phorogram-plugin.md)
attains the design constant (3). For the raw fit and its projection
onto densities, using the same observations to place knots and fit,
$$
 n^{2s/(2s+1)}\|\widehat f-f\|_2^2
 \longrightarrow \mathcal C_f \quad\text{in }L^1 .
$$
This includes densities with zeros. The realized intensity $Q$
in units of $r=n^{1/(2s+1)}$ satisfies
$\mathbb E\int_{\{f>0\}}f|Q-a_f|\to0$.

**Construction in brief.** Use about $n^{1/(2s+3)}$ equal blocks.
On each block $I$, estimate the density height and the mean square
of the residual from counts. Substitute these two numbers in (3),
clip the intensity to $[1/\log(en),\log(en)]$ and round the predicted
interval count $r|I|q_I$ up. Space those intervals equally in the
block and fit once. The [construction and proof](phorogram-plugin.md)
explain how to compute the residual even for a nonlocal generator.

| Family | Oracle calculation | Count plug-in | Residual |
|---|---|---|---|
| Histogram | $H^1$ | $H^2$ | $f'$ |
| Linear spline | $H^2$ | $H^3$ | $f''$ |
| Exponential linear spline | $H^2$ | $H^3$ | $f''+f'$ |
| Quadratic spline | $H^3$ | $H^4$ | $f'''$ |
| General order $s$ | $H^s$ | $H^{s+1}$ | $\mathcal L f$ |

These are sufficient conditions. The [recommended histogram](fancy-histogram.md)
and [aligned and sliding spline pilots](spline-knots.md) have separate
proofs under the same respective Sobolev assumptions. Those implementations
use their own windows and place knots by quantiles of the estimated
intensity. Theorem 3a uses rounding within each block.

## 4. Penalized selection and adaptation

Start with a deterministic collection of grids. Fit each candidate
and choose the space with the smallest penalized empirical loss.
There is no derivative estimation step. The intensity in (3) first
serves as a benchmark for this procedure at fixed order. We then
vary the collection to handle unknown smoothness.

### Fixed order and the same-sample oracle

**Theorem 4.** For each fixed density $f\in H^s$ in the setup of
Theorem 3 there exists a full-sample choice $\widehat V$ of the count
and grid such that, with $r=n^{1/(2s+1)}$,
$$
 r^{2s}\|\widetilde f_{\widehat V}-f\|_2^2
 \longrightarrow\mathcal C_f,\qquad
 r^{2s}\|\widehat f_{\widehat V}-f\|_2^2
 \longrightarrow\mathcal C_f
 \quad\text{in }L^1.
 \tag{4}
$$
In particular both MISE limits hold, including at densities with zeros.
The intensity of the selected grid converges in measure on $\{f>0\}$
to $a_f$ in probability. If $\min f>0$ this strengthens to $L^1(dx)$
in probability, and the scaled interval count tends to $\int a_f$.
With positive integral, the empirical distribution of the partition
left endpoints then converges weakly in probability to the normalized
intensity. There is no general count assertion on zero-density regions.

**Construction.** Divide $[0,1]$ into $B$ equal blocks. On each choose
a level $j/L$, $1\le j\le L^2$, and use
$\max(1,\lceil rj/(BL)\rceil)$ equal intervals there. Take for example
$$
 L=\max(2,\lceil(\log(en))^{1/6}\rceil),\qquad
 B=\min(\lceil(\log(en))^{1/2}\rceil,\lfloor\sqrt r\rfloor).
$$
Here powers apply to the logarithm.
Choose a minimizing grid with deterministic tie-breaking for the score
$$
 \boxed{\displaystyle
 -\|\widetilde f_V\|_2^2+\frac{2}{n}P_n K_V .}
 \tag{5}
$$
Use the same observations to fit on that grid. In a nonorthonormal
basis $\phi$ with Gram matrix $A$, the two statistics are
$(P_n\phi)^\top A^{-1}(P_n\phi)$ and $P_n(\phi^\top A^{-1}\phi)$.
For histograms these reduce to sums of $N_I^2/(n^2|I|)$ and
$N_I/(n|I|)$. This is a dimension- and location-dependent empirical
penalty. No cross-validation or sample split is required.

**Uniform guarantee for the selector.** On the $H^s$ density ball the
same selector achieves the minimax rate in Theorem 1. More generally
for any specified $t>0$, use $r=n^{1/(2\min(t,s)+1)}$ in the grid
construction. The selected raw fit and its projection retain Theorem
1's worst-case order, even when $t\le1/2$. See the
[uniform argument](sobolev-oracle.md#uniform-risk-over-sobolev-balls).

The [reference code](../sim/sobolev_select.R) defaults to $t=s$ for the
four examples above. Pass a different known $t$ with the smoothness
argument. Histogram scores separate by
block. For the spline examples this version enumerates the distinct
candidate grids. The schedules can produce just one block at moderate
sample sizes. The construction is intended to establish attainability.

The [proof](sobolev-oracle.md) also shows that the minimum *deterministic*
raw scaled risk in this collection converges to $\mathcal C_f$. Thus
(4) matches both a fixed-intensity benchmark and a growing collection.
The slow schedules are proof choices. Exhaustive comparison can be
costly. The theorem does not certify the separate, cheaper
[sliding count pilots](spline-study.md) at bare $H^s$ regularity.

### Unknown smoothness

The [adaptive results](sobolev-adaptation.md) keep score (5) and
change which spaces compete.

* **Fixed generator (Theorem A).** Add finer regular dyadic grids to
  the block grids above. For $0<t\le s$ the selector attains the
  minimax rate $n^{-2t/(2t+1)}$ on $H^t$ balls. For each fixed
  $f\in H^s$ it retains (4) and the intensity conclusion.
* **Unknown polynomial order (Theorem B).** Compare polynomial
  spline orders on regular dyadic grids. With a slowly growing order
  cap the selector attains the minimax rate for every fixed $t>0$.
  This result gives no common optimal knot density across orders.

## 5. Positivity and the boundary of the claims

The [projection calculation](sobolev-oracle.md#fixed-grid-projection)
gives a qualification to (2). For a general nonlocal residual, on a
zero set of positive measure $D$ can be nonzero. A fixed design can
then have a different projected constant. In contrast, the infimum
over fixed continuous positive designs is still (3) for either fit.
This distinction disappears for ordinary derivatives and the listed
local differential operators, since the weak derivatives of $f$ vanish
almost everywhere on its zero set. It also disappears for the selected
design in (4). The [numerical checks](../sim/sobolev_check.R) illustrate
the fixed-grid correction and the score calculation.

**Scope of completion.** The arguments concern the stated one-sided
generator class, standard nonperiodic Sobolev balls, and ordinary
$L^2(dx)$ loss. The minimax statement concerns rates. The sharp
constant is a fixed-density design result, not a minimax constant.
The raw fit and its projection onto *all* densities are the two sharp
estimators here. The two other density corrections have the uniform
rate guarantee of Theorem 1. For unknown smoothness use the
[adaptive selectors](sobolev-adaptation.md). Unrestricted free-knot
lower bounds and fast implementation of the general grid search remain
different problems. The new proofs are written
mathematics, outside the [current Lean coverage](../LEAN.md).
