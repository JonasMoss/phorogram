# Fixed-bin histogram limits · handoff

**Lean.** In the regular case the cuts and the heights err by order $n^{-1/3}$, with an explicit
[joint limit law](#the-regular-limit-in-lean), for least squares and likelihood and every fixed $k$.

**Lean.** One positive, strictly increasing degree-six density gives
[two sharp rates and no deterministic two-sided rate](#two-rates-in-lean)
for both the fitted cut and the pair of fitted heights. The
[conditional laws](#conditional-cut-and-height-laws-in-lean) are Brownian
argmax laws with quartic and quadratic drift.

For a unique optimum, start with [VI, pp. 1–2](histogram-universal-laws.pdf)
and the [two-scale example](histogram-two-scale-limit.pdf). For several
optima, see [finite ties](#finite-ties), the
[polynomial example](#an-explicit-degree-six-density) and
[simultaneous universality](#simultaneous-universality).
We fit the splits and bin heights jointly from an i.i.d. sample on $[0,1]$,
holding $k$ fixed. The main examples are least squares and forward KL.
The heights are bin averages. After fitting them, the remaining objective
depends only on the splits.

AI agents wrote these proofs. No human has read them. An independent AI
agent refereed Note VI and the paper arguments on [finite ties](#finite-ties)
and simultaneous universality. The reviewer found small omissions, now
fixed, and took the KMT coupling as known. That report was not kept. The formal proof below uses
the KMT theorem proved in this repository. Another AI agent
[refereed Notes I to V](../../reviews/fixed-bin-referee.md) and found their
main statements correct. The repairs are included. The [literature comparison](#earlier-work) traces
the regular cube-root law for fitted masses to Moss (2015).

| Note | What to look for | Source | Status |
| --- | --- | --- | --- |
| [I. Curvature](histogram-curvature.pdf) | Regular cube-root limit, Gaussian selection among tied optima, and two meanings of genericity in $H^1$ | [TeX](histogram-curvature.tex) | **Lean** for the [regular limit at a unique optimum](#the-regular-limit-in-lean). The rest is **Paper**, refereed by an AI agent |
| [II. Margin rates](histogram-margin-rates.pdf) | When the margin gives a sharp scale and what it loses about the two sides | [TeX](histogram-margin-rates.tex) | **Paper**, refereed by an AI agent |
| [III. Two scales](histogram-two-scale-limit.pdf) | Why a point mass at zero on the outer scale hides a second distribution | [TeX](histogram-two-scale-limit.tex) | **Paper**, refereed by an AI agent |
| [IV. Multiscale limits](histogram-multiscale.pdf) | Brownian approximation for two bins, arbitrary optimal sets and separated scales | [TeX](histogram-multiscale.tex) | **Paper**, refereed by an AI agent |
| [V. Every law on $[1,2]$](histogram-universality.pdf) | Two constructions, using finite laws or Ornstein–Uhlenbeck excursions | [TeX](histogram-universality.tex) | **Paper**, refereed by an AI agent |
| [VI. Universal laws](histogram-universal-laws.pdf) | General fixed $k$, sharp normalization criterion, joint limits of signs and exponents | [TeX](histogram-universal-laws.tex) | **Paper**, refereed by an AI agent |

**Simulation.** The two paths in III, p. 1 illustrate the scale choice.
The probability in that example comes from the reflection principle.

## Where to resume

**What to cite.** The [Lean theorem](#the-regular-limit-in-lean) for the regular limit, Note I for ties, II for the sharp scale.
IV proves its relative approximation for two bins only. For general $k$
cite [the section below](#relative-accuracy-on-all-scales).
VI redoes the finite-law argument of V.

Lean covers the [regular limit](#the-regular-limit-in-lean) for least squares and
likelihood. It also covers the [two rates](#two-rates-in-lean) and the
[joint and conditional laws](#conditional-cut-and-height-laws-in-lean)
for the degree-six least-squares example. The [general theory](#beyond-two-bins)
of ties and flat optima remains a paper result.

To add in VI, p. 6, where the patch is shown to keep one optimum: choose the
fixed box so small that the maximization over the other splits is strictly
concave for all the masses used.

VI uses the tridiagonal curvature matrix to reduce possible degeneracy to one
direction. Move the first split, reoptimize the others, then prescribe the
resulting scalar loss. At well-separated distances, Brownian maxima act like
independent tests. Their thresholds determine the law of the error exponent
$-\log\lVert\hat t_n-s\rVert/b_n$. Think of $b_n=\log\log n$ for universality
and $b_n=\log n$ for a deterministic exponent. The density is fixed before
the target law is chosen. Only the deterministic subsequence depends on that law.

## Scope

VI assumes a smooth positive density and a unique optimum. For ties, see
I, p. 4 and IV, pp. 2–3 for the regular and two-bin cases. The extension
below allows a different order of flatness at each of finitely many optima.

Keep the width floor and fitting tolerance from each note. For expected
risk under a fixed width floor, see [the separate count-selection argument](../../notes/count-optimism.md#2-fixed-count-and-a-width-floor-with-slack),
including its scoring convention for empty bins under KL.

## Finite ties

**Paper. Gaussian selection and local errors.** Asymptotically the fit chooses among
the population optima by a Gaussian score comparison. Conditional on a given
winner, its local error has the same asymptotic law as if the search had been
restricted to that neighborhood. This statement allows the comparison law
to vary with $n$. In particular, with exactly two optima the limiting odds
are even, however different their local rates are.

### Setting

Take $n$ i.i.d. observations from a nonconstant density $f\in H^1[0,1]$.
Assume its continuous representative is strictly positive. Fix $k\ge2$. For the $d=k-1$
cuts $t$, append $t_0=0,t_k=1$ and write

$$
w_i=t_i-t_{i-1},\qquad a_i(t)=\frac{F(t_i)-F(t_{i-1})}{w_i},\qquad
M(t)=\sum_i w_i\phi(a_i(t)).
$$

Use zero contributions at collapsed bins. Take $\phi$ continuous on
$[0,\infty)$ and smooth with $\phi''>0$ on $(0,\infty)$. Least squares and
forward KL use $x^2$ and $x\log x$. Suppose the population maximizers form
a **finite** set $S$. Replace $F$ by the empirical CDF for $M_n$ and the
fitted heights $\hat a_n$. Use a measurable fit $\hat t_n$ with widths at
least $\delta_n\downarrow0$, $k\delta_n\le1$, $\sqrt n\delta_n\to\infty$.
Its gap from the feasible supremum of $M_n$ must be $o_p(n^{-3/4})$, or
$o_p(n^{-2/3})$ if $f$ is smooth. A gap of $1/n$ works throughout.

Write $S_n$ for a nearest optimum, breaking ties deterministically. At $s\in S$
let $g_s$ be the histogram of population heights, $\psi_s=\phi'(g_s)$,
$J_s=a'(s)$ and $D_{sj}=\phi'(a_j(s))-\phi'(a_{j+1}(s))$.
Let $G$ be centered Gaussian with covariance
$\operatorname{Cov}_P(\psi_s,\psi_t)$ and put

$$
T=\arg\max_{s\in S}G_s,\qquad p_s=\Pr(T=s).
$$

The winner is unique almost surely and every $p_s$ is positive.
Independently of $G$, take one independent standard two-sided Brownian
motion $W_x$ per **distinct cut location** in the union of the partitions.
Use the same motion for a cut shared by two partitions. On disjoint small
closed cubes $s+K_s$ centered at the optima define

$$
\begin{aligned}
Z_s(h)&=\sum_{j=1}^d D_{sj}\sqrt{f(s_j)}W_{s_j}(h_j),\\
\Delta_s(h)&=M(s)-M(s+h),\\
H_{n,s}&=\arg\max_{h\in K_s}\{Z_s(h)-\sqrt n\,\Delta_s(h)\}.
\end{aligned}
$$

For each $n$ there is a coupling with this experiment such that
$\Pr(S_n=T)\to1$ and, in maximum norm,

$$
\frac{\|(\hat t_n-S_n,\hat a_n-a(S_n))-(H_{n,T},J_T H_{n,T})\|}
     {\|H_{n,T}\|}\ \xrightarrow{p}\ 0. \tag{1}
$$

Thus the selector is independent of the **family** of local motions.
The selected error can depend strongly on the label. All statements concern
repeated sampling. The coupling need not be the same for different $n$.

### Why every optimum can win

A redundant bin would allow a strict improvement by splitting a nonconstant
bin. Hence widths are positive and adjacent heights differ at every optimum.
The uniform empirical CDF bound gives uniform height error
$O_p(1/(\sqrt n\delta_n))$ on the feasible set, so the fit approaches $S$ in
probability. On the fixed cubes, the KMT coupling used in
[IV, p. 2](histogram-multiscale.pdf) and Taylor expansion in the bin masses give

$$
\sqrt n(M_n(t)-M(t))=
\sum_j D_j(t) B(F(t_j))+O_p(n^{-1/2}\log n)
$$

uniformly, with a standard bridge $B$ and $D_j(t)$ defined as at $s$.
The leading term at the centers has law $G$. By continuity and consistency
the selected local improvement in $\sqrt n M_n$ over its center is $o_p(1)$.
Indeed the population increment is nonpositive, the random increment is
$o_p(1)$ and the center itself is feasible.

Distinct histograms have an unmatched jump of nonzero size. Hence each
Gaussian difference has positive variance. For positivity of every winning
probability, refine all partitions into common cells. Their Gaussian mass
errors have full support on the zero-sum hyperplane because all cell
probabilities are positive. The cell integrals of $g_s-f$ give a direction
in this hyperplane. For each $t\ne s$ the score difference there is

$$
\int(g_s-f)(\psi_s-\psi_t)
=\int[\phi(g_s)-\phi(g_t)-\phi'(g_t)(g_s-g_t)]>0.
$$

Here the objectives tie and $\int(f-g_u)\psi_u=0$ for each partition $u$.
Strict convexity proves the inequality. This extends the argument of
[II, p. 3](histogram-margin-rates.pdf) to general $\phi$.

### Relative accuracy on all scales

Write $B(u)=A(u)-uA(1)$ for Brownian motion $A$. Initially take $W_x(h)$
to be the increment of $A$ from $F(x)$ to $F(x)+f(x)h$, divided by
$\sqrt{f(x)}$. Shrink the cubes so the windows for distinct $x$ are
disjoint. For $\|h\|\le r$ in a cube, the error in replacing
$\sqrt n[M_n(s+h)-M_n(s)]$ by $Z_s(h)-\sqrt n\Delta_s(h)$ is bounded by

$$
C_n(n^{-1/2}\log n+r^{5/8}),\qquad C_n=O_p(1), \tag{2}
$$

simultaneously in $s,r$. The $H^1$ bound gives a time error $O(r^{3/2})$,
and the $5/12$-Hölder bound for $A$ gives $r^{5/8}$. Changes of coefficients
and the bridge correction cost $O_p(r)$.

Here is the separation estimate behind (1). For $Z_s$ plus any continuous
deterministic drift on $[-r,r]^d$, the probability of two points within $e$
of the supremum and at distance at least $\epsilon r$ from each other is
at most $C_\epsilon e/\sqrt r$. Cover by a fixed number of boxes of side
at most $\epsilon r/4$. Two such points require a pair of boxes separated
in one coordinate by at least $\epsilon r/2$. In the difference of their
suprema the Brownian increment across that gap enters additively, with
nonzero coefficient. Conditional on the increments outside the gap and
the other motions, its density is bounded by $C_\epsilon/\sqrt r$.
This also gives almost sure uniqueness by letting $e$ decrease to zero.

The Brownian maximizer tends to zero by the strict local gap. It is nonzero
almost surely by Brownian oscillation along a coordinate. At
$r_n=n^{-1/2}$, $\Delta_s(h)=o(\|h\|^{3/2})$ by stationarity and the
local Sobolev bound on $f$ from [IV, p. 3](histogram-multiscale.pdf).
Thus on rescaling by $r_n$ in space and $\sqrt{r_n}$ in score the drift
vanishes on compact sets. In the smooth case use $r_n=n^{-1/3}$ instead,
giving a quadratic drift, possibly singular. In either case the maximum
on the unit cube is strictly positive almost surely, and the maximum on
a cube shrinking to zero tends to zero. Consequently the probability that
$\|H_{n,s}\|\le c r_n$ can be made arbitrarily small by decreasing $c$.

On $S_n=s$ put $R=\max(\|\hat t_n-s\|,\|H_{n,s}\|)$. On a shell
$r/2<R\le r$, both candidates are within twice (2) plus the scaled fitting
gap of the Brownian supremum on the cube of radius $r$. Restrict $C_n$ to
a fixed large bound and the scaled gap to $\gamma_n\sqrt{r_n}$ with
deterministic $\gamma_n\downarrow0$, losing arbitrarily little probability.
Summing the separation estimate over dyadic radii from $c r_n$ to $r_0$
costs at most

$$
C_{\epsilon,c}\left(\frac{n^{-1/2}\log n}{\sqrt{r_n}}+
\gamma_n+r_0^{1/8}\right).
$$

Take $n$ large, then $r_0$ small, then $c$ small. This proves error $o_p(R)$
and hence the relative cut approximation. In the Sobolev case the undrifted
limit also gives $\|H_{n,s}\|/r_n\to\infty$ in probability by comparing any
fixed rescaled cube to a much larger one. Thus the direct height error
$O_p(n^{-1/2})$ is negligible in both cases. Linearizing $a$ gives (1).
The first $d$ rows of $J_s$ are triangular with nonzero diagonal since
$f(s_j)$ lies strictly between the neighboring heights by stationarity.
Hence the height and cut error norms are comparable with high probability.

### Removing dependence on the selector

The preceding local motions still use $A$. Choose deterministic windows
shrinking slowly enough to contain the increments up to all the Brownian
maximizers with probability tending to one. Replace the white noise $dA$
inside the union of these windows by an independent copy **only for the
center scores**. Each score changes by $o_p(1)$ since its integrand is
bounded and the total window length tends to zero. The new score vector
has the original law, and its winner agrees with $S_n$ with probability
tending to one by the Gaussian gap. Extend the local motions beyond the
windows using fresh independent increments, once per distinct cut. Their
joint law is unchanged and they are now independent of the new score vector.
The old and extended maximizers both lie inside the windows with high
probability, so they coincide there. This proves (1) with the claimed
independence. Conditioning on $S_n=s$ is legitimate because $p_s>0$.

## Different orders at the winning cut

**Paper. Conditional limits.** In the [finite-tie setting](#setting) now
take $f$ smooth ($C^\infty$). At each $s$ displace its first cut by $u$
and locally reoptimize the remaining cuts. Call this population curve
$\tau_s(u)$ and write

$$
L_s(u)=M(s)-M(\tau_s(u)),\quad v_s=\tau_s'(0),\qquad
m_s=\min\{j\ge2:L_s^{(j)}(0)\ne0\}.
$$

An empty minimum gives $m_s=\infty$. Otherwise $m_s$ is even and
$L_s(u)\sim c_s u^{m_s}$ with $c_s>0$. Put $\rho_s=1/(2m_s-1)$ at finite
orders and $\rho_s=0$ at infinite order. Write $E_n$ for the pair of
errors $(\hat t_n-S_n,\hat a_n-a(S_n))$.

* If $m_s=2$, conditionally on $S_n=s$,
  $n^{1/3}E_n\Rightarrow(U_s,J_sU_s)$, where $U_s$ maximizes
  $Z_s(h)-h^\top V_s h/2$ on $\mathbb R^d$ and $V_s=-\nabla^2M(s)$.
* If $4\le m_s<\infty$, conditionally on $S_n=s$,
  $n^{\rho_s}E_n\Rightarrow(v_s,J_sv_s)\,U_s$, now with a **scalar**
  $U_s$ maximizing $\sigma_s W(u)-c_s u^{m_s}$ on $\mathbb R$. Here $W$
  is standard two-sided Brownian motion and
  $\sigma_s^2=\sum_j D_{sj}^2 f(s_j)|v_{sj}|$.
* For all $m_s\ge4$, including infinity, the relative approximation is
  $E_n=( (v_s,J_sv_s)+o_p(1))\,B_{n,s}$ conditionally on $S_n=s$, where
  $B_{n,s}$ maximizes $\sigma_s W(u)-\sqrt n L_s(u)$ over a small fixed
  symmetric interval about zero, independently of the selector.

In particular put $X_n(b)=\log^+(1/\|\hat t_n-S_n\|)/b_n$ and define
$Y_n(b)$ similarly for the error in heights. Use $+\infty$ for exact hits.
For $b_n=\log n$,

$$
(S_n,X_n(b),Y_n(b))\ \Rightarrow\
\sum_{s\in S}p_s\,\delta_{(s,\rho_s,\rho_s)}. \tag{3}
$$

A nonconstant limit at this normalization is possible precisely when the
orders differ. This is where the uniqueness hypothesis in VI matters.

### Proof of the conditional limits

Work at a single $s$ and suppress its subscript. The stationary mean and
Hessian identities on [VI, p. 3](histogram-universal-laws.pdf) are local.
In particular $V$ is positive semidefinite and tridiagonal with nonzero
neighboring entries. Its block after deleting the first row and column is
positive definite, since a null vector starting with zero must vanish by
the row recurrence. Hence $\tau$ exists by the implicit function theorem.
The local loss is $L(u)$ plus a term bounded above and below by positive
multiples of $\|t-\tau(u)\|^2$ at $t_1=s_1+u$. For $k=2$ this term is zero.
Thus $L''(0)>0$ is equivalent to $V$ positive definite. In every case $v_1=1$.

In the quadratic case apply (1) and Brownian scaling at $r=n^{-1/3}$.
The rescaled cost $\sqrt{n/r}\,\Delta(rh)$ converges on compact sets to
$h^\top Vh/2$ and dominates a fixed positive multiple of $\|h\|^2$ on
the expanding cube. The Brownian field grows subquadratically almost surely,
so the rescaled maximizers are tight. The separation argument on compact
cubes gives uniqueness. Brownian oscillation excludes the origin.

For the remaining cases start with the **Brownian** maximizer in (1).
For fixed first displacement $u$ the gain over $\tau(u)$ is at most

$$
K z^{3/8}-c\sqrt n z^2,\qquad z=\|t-\tau(u)\|,\qquad K=O_p(1),
$$

by the Hölder bound on the finitely many local motions. With high probability
the maximizer is interior and the curve point is feasible. Hence there
$z=O_p(n^{-4/13})$, and the maximum gain from leaving the curve is
$O_p(n^{-3/26})$. Restrict to an interval of $u$ where the whole curve lies
in the cube. Since $\tau(u)-s=vu+O(u^2)$,

$$
Z(\tau(u)-s)=\sigma W(u)+O_p(|u|^{3/4})
$$

with a simultaneous bound. Indeed $W(u)=Z(vu)/\sigma$ is two-sided Brownian
motion, and the time errors are quadratic. It follows that the first
coordinate of the vector maximizer is within $O_p(n^{-3/26}+r^{3/4})$
in scalar score of $B_{n,s}$ whenever both lie in $[-r,r]$.

At $r_*=n^{-1/5}$ the normalized drift $\sqrt{n/r_*}\,L(r_*u)$ vanishes
on compact sets since $L(u)=O(u^4)$. Hence $|B_{n,s}|/r_*\to\infty$
in probability by comparison with larger rescaled intervals. Both locations
tend to zero by the strict local gap. Apply the one-dimensional separation
bound on dyadic shells from $r_*$ to $r_0$. With tight constants bounded,
the cost is of order $n^{-3/26}/\sqrt{r_*}+r_0^{1/4}$, arbitrarily small
as $n$ increases and $r_0$ decreases. Thus the first coordinate divided
by $B_{n,s}$ tends to one. The transverse error is negligible relative to
$|B_{n,s}|$. Taylor expansion of $\tau$ and (1) prove the third assertion.

For finite $m\ge4$ rescale the scalar experiment by $n^{-1/(2m-1)}$.
The compact convergence and coercive bound from the quadratic case apply
with power $m$. At infinite order repeat the escape argument with
$r_*=n^{-\gamma}$ for every $\gamma>0$, using $L(u)=O(|u|^q)$ for arbitrarily
large $q$. The exponent is therefore zero. Full column rank of $J$ gives
(3) for heights as well. All these comparisons use the independent family
in (1), so conditioning on the selected label introduces no tilt.

## Prescribing the orders together

**Paper. Existence with fixed selection probabilities.** Fix $k,\phi$ as
in the setting and an integer $q\ge2$. There are $q$ distinct partitions
and a single vector of selection probabilities such that **every** assignment
of orders $m_i\in\{2,4,6,\ldots,\infty\}$ is possible at those partitions.
The realizing densities can be smooth, positive and strictly increasing
with derivative everywhere positive, in any prescribed $H^1$ neighborhood
of the uniform density. The partitions and weights can depend on this
neighborhood. Bin heights and density values at all their cuts stay fixed.
If all orders are finite the density can even be a polynomial.

### Making a short interval of equal scores

Start from a regular increasing baseline $f_0(x)=1+\epsilon(x-1/2)$
with $\epsilon>0$ small, as in [VI, p. 2](histogram-universal-laws.pdf).
The order-$\epsilon^2$ term of the population score is a positive multiple
of $1-\sum w_i^3$. It has a unique interior maximum of negative definite
Hessian, which persists by the uniform expansion and its local $C^2$
version. Denote the optimal cuts by $s^0$ and the maximum by $M_*$.

In a fixed box about $s^0$, free the cumulative mass $z$ at the first
cut $s^0_1+h$, retaining the baseline CDF at all other cuts. Reoptimize
the other cuts and write their vector as $Y(h,z)$ and the score as $Q(h,z)$.
The transverse Hessian is negative definite and $Q_z=D_1\ne0$ at the
baseline. Thus for small $h,l$ solve smoothly for $z=Z(h,l)$ giving
$Q(h,Z(h,l))=M_*-l$. This is the local inversion of
[VI, p. 6](histogram-universal-laws.pdf).

Take $F_*(s^0_1+h)=Z(h,L(h))$ for a nonnegative smooth $L$ of sufficiently
small $C^2$ norm. To allow several zeros of $L$, first form the patch for
$L\equiv0$. The CDF and first derivative agree with the baseline at $h=0$
by stationarity. Its second derivative there is positive. Indeed the
profiled score is constant, so the Hessian annihilates the tangent
$v=(1,-V_{--}^{-1}V_{-,1})$ to the maximizing curve. The block and cross
entries are unchanged. For the increasing baseline $J$ has positive
nonzero entries and $V$ has negative neighboring entries. The inverse of
the positive definite transverse block is entrywise positive by the series
in VI, p. 3, so $v$ and $Jv$ are positive. For $k=2$ use $v=1$. The
first Hessian row gives

$$
D_1 F_*''(s^0_1)=
-\big[J^\top\operatorname{diag}(w_i\phi''(a_i))Jv\big]_1<0,
\qquad D_1<0.
$$

Patch $F_*$ into $F_0$ by $F=F_0+\chi(h)(F_*-F_0)$ inside $|h|<a$,
away from the other cut neighborhoods. For the zero profile the difference
and its first two derivatives are $O(h^2),O(|h|),O(1)$. A smooth cutoff
from zero to one in $\log(a/|h|)/T$ over $[0,1]$, constant beyond, gives
$|h\chi'|+|h^2\chi''|=O(1/T)$. For large $T$ and small $a$ the patched
$F',F''$ are positive, and the density changes by $O(a)$ uniformly and
$O(\sqrt a)$ in $H^1$. The gap outside the fixed box persists by uniform
continuity of the score in the density. **Fix the cutoff now.** All these
strict conditions persist for sufficiently small $\|L\|_{C^2}$ by continuity,
even if $L(0)>0$.

### Choosing the ties

Choose distinct $h_1,\ldots,h_q$ strictly inside the interval where
$\chi=1$. By strict monotonicity of $Q$ in its mass argument, the patched
profiled score lies between the baseline score and $M_*-L(h)$. If $L$
vanishes exactly at the chosen points, equality to $M_*$ occurs exactly
there. Shrink the fixed box beforehand so the remaining maximization is
strictly concave throughout. Therefore the only maximizers are

$$
s^i=(s^0_1+h_i,Y(h_i,Z(h_i,0))),\qquad 1\le i\le q.
$$

At each zero $L'=0$. Consequently the CDF and density at every cut, the
tangent and the noise coefficient there are fixed independently of the
order. In particular the common refinement cell probabilities and all the
score jumps are fixed. This preserves the entire Gaussian comparison law.

On small disjoint neighborhoods prescribe $L(h_i+u)=c_i u^{m_i}$ at
finite orders, or a smooth positive profile flat at zero at infinite
orders, for example a small multiple of $\exp(-1/u^2)$ extended by zero.
Use smooth cutoffs between these profiles and a positive constant elsewhere.
With neighborhoods and cutoffs fixed, sufficiently small coefficients,
constant and profile norms meet the $C^2$ requirement. The argument
also permits flat profiles that are positive off the center and sufficiently
small in $C^2$.

### Two rates for a polynomial density

For finite orders let $m=\max_i m_i$. Approximate the constructed CDF
in $C^m$ by polynomials, preserving all derivatives through order $m$,
including values, at the endpoints and every cut of every optimum.
Indeed approximate the highest derivative uniformly and integrate back,
then correct the finitely many derivative errors by Hermite interpolation
at fixed nodes. This correction tends to zero in $C^m$. The polynomial
CDF still has positive first and second derivatives.

At each $s^i$, Taylor's theorem at the individual cuts bounds the score
change at $s^i+h$ by $C\eta\|h\|^{m_i}$ for $C^m$ approximation error
$\eta$. The original gap is at least $c\|h\|^{m_i}$ locally by the
transverse quadratic bound and the profile. Thus no maximizer is gained
or lost for small $\eta$, using the compact gap elsewhere. The score
derivatives through order $m_i$ at the center are unchanged. So are the
profile derivatives through that order, by implicit differentiation of
the transverse stationarity equations through order $m_i-1$ and the
envelope identity. All prescribed orders and all selection weights survive.

**Paper.** Take two optima of orders 2 and 4. By (3) both error
exponents at denominator $\log n$ converge jointly to $(R,R)$, where

$$
\Pr(R=1/3)=\Pr(R=1/7)=1/2.
$$

No positive deterministic scale makes the cut error divided by that
scale both tight and bounded away from zero in probability. Together
these properties would force the normalized log error
to differ from a deterministic sequence by $o_p(1)$. Both optima have finite order.

### An explicit degree-six density

**Lean.** For two bins and least squares,
[`population_maxima`](../../lean/FixedBin.lean) and
[`gap_bounds_of_interior`](../../lean/FixedBin/Gap.lean)
locate the optima at $1/2$ (quartic) and $11/20$ (quadratic).
See [the sample theorem](#two-rates-in-lean) for the precise fit and limit law.

**Paper.** The tangent construction below explains how to find the coefficients.
The formal proof uses the resulting algebraic constants directly. Set
$y=2t-1$, $a=1/10$ and

$$
K(y)=\frac{(1-y^2)^{-1/2}-1-y^2/2}{y^4},\qquad K(0)=3/8.
$$

Replace $K$ by its tangent $c+dy$ at $a$, so $d=K'(a)$ and
$c=K(a)-ad$. Let

$$
P(y)=1+y^2/2+y^4(c+dy),\quad V(y)=(1-y^2)P(y),\qquad
F(t)=t-V(2t-1)/16.
$$

The power series of $K$ starts with $3/8+(5/16)y^2$ and has decreasing
positive coefficients in $y^2$. In particular $K''>0$ on $(-1,1)$,
$0<d\le(5/16)2a/(1-a^2)^2<0.07$ and $0.36<c<3/8$ by strict convexity
and $K(a)\ge3/8$. Thus $P>0$, $|V'|<5$ on $[-1,1]$ by summing absolute
coefficients, and

$$
V''=-1-y^2[12(1/2-c)-20dy]-y^4[30c+42dy]<0.
$$

Both brackets are positive. Hence $F$ has the correct endpoints and
$f=F'$ is a positive, strictly increasing polynomial of degree six.
The elementary two-bin identity gives

$$
M(t)=1+\frac{(F(t)-t)^2}{t(1-t)}
    =1+\frac{(1-y^2)P(y)^2}{64}.
$$

The difference $(1-y^2)^{-1/2}-P(y)=y^4[K(y)-c-dy]$ is nonnegative,
with zeros only at $0$ and $a$, of orders four and two. The score gap
from $1+1/64$ has the same orders by factoring the difference of squares.
The endpoints have score one. This verifies the exact tie and orders
without numerically locating the maximizers.

## Simultaneous universality

**Paper.** Keep the [prescribed orders and fixed weights](#prescribing-the-orders-together).
Let $I$ index the infinitely flat optima, with $I$ nonempty. Fix in advance a countable family
of positive deterministic sequences $b_n\to\infty$, each with
$\liminf b_n/\log n=0$. A **single** smooth positive increasing density
can realize the following for every member $b$ of the family.

Choose any probability law $\nu_i$ on $\{-1,+1\}\times[0,\infty]$ for each
$i\in I$. Use the compact topology on the extended half-line. There is
**one deterministic subsequence** with $b_n/\log n\to0$ along which,
simultaneously for every $i\in I$,

$$
\mathcal L\left(
 \operatorname{sgn}(\hat t_{n,1}-s^i_1), X_n(b), Y_n(b)
 \ \middle|\ S_n=s^i\right)
\ \Rightarrow\ \mathcal L(A_i,U_i,U_i),
\qquad (A_i,U_i)\sim\nu_i .
$$

Choose any sign on an exact hit. Its conditional probability vanishes.
For the finite orders both exponents tend conditionally to $+\infty$ on
this same subsequence. The selector probabilities still tend to $p_{s^i}$.
The targets are separate conditional laws. No joint law of unobserved
fits at all the other optima is being prescribed.

### A common sequence of sample sizes

At each flat center use the [local profile construction](#choosing-the-ties)
with $L(h_i+u)=\sigma_i\ell_i(u)$ near zero, where $\sigma_i=\sigma_{s^i}$
is already fixed. By the conditional approximation above it suffices to
control the scalar maximizer of $W(u)-\sqrt n\,\ell_i(u)$ at each center.
A strict local gap excludes distances outside the prescribed interval with
probability tending to one. Ratios of the two error norms to the absolute
scalar maximizer tend to positive constants conditionally, and the sign
of the first cut agrees with high probability since $v_1=1$.

We synchronize the finite-law construction of
[VI, pp. 7–10](histogram-universal-laws.pdf). List all pairs of a sequence
$b$ and a tuple of finite rational laws, with each pair recurring infinitely
often. Use positive rational masses and distinct finite positive rational
exponents within each law. These tuples are dense, even for repeated
exponents with different signs or atoms at zero and infinity, by small
perturbations and truncation.

At stage $j$ consider one component of the tuple, suppressing $i$. Write
its masses as $\pi_l$ on $(e_l,x_l)$ with $0<x_1<\cdots<x_m$. For a
prospective common sample size $n$ set

$$
\begin{aligned}
R_l&=\exp(-b_n x_l),\qquad R_{m+1}=\exp(-b_n(x_m+1)),\\
q_l&=\frac{\pi_l}{\pi_l+\cdots+\pi_m},\quad
c_{l,e_l}=\Phi^{-1}(1-q_l/2),\qquad c_{l,-e_l}=j .
\end{aligned}
$$

Here $\Phi$ is the standard normal CDF. For $u\ge0$ and sign $e$, add to
$\ell_i(eu)$ the stage function

$$
B_{j,i,e}(u)=n^{-1/4}U(u/R_1)+
\sum_{l=1}^m c_{l,e}\sqrt{R_l/n}\,Q(u/R_{l+1}).
$$

Use a smooth nondecreasing step $Q$ zero through 1, one from 2 onward and
strictly between on $(1,2)$. Use $U(v)=0$ for $v\le1$ and
$U(v)=\exp[-1/(v-1)]$ otherwise. The final profile is the sum over $j$.

Fix a common small radius $\eta$ inside all the local intervals and a
tolerance $\epsilon_*>0$ small enough for patching after multiplying by the
$\sigma_i$. At each stage choose $n=n_j$ larger than every previous index.
Impose the following bounds for **all** components and signs at once.

* $b_n\ge j$, $b_n/\log n\le1/j$, $2R_1<\eta$, $2R_{l+1}<R_l$.
  Require every $2R_1$ to lie below the smallest auxiliary radius
  $R_{m+1}$ over all components of every earlier stage.
* $\sum_{a>l}c_{a,e}\sqrt{R_a/R_l}\le 2^{-j}$ for each $l$.
* The $C^{j+2}$ norm of each stage function on its local interval is at
  most $2^{-j}$ times the minimum of $\epsilon_*$ and the values of
  $\sqrt{R_m/n}$ over all components of all earlier stages.

At fixed $j$ these are finitely many requirements. Along a subsequence
with $b_n/\log n\to0$, all successive radius ratios vanish and each
$R_{m+1}^{-1}=n^{o(1)}$. Derivatives of order up to $j+2$ are bounded
by a stage constant times $n^{-1/4}R_{m+1}^{-(j+2)}$, tending to zero.
This proves feasibility. The series converge in every fixed derivative
order. Every summand vanishes around zero, so the sums are flat there,
join smoothly across zero and have arbitrarily small $C^2$ norms. The
increasing tail of $U$ makes each side strictly increasing away from zero.

### Why the common schedule works

Follow repetitions of a **fixed tuple**. For each component, older stages
vanish up to $2R_1$ and all future terms together are at most
$2^{-j}\sqrt{R_m/n}$. Thus on $2R_{l+1}\le u\le R_l$,

$$
\left|\sqrt{n/R_l}\,\ell_i(eu)-c_{l,e}\right|\le 2^{1-j}.
$$

Outside $2R_1$ the barrier costs at least $n^{1/4}U(2)$ in Brownian score
units, while inside $2R_{m+1}$ the positive gain is $o_p(\sqrt{R_m})$.
For region $2R_{l+1}<|u|\le2R_l$, rescale distance by $R_l$ and score by
$\sqrt{R_l}$. Brownian motions on these scales converge jointly on bounded
intervals to independent motions within this component. Their marginal
laws are fixed and cross-covariances are $O(\sqrt{R_a/R_l})$ for $a>l$.

The undesired side costs at least $j-o(1)$. Beyond rescaled distance
$1+\delta$ for any fixed $0<\delta<1$, the cost diverges on both sides,
by $U$ for $l=1$ and by the preceding step for $l>1$. Both preceding
thresholds are bounded away from zero because only the last requested
threshold is zero. Between $1$ and $1+\delta$ the cost cannot decrease.
By continuity, taking $\delta\downarrow0$ gives joint limiting regional
maxima $H_l-c_{l,e_l}$ with $H_l$ independent Brownian maxima on $[0,1]$.
Their maximizing locations in rescaled units are almost surely unique
and interior, so the shrinking central hole does not affect the limit.

The first positive region wins. Earlier gains are negative and later ones
are negligible on its scale. Formally restrict the limiting gains to be
bounded and bounded away from zero, then remove the restriction using
their continuous laws. The last region has positive limiting gain almost
surely. The reflection principle gives success probability $q_l$ at test
$l$, so the first success has mass $q_l\prod_{a<l}(1-q_a)=\pi_l$. Given
that win the sign tends to $e_l$ and the log distance differs from
$\log R_l$ by $O_p(1)$. This proves convergence for each fixed tuple.

Finally approximate the desired tuple by a sequence of listed tuples.
At step $j$ take a sufficiently late occurrence to put every conditional
law within $1/j$ of its finite target in bounded Lipschitz distance.
There are finitely many labels and each has positive limiting probability.
This proves the simultaneous assertion without assuming independence
between different labels' local motions.

### Exactly which mixtures occur

**Paper.** For $b$ in the prescribed family, set $d_n=(\log n)/b_n$. On a subsequence
with $d_n\to d<\infty$, (3) gives masses $p_s$ at $(d\rho_s,d\rho_s)$.
A zero multiplier gives only $(0,0)$. On subsequences with $d_n\to\infty$
the exact set of limits of $(X_n(b),Y_n(b))$ for the constructed density is

$$
\left\{
(1-p_{\rm flat})\delta_{(\infty,\infty)}
+\sum_{i\in I}p_{s^i}\,\mathcal L(U_i,U_i)
:\ \mathcal L(U_i)\in\mathcal P([0,\infty])
\right\},\qquad p_{\rm flat}=\sum_{i\in I}p_{s^i}.
$$

Indeed the finite orders force the displayed atom, and the height and
cut norms are comparable by (1). Taking further subsequences for the
finitely many conditional laws proves necessity. The common schedule
proves sufficiency. Every convergent subsequence has a further one on
which $d_n$ converges in $[0,\infty]$, so these cases exhaust the limits.

With two optima, one quadratic and one flat, $b_n=\log\log n$ therefore
gives exactly half the mass forced to infinity and half free, possibly
also at infinity. On the ordinary $\log n$ scale the same density gives
equal probabilities at $1/3$ and zero. With two flat optima the conditional
laws can both be arbitrary on the smaller normalization.

## The regular limit in Lean

**Lean.** This is the regular limit of [Note I, p. 4](histogram-curvature.pdf#page=4)
for a unique optimum. The theorems are
[`square_law`](../../lean/CutLaw/Main.lean) for least squares and
[`likelihood_law`](../../lean/CutLaw/Main.lean) for likelihood, both in
`OracleCount.FactorFour.CutLaw`. No human has read them.

**Setting.** Fix $k\ge2$ and $w>0$. Let $f$ be a density on $[0,1]$ that is
positive and $C^1$. Consider cuts whose bins all have width at least $w$.
For cuts $t$ let $a_i(t)$ be the average of $f$ over bin $i$ and
$L(t)=\int(f-a(t))^2$ the loss of the best histogram with these cuts.
Assume that

* $L$ has a unique minimum $s$ over these cuts,
* all bins of $s$ are wider than $w$,
* the second derivative of $L$ at $s$ is positive definite in the interior cuts.

From $n$ independent observations fit cuts $\hat t_n$ by least squares, by a
measurable rule. On every sample the training score must be within $o_n$ of the
best, where $n^{2/3}o_n\to0$. The heights $\hat a_n$ are the empirical masses
divided by the widths, and $\hat L_n$ is the loss of the fit.

**Limit process.** Let $W_1,\ldots,W_{k-1}$ be independent two-sided Brownian
motions. For a displacement $u$ of the interior cuts put

$$
Z(u)=\sum_{j=1}^{k-1}2\,(a_j-a_{j+1})\,W_j\big(f(s_j)u_j\big)-Q(u),\qquad
Q(u)=\tfrac12u^\top\nabla^2L(s)\,u .
$$

Here $a_j=a_j(s)$. Almost surely $Z$ has a unique highest point $U$.
With $u_0=u_k=0$ write

$$
(Ju)_i=\frac{(f(s_i)-a_i)u_i-(f(s_{i-1})-a_i)u_{i-1}}{s_i-s_{i-1}} .
$$

**Theorem.** Jointly,

$$
\big(n^{1/3}(\hat t_n-s),\;n^{1/3}(\hat a_n-a(s)),\;n^{2/3}(\hat L_n-L(s)),\;n^{2/3}g_n\big)
\Rightarrow\big(U,\;JU,\;Q(U),\;Z(U)\big),
$$

where $g_n$ is the gain in the training score over the histogram with cuts $s$
and heights $a(s)$. The means converge too,

$$
n^{2/3}(E\hat L_n-L(s))\to E\,Q(U),\qquad n^{2/3}\,E(\text{test score}-\text{training score})\to4\,E\,Q(U).
$$

So the heights have the same slow rate as the cuts, and to first order they are
a function of the cuts. The error of the empirical masses is only $n^{-1/2}$.
The factor four is [`factor_four`](../../lean/FactorFour/Main.lean).
It holds since $E\,Q(U)=\frac13E\,Z(U)$
([`mean_curve`](../../lean/CutLaw/Mean.lean)).

**Likelihood.** The same holds with three changes. The loss is
$\mathrm{KL}(f\Vert a(t))$ and the assumptions are on its minimum. The factor
$2(a_j-a_{j+1})$ becomes $\log a_j-\log a_{j+1}$. In the loss and the training score the
fitted histogram is mixed with the uniform density with weight $1/n$, since
otherwise the loss can be infinite. The fit itself uses the plain likelihood, and
the heights in the limit are the unmixed ones. By
[`line_best`](../../lean/FactorFour/LikeExample.lean) the assumptions hold for
$f=\frac12+x$ and two bins.

**Example.** Take $f(x)=\frac12+x$, two bins and $w=\frac1{10}$. The best cut is
$\frac12$, the best heights are $\frac34$ and $\frac54$, and the loss is
$\frac1{48}$. Let $V$ be the point where $W(v)+v^2/4$ is smallest. There are fits
with tolerance $1/(n+1)$, and for them

$$
\Big(n^{1/3}(\hat t_n-\tfrac12),\,n^{1/3}(\hat a_1-\tfrac34),\,n^{1/3}(\hat a_2-\tfrac54),\,
n^{2/3}(\hat L_n-\tfrac1{48})\Big)\Rightarrow\Big(V,\tfrac V2,\tfrac V2,\tfrac{V^2}4\Big)
$$

([`half_law`](../../lean/CutLaw/Example.lean)). **Paper**, by Brownian scaling:
$V$ has the law of $4^{2/3}$ times the point where $W(v)+v^2$ is smallest.

**Proof.**

1. The training gain near $s$ is noise minus excess loss, with an error that is
   small next to the excess loss (`Scores`). The KMT coupling replaces the noise by
   Brownian motions. Both steps come from the proof of `factor_four`.
2. On a good event the fitted cuts are close to a displacement that nearly
   maximizes the Gaussian process ([`shadow`](../../lean/CutLaw/Shadow.lean)).
3. The limit process has one highest point almost surely
   ([`ae_peak`](../../lean/CutLaw/Peak.lean)), and near maximizers of paths close to it
   lie close to that point ([`stable`](../../lean/CutLaw/Peak.lean)). This gives the
   law of the cuts and the gain ([`place_law`](../../lean/CutLaw/Weak.lean)).
4. The heights and the loss follow by Taylor expansion at $s$
   ([`report_law`](../../lean/CutLaw/Report.lean)).
5. Multiply $Q$ by $b$. By scaling the mean height of $Z$ changes by the factor
   $b^{-1/3}$, and the derivative at $b=1$ is $-E\,Q(U)$.

**What Note I has beyond this.** It is still **Paper** for several optima, for a width floor
that shrinks with $n$, for a tolerance that is $o_p(n^{-2/3})$ only in
probability, and for $f\in H^1$ that is differentiable just at the best cuts.
[`CutLawCheck.lean`](../../lean/CutLawCheck.lean) prints the axioms.

## Two rates in Lean

**Lean.** For [the degree-six density](#an-explicit-degree-six-density),
[`OracleCount.FixedBin.two_rates`](../../lean/FixedBin.lean) gives a joint
limit under the original i.i.d. sample law. Use two bins and least squares,
with left mass $n^{-1}\#\{i:X_i<t\}$ and heights given by the two empirical
masses divided by their widths. For every $n\ge1$ take any measurable rule
returning a cut in $[w_n,1-w_n]$ whose score is within $1/n$ of the feasible
supremum on every sample. Assume $0<w_n\le1/2$, $w_n\to0$ and $\sqrt n\,w_n\to\infty$.
[`exists_fitsWidths`](../../lean/FixedBin/WidthFit.lean) proves existence,
including for irrational floors. The unconditional
[`counterexample`](../../lean/FixedBin.lean) takes $w_n=n^{-1/4}/2$.

Let $S_n$ be the nearest of $1/2$ and $11/20$, choosing $1/2$ at the midpoint.
Write $D_n=|\hat t_n-S_n|$ and $H_n=\|\hat a_n-a(S_n)\|_\infty$. For
$E_n(x)=\log^+(1/x)/\log n$, with $E_n(0)=+\infty$ and $n\ge2$, the limit is

$$
(S_n,E_n(D_n),E_n(H_n))\Rightarrow
\tfrac12\delta_{(1/2,1/7,1/7)}
+\tfrac12\delta_{(11/20,1/3,1/3)}.
$$

The underlying [`width_rates`](../../lean/FixedBin/WidthRates.lean)
bound is stronger. Set $r_n(1/2)=n^{-1/7}$ and $r_n(11/20)=n^{-1/3}$.
For every $\epsilon>0$ there are $0<b<B$ such that, eventually, with
probability at least $1-\epsilon$, **both** errors lie in
$[b\,r_n(S_n),B\,r_n(S_n)]$. The constants and sample size threshold
are uniform over the fits. [`rates`](../../lean/FixedBin/Rates.lean)
gives the same bounds on the fixed interval $[1/10,9/10]$.
In both settings [`SharpRates.no_deterministic_rate`](../../lean/FixedBin/Rates.lean)
rules out any deterministic scale making either normalized error both
tight and bounded away from zero in probability. A band succeeding with
high probability would have to overlap both rate bands, whose scales
have diverging ratio.

### Proof order and local tools

1. [`f_degree_six` and `h1`](../../lean/FixedBin/Density.lean) certify
   the polynomial law. Lean uses
   $c=-50150+49400000\sqrt{11}/3267$ and
   $d=401000-395000000\sqrt{11}/3267$ directly. In
   [`gap_bounds_of_interior`](../../lean/FixedBin/Gap.lean), exact
   factorization and rational bounds on $\sqrt{11}$ give, for $0<t<1$,

   $$
   \tfrac1{25}(t-1/2)^4(t-11/20)^2
   \le 65/64-M(t)\le
   \tfrac54(t-1/2)^4(t-11/20)^2.
   $$

2. [`exists_fit_interval`](../../lean/FixedBin/Empirical.lean) uses
   rational cuts clamped to the feasible interval. Approaching from
   below preserves the strict-left count even at repeated observations.
   [`interior`](../../lean/FixedBin/Interior.lean) uses
   [DKW](../../lean/Penalised/DKW.lean) and the fixed exterior gap to put
   the fitted cut in $[1/10,9/10]$ with high probability.
3. At a center $s$ of order $m$, set $r=n^{-1/(2m-1)}$ and use
   $u=(F(t)-F(s))/r$. This exact change of time keeps the Brownian
   increment at its true endpoints. [`expansion`](../../lean/FixedBin/Expansion.lean)
   uses the quadratic score identity and the
   [density KMT coupling](../../lean/Penalised/EmpiricalKMT.lean).
   In the score multiplied by $\sqrt n$, Brownian increments and the
   loss at distance $r$ balance because $\sqrt n\,r^m=\sqrt r$.
4. The key is to bound **all** competing cuts but find just **one**
   improving trial at each center. After division by $\sqrt r$,
   [`dip`](../../lean/FixedBin/Cone.lean) supplies a profitable
   rightward trial with high probability. For arbitrarily small $a>0$,
   [`cone`](../../lean/FixedBin/Cone.lean) bounds the absolute Brownian
   increment by $a+L|u|$ with high probability for sufficiently large $L$.
   Near zero this cannot match the trial. Far away, the loss grows at
   least as a constant times $|u|^m$ on the side belonging to $s$.
   [`localized`](../../lean/FixedBin/Comparison.lean) gives both bounds.
5. [`fit_on_good`](../../lean/FixedBin/Bounds.lean) combines the two
   neighborhoods on one sample. The local improvements vanish on the
   $\sqrt n$ score scale, leaving a [nondegenerate centered Gaussian
   difference](../../lean/FixedBin/Center.lean) at the centers. This gives
   even odds without assuming independence of the winner and the local
   paths. Mass conservation bounds the height error below by the cut error
   times the population height jump. The direct sampling error is
   negligible for the upper bound. [`SharpRates.log_limit`](../../lean/FixedBin/Limit.lean)
   then passes to the joint law, including exact hits.

### Conditional cut and height laws in Lean

**Lean.** For the [same degree-six example and fit](#two-rates-in-lean),
the winner determines both the scale and the shape of the limit law.
At $s=1/2$ the drift is quartic. At $s=11/20$ it is quadratic.
Theorems [`argmax_laws`](../../lean/FixedBin.lean) for shrinking widths
and [`fixed_argmax_laws`](../../lean/FixedBin.lean) for the fixed interval
establish this case of the [general paper result](#different-orders-at-the-winning-cut).

Let $m_{1/2}=4$, $m_{11/20}=2$, and let $c_s$ be the coefficient of
$(t-s)^{m_s}$ in $65/64-M(t)$ at $s$. The [exact factorization](../../lean/FixedBin/Gap.lean)
gives $c_s>0$. Put $a_L=F(s)/s$, $a_R=(1-F(s))/(1-s)$ and $D_s=2(a_L-a_R)$.
For a standard two-sided Brownian motion $W$, define

$$
Q_s=\underset{u\in\mathbb R}{\arg\max}\,
\left\{D_s W(u)-\frac{c_s}{f(s)^{m_s}}u^{m_s}\right\},
\qquad
H_s(u)=\frac{u}{f(s)}
\left(1,\frac{f(s)-a_L}{s},\frac{a_R-f(s)}{1-s}\right).
$$

Here $u$ measures the change in probability mass divided by $r_n(s)$.
The factor $1/f(s)$ converts the maximizer $Q_s$ to the cut coordinate.
Conditionally on $S_n=s$ the three signed errors satisfy

$$
\frac{(\hat t_n-s,\ \hat a_{n,L}-a_L,\ \hat a_{n,R}-a_R)}{r_n(s)}
\ \Rightarrow\ H_s(Q_s).
$$

In particular, both height errors are multiples of the same random
displacement in the limit. [`jointLimit`](../../lean/FixedBin/SelectorLaw.lean)
describes the joint law of the winner and the vector scaled at that winner.
Draw $S$ uniformly from the two centers, independently of $W$, and report
$(S,H_S(Q_S))$. This specifies the law of the observed winner and its
errors. It makes no claim about the joint errors of two hypothetical fits.
[`argmax_example`](../../lean/FixedBin.lean) instantiates the joint result
with $w_n=n^{-1/4}/2$.

**Proof.** Three points matter when passing from bounds to laws.

1. [`local_score`](../../lean/FixedBin/LocalScore.lean) controls the score
   uniformly on every fixed window $|u|\le R$. Subtract the center
   fluctuation from the $\sqrt n$ score and divide by $\sqrt{r_n(s)}$.
   [`local_tangent` and `local_trial`](../../lean/FixedBin/Tangent.lean)
   give the height expansion and a feasible cut for each trial $u$.
2. The same Brownian path drives the local increments and the Gaussian
   comparison of the two centers. [`zoom`](../../lean/FixedBin/Zoom.lean)
   removes the increments in $[F(s)-Rr_n(s),F(s)+Rr_n(s)]$ from the
   comparison. Its new sign is independent of the entire local path.
   The probability of changing the sign tends to zero because the
   removed contribution vanishes and the original comparison has a
   nondegenerate Gaussian law.
3. [`ae_maximizer_even`](../../lean/FixedBin/Maximizer.lean) proves existence
   and uniqueness for every even order at least two, nonzero Brownian
   coefficient and positive loss coefficient. It uses a linear growth
   bound and [Kaji's Gaussian uniqueness theorem](../../lean/FixedBin/GaussianArgmax.lean).
   For a bounded continuous test $g$, take the supremum of $g(H_s(u))$
   over rational near maximizers $u$ on the window. This [measurable upper bound](../../lean/FixedBin/FittedTest.lean)
   handles a fit within $1/n$ of the best empirical score, including jumps.
   As the windows grow and the tolerance shrinks, the
   [test integrals converge](../../lean/FixedBin/BrownianTest.lean).
   Applying the same bound to the negative test yields
   [`InteriorFits.marked`](../../lean/FixedBin/Signed.lean). Dividing by the
   winning probability, which tends to $1/2$, gives the conditional law.
   [`givenWinner`](../../lean/FixedBin/Conditional.lean) uses the original
   sample law if the event has probability zero. [`InteriorFits.eventually_cond`](../../lean/FixedBin/Conditional.lean)
   proves this convention is unused for all sufficiently large $n$.

Run the [axiom audit](../../lean/FixedBinCheck.lean) from the repository root.

```sh
lake build FixedBin
lake env lean oracle/lean/FixedBinCheck.lean
```

## Lean feasibility

The [regular limit](#the-regular-limit-in-lean) is in Lean for every fixed $k$. The theory of ties and
flat optima and the universality results remain **Paper**. We recommend leaving them there: the proofs
are long and a survey of histograms needs only the regular case.
The degree-six example adds no Lake dependency. It includes one
[Apache-2.0](../../../vendor/kmt/LICENSE) source file from Tetsuya Kaji's
lean-empirical-process, adapted to Lean modules. Its [header](../../lean/FixedBin/GaussianArgmax.lean)
records the upstream commit and changes.

### Which argmax tools fit

The following **Lean** library results are useful for extending the
example. The proof above uses Kaji's Gaussian uniqueness result and
handles the passage to the limit directly with bounded tests.

* [univariateML, `Asymptotics.Argmax.marked_winner`](https://github.com/JonasMoss/univariateML/blob/5f260529b7165213b7b88b2cf70146c4487faca9/dev/lean/Asymptotics/Argmax/Window.lean#L95)
  carries a score vector along with a compact near-maximizer.
  [`marked_window_argmax`](https://github.com/JonasMoss/univariateML/blob/5f260529b7165213b7b88b2cf70146c4487faca9/dev/lean/Asymptotics/Argmax/Window.lean#L346)
  handles tight real estimators and a real mark with a product limit.
  Use the continuous Brownian proxy and a common sample space, or adapt
  the statements to varying spaces. The raw empirical score jumps.
  The [approximate selector](https://github.com/JonasMoss/univariateML/blob/5f260529b7165213b7b88b2cf70146c4487faca9/dev/lean/Asymptotics/Basic/ApproxSelector.lean#L26)
  also assumes continuity. Its inputs include joint convergence for
  the marked comparison. For the degree-six example the
  [selector argument](#conditional-cut-and-height-laws-in-lean) works
  directly on each KMT space.
* [Tetsuya Kaji, `weakConv_localCrit_argmax_add_drift`](https://github.com/kajitetsuya/lean-empirical-process/blob/4e877e526d31a52bf60042dcdfa171d808966210/EmpiricalProcess/Statistics/ArgmaxLimits.lean#L478)
  allows varying sample spaces and bounded, possibly discontinuous
  processes on compacts. It covers the quartic drift too.
  [`weakConv_cubeRoot_argmax`](https://github.com/kajitetsuya/lean-empirical-process/blob/4e877e526d31a52bf60042dcdfa171d808966210/EmpiricalProcess/Statistics/ArgmaxLimits.lean#L770)
  **assumes** the rate bound and compact process convergence.
  [`ae_eq_of_isMax_add`](https://github.com/kajitetsuya/lean-empirical-process/blob/4e877e526d31a52bf60042dcdfa171d808966210/EmpiricalProcess/Probability/GaussianArgmax.lean#L336)
  gives at most one maximizer on a second-countable space given
  continuous drifted Gaussian paths, continuous covariance sections
  and nonzero increment variances. Use
  [`weakConv_iff_tendstoInDistribution`](https://github.com/kajitetsuya/lean-empirical-process/blob/4e877e526d31a52bf60042dcdfa171d808966210/EmpiricalProcess/Weak/Basic.lean#L103)
  to return to Mathlib for measurable estimators. A [larger theorem](https://github.com/kajitetsuya/lean-empirical-process/blob/4e877e526d31a52bf60042dcdfa171d808966210/EmpiricalProcess/Statistics/ArgmaxMaximizer.lean#L879)
  also constructs a measurable maximizer under its convergence and
  tightness assumptions. Only its source was inspected.

### Beyond two bins

* **Finite orders.** Extend the degree-six result to KL, including empty
  empirical bins. For general fixed $k$, prove the tridiagonal Hessian
  formula, invertibility after deleting the first row and column by the
  kernel recurrence, and quadratic loss transverse to the optimizing
  curve. For orders above two, use
  [`MovingArgmax.tendsto_report`](https://github.com/JonasMoss/univariateML/blob/5f260529b7165213b7b88b2cf70146c4487faca9/dev/lean/Asymptotics/Basic/MovingArgmax.lean#L102)
  on compact windows after coupling. Use trials on the curve for the
  lower bound and exclude limits off its tangent line by transverse loss.
  For several optima, prove positivity of all Gaussian winning
  probabilities and share a single motion at each distinct cut.
* **Analytic case to investigate.** For positive nonconstant analytic
  densities with least squares or forward KL, try to deduce finiteness of
  the optimal set and finite contact orders. Mathlib has the
  [implicit function theorem](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Analysis/Calculus/ImplicitContDiff.lean#L94)
  at `ContDiffAt` order $ω$ and
  [one-variable factorization](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Analysis/Analytic/IsolatedZeros.lean#L181).
  The proposed argument takes an accumulation point with smallest first
  cut in the compact interior optimal set. Local analytic profiling and
  accumulating zeros would give an optimal arc extending to its left.
  This **Conjecture** is outside the referee report.
* **Arbitrary margins and universality.** First prove the
  [quantitative separation bound](#relative-accuracy-on-all-scales)
  uniformly in the deterministic drift. Almost sure uniqueness gives no
  such estimate as the drift changes with $n$. Isolate one Gaussian
  increment between separated boxes and bound the chance of a near tie by
  its density times the allowed gap. Sum over radii and decouple the center
  scores. For VI, separate the smooth density construction from the law
  of the scalar maximizer. Start with finite target laws using Brownian
  tests on disjoint annuli. For the [diagonal choice](#a-common-sequence-of-sample-sizes),
  encode sign and compactified exponent in $\{0,1\}\times[0,1]$ via
  $x\mapsto x/(1+x)$, sending infinity to one. Mathlib supplies
  [compactness](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/MeasureTheory/Measure/Prokhorov.lean#L179)
  and [metrizability](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/MeasureTheory/Measure/LevyProkhorovMetric.lean#L702)
  of the space of laws. Prove density of the admissible finite laws by
  rounding. The Ornstein–Uhlenbeck route in V is optional.

### Reproducing the compatibility check

[The probe](check_lean.py) reads pinned Git objects from local clones of
[univariateML](https://github.com/JonasMoss/univariateML) and
[lean-empirical-process](https://github.com/kajitetsuya/lean-empirical-process).
Run from the Phorogram root with both commits available in those clones.

```sh
lake build Penalised.EmpiricalKMT HistogramAIC.Sample HaarRisk.KnotPassage
lake env python3 oracle/note/fixed-bin/check_lean.py /path/to/univariateML /path/to/lean-empirical-process
```

On Lean and Mathlib v4.37.1 the probe compiled 24 external modules,
verified compactness and metrizability, and checked 23 axiom reports
against `propext`, `Classical.choice` and `Quot.sound`. There were deprecation and unused variable warnings.
It ports univariateML's v4.36.0 probability-measure and
tactic proofs and adds module headers and a tactic import to Kaji's
v4.37.1 sources in a temporary directory. It leaves the clones and Lake
dependencies alone.

## Earlier work

**The regular fixed-bin cube-root law has a direct precedent.** Moss (2015)
already states it for cuts and fitted masses under KL and least squares.
Two different questions arise when regularity fails. Which optimum wins,
and what is the scale of the error given that winner? Even at a unique
optimum, a flat loss can make a single scale inadequate.

### The fixed-bin precedent

[Hjort (2007), *Model selection for cube root asymptotics*](https://ems.press/content/serial-article-files/46136),
§2, printed pp. 2916–2917, gives the likelihood limit for cuts with
**fixed equal bin masses**. The limiting criterion combines independent
Brownian motions and a Hessian term. Equal bin masses here restrict the
histogram model. The fitted cuts need not be sample quantiles.

The closest source is §4.5 of [Moss (2015), *Cube Root Asymptotics:
Maximal Scores and Irregular Histograms*](https://nva.sikt.no/registration/019c947b1f39-1b9166fd-c155-4d6f-b315-221bc643c164)
([thesis sources](https://github.com/JonasMoss/cuberoot)).
Theorems 4.5.6 (p. 105, KL) and
4.5.17 (p. 113, squared $L^2$) state the joint cube-root law for the cuts
and the free bin masses, and also treat prescribed masses. Example 4.5.9
works out two bins with fitted masses under KL. Assumptions A1–A5 (p. 96)
include a positive differentiable density, a unique well-separated
maximizer, negative definite Hessian and unequal neighboring heights.
The consistency discussion introduces a fixed positive width floor.
Just before Theorem 4.5.6 the thesis explicitly assumes two remaining
envelope bounds. Section 4.5.3 states the squared-loss analogues without
repeating the proofs.

**Paper.** Here is how to compare the two parametrizations at a regular
interior optimum. Write $p_i(t)=F(t_i)-F(t_{i-1})$ for the population
mass and $q_i$ for the model mass. The joint population scores are

$$
L_{\mathrm{KL}}(t,q)=\sum_i p_i\log(q_i/w_i),\qquad
L_{L^2}(t,q)=\sum_i (2p_i q_i-q_i^2)/w_i.
$$

At fixed cuts both are maximized at $q=p(t)$. Write $L$ for either
score and take the first $k-1$ masses as free coordinates. For a cut
displacement $u$, the mass displacement that maximizes the joint
quadratic term is $v=p'(t)u$. Indeed, differentiating $L_q(t,p(t))=0$
gives $L_{qt}u+L_{qq}v=0$, and $L_{qq}$ is negative definite.
The Brownian term uses only $u$. Profiling the
quadratic therefore leaves the curvature of $M(t)=L(t,p(t))$,

$$
\nabla^2M(t)=L_{tt}-L_{tq}L_{qq}^{-1}L_{qt}.
$$

Differentiating $p_i/w_i$ gives the height displacement $Ju$ of
[Note I, p. 1](histogram-curvature.pdf#page=1). Thus the height vector
moves on the cut scale. This comparison has not had an independent referee.

[Note I, p. 4](histogram-curvature.pdf#page=4) works directly with the
profiled score, a shrinking floor, approximate fits and possibly several
regular optima. The [degree-six example](#conditional-cut-and-height-laws-in-lean)
has two optima. The Hessian vanishes at $1/2$, where the loss is quartic.
It is strictly negative at $11/20$, where the loss is quadratic. This
gives different conditional rates under one fixed sampling distribution.

### Which statistic is being maximized?

**Paper.** For two bins put $p=F_n(t)$, using the chosen endpoint convention.
For $0<t<1$, expanding the bin contributions gives

$$
M_{n,L^2}(t)=1+\frac{(p-t)^2}{t(1-t)}=1+2K_2(p,t),\qquad
M_{n,\mathrm{KL}}(t)=p\log\frac pt+(1-p)\log\frac{1-p}{1-t}=K_1(p,t).
$$

Use $0\log 0=0$ by continuity. These are the pointwise criteria for the
supremum Anderson–Darling and Berk–Jones tests against uniformity.
The indexing follows [Jager and Wellner (2007)](https://arxiv.org/abs/math/0603238)
and [Jager's implementation of $K_s$](https://github.com/cran/phitest/blob/2e5566f05899da74ca28263ee1f34c6e1b29fba7/R/phitest.R#L43-L62).
These identities have not had an independent referee. They hold before
maximization. A width floor restricts the range of $t$,
and a test may inspect both sides of each jump.
A limit for the supremum value alone does not give the location of its
maximizer or the two fitted heights.

Several close histogram results concern other targets.

| Source | What the result or procedure covers |
| --- | --- |
| [Kanazawa (1988), §§3.5–3.6](https://doi.org/10.1080/03610928808829688) and [Kanazawa (1992), pp. 294–296](https://doi.org/10.1214/aos/1176348523) | A sample-spacing rule targets a Hellinger-optimal histogram. Fixed-count consistency uses uniqueness. The $n^{1/3}$ in the 1992 Theorem 1 concerns the optimal **number of cells** for a constrained mean Hellinger criterion. |
| [Rozenholc, Mildenberger and Gather (2010), pp. 3314–3315, (1)–(2) and (7)](https://doi.org/10.1016/j.csda.2010.04.021) | The same profiled log likelihood, multiplied by $n$, enters their penalized selection of partition and count. Their support is the sample range. Its endpoints matter to their discussion of unbounded likelihood with two bins. |
| [Simensen, Christensen and Hjort, *Random irregular histograms*, v2, Theorems 1–2](https://arxiv.org/abs/2505.22034v2) | Bayesian selection on a mesh, Hellinger consistency and a risk rate for positive Hölder densities. A rate for the density does not determine a signed cut error. |

### Selection, scales and subsequences

**Fitting the levels matters.** For regression stumps,
[Bühlmann and Yu (2002), Theorem 3.1](https://doi.org/10.1214/aos/1031689014)
gave a cube-root split law. [Banerjee and McKeague (2007), Theorem 2.1
and the discussion on reprint pp. 4–5](https://arxiv.org/pdf/0708.1820#page=4)
correct the quadratic drift for fitted levels. With a unique split and
positive quadratic loss coefficient, the two levels and split have a
joint limit along a line. Remark 1 (p. 8) gives two optima for the
regression function $x^2$ under uniform design on $[-1,1]$.
Their theorem assumes uniqueness.

**Ties and different rates.** [Eltzner, Assumption 3.2, Theorem 3.4 and
Corollary 3.5](https://arxiv.org/pdf/2011.14762#page=6) gives a joint
Gaussian limit for empirical minimum **values** near finitely many
population minima. For two values a nondegenerate centered contrast
already gives even limiting odds. His local Hölder assumption needs
care with indicators that jump as the boundary crosses a data point.
[Bénard et al., SIRUS supplement, Lemmas 4–5 and (3.1)](https://perso.lpsm.paris/~biau/BIAU/bbds-sf.pdf#page=8)
give Gaussian selection probabilities for tied positive CART gains on a
finite quantile grid. A continuous cut search also needs to control the
displacement within the winning neighborhood.

[Radchenko (2008), Theorem 1 and §6](https://arxiv.org/abs/0803.1942)
allows differently scaled coordinates around one target, as with the
shorth midpoint and radius. Here the winning neighborhood selects the
rate of the **same** coordinate.

**A scale without a power law.** [Cator, (1.1) and Theorems 1.1 and 1.3](https://arxiv.org/pdf/0805.1855#page=2)
balances the square of a local integrated signal against distance divided
by sample size, separately on the two sides in monotone estimation.
This is close to the balance in [Note II](histogram-margin-rates.pdf).
There the largest qualifying distance matters, and Theorem 2 tests the
ratio $R_n/R_{2n}$. [Zwingmann and Holzmann, Proposition 3, Theorem 4
and Examples 1–2](https://arxiv.org/pdf/1611.07222#page=4) illustrate
another source of two scales. Unequal one-sided powers at a quantile can
leave an atom at zero on the slower scale. [Note III](histogram-two-scale-limit.pdf)
instead uses a smooth density with flat regions in the loss on successive
distance scales. [Note IV, Theorem 1](histogram-multiscale.pdf) retains
the full moving drift when a single limiting profile is unavailable.

**One law with many subsequential limits.** [Green, *Partial attraction of
maxima*, 1975 report pp. 5–6](https://conservancy.umn.edu/bitstreams/9231cd99-1e1f-4233-ae70-2b16cce1ed81/download#page=6)
constructs one parent distribution whose affinely normalized sample maxima
realize arbitrary laws along subsequences. The dense-family and diagonal
argument has this earlier precedent. In [Note VI, Theorems 1–2](histogram-universal-laws.pdf)
the statistic is the log error of a fitted histogram. For fixed $k$ and
contrast, prescribe $b_n\to\infty$ with $\liminf b_n/\log n=0$ first.
One smooth positive density with a unique optimal partition then works
for all target laws, including joint sign and exponent laws, with the
height errors tied to the cuts.

**Scope of the search.** We screened titles from the two local lists of
[irregular histogram citations](../../../literature/irregular-count/citing-works.csv)
and [Kogure citations](../../../literature/kogure-citations.csv), followed
references and checked the passages above. For Jager and Wellner the check
used the abstract and the author's code. The search included split points,
misspecified step fits, tied extrema, mixed rates, flat drifts and partial
attraction. We found no match for the combination of a fixed smooth
density, tied optima of different orders and conditional joint
cut and height laws, or for the prescribed-normalization result in VI.
This is a targeted comparison. Priority remains unsettled.

## Rebuild from a checkout

From this directory with TeX Live (including TikZ and the Palatino fonts),
Python 3.8+ and NumPy, run

```sh
out=$(mktemp -d)
for src in histogram-*.tex; do
    pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$out" "$src" || exit 1
done
python3 check.py
```

The six standalone sources include the figures. The tracked PDFs also have
running labels and bookmarks added after typesetting. [The numerical checks](check.py)
cover the Hessian, tangent signs and the three probabilities in VI, p. 9.
