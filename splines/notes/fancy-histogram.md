# The adaptive histogram from first principles

The recommended estimator is the full-sample histogram with a local
pilot and the false-split budget. [R source](../sim/quarter_hist.R) ·
[comparisons](quarter-budget.md) · [extension to splines](spline-knots.md).

**In one sentence.** Estimate where the density changes rapidly relative
to its square root, use extra pilot resolution where the counts show a
bend, then put the same estimated amount of knot intensity in every
final bin and count the observations again.

## 1. What should a bin cost?

**Definition 1 (experiment and estimator).** Observe $n\ge3$ iid draws
from a density $f$ on a known domain $D=[0,1],[0,\infty)$ or $\mathbb R$.
Use integrated squared error with respect to $dx$. For an interval
partition $P$ with finite positive widths $w_I$, put $p_I=\int_I f$,
$N_I=\#\{i:X_i\in I\}$. Let $P f$ denote the bin averages of $f$.

**Proposition 1 (fit and risk).** Minimizing $\int g^2-2P_n g$ over
binwise constants, with $P_n g=n^{-1}\sum_i g(X_i)$, gives
$\hat f_P|_I=N_I/(n w_I)$. This is already a density. On every sample,
$$
 \|\hat f_P-f\|^2=\|Pf-f\|^2+
 \sum_I (N_I-np_I)^2/(n^2w_I).
$$
For a deterministic partition its expectation is
$$
 R_n(P)=\|Pf-f\|^2+\frac1n\left(\sum_I p_I/w_I-\|Pf\|^2\right).
$$
Complete a square on each interval, use orthogonality and then use the
binomial variance. Only the first identity holds automatically after
selecting the partition from the data.

**Definition 2 (intensity).** Write $r=n^{1/3}$ and
$Q_I=1/(rw_I)$. Thus $r\int_J Q$ counts bins on unions of complete
cells. On bounded support an intensity $q$ with finite positive mass
induces the knot density $q/\int q$. The scale of $q$ also determines
the number of cells.

**Theorem 1 (local allocation and oracle).** At a differentiability
point, the best constant on a shrinking cell incurs squared error
$f'^2 w^3/12+o(w^3)$ by subtracting the mean of the tangent line.
The leading scaled cost per unit length is consequently
$$
 j_x(q)=\frac{f'(x)^2}{12q^2}+f(x)q,\qquad
 a(x)=\left(\frac{f'(x)^2}{6 f(x)}\right)^{1/3}.
$$
Indeed $j_x(q)-j_x(a)=f(q-a)^2(2q+a)/(2q^2)$ for $q>0$.
Take $a=0$ on flat or zero regions, by convention where the cost
vanishes identically. For any $H^1(D)$ density,
$$
 n^{2/3}\inf_{P\ \mathrm{deterministic}} R_n(P)
 \longrightarrow C(f)=\tfrac32\int_D fa
 =\frac{3}{2\,6^{1/3}}\int_D |ff'|^{2/3}.
$$
For the lower bound, vanishing bias forces cells to shrink wherever
$f'\ne0$ at a differentiability point. Apply the local lower bound and
Fatou. For the upper bound clip and approximate $a$ by positive continuous
intensities on compact intervals, use their quantiles and exhaust the
domain with regular exterior cells. See the [full proof](optimal-placement.md)
and [unbounded transfer](unbounded-support.md). This is Kogure's
benchmark, with the regularity discussion in the [literature notes](literature-histograms.md).
Only $\int fa$ must be finite on the line. There need not be a probability
density of all knots there.

## 2. When should we look more closely?

Here work in a fixed window of length $H$, centered at zero, and use counts
$N_1,\dots,N_4$ from its four equal quarters. Put
$M=N_2+N_3$, $O=N_1+N_4$, $T=M+O$, $D_4=M-O$, $Z=D_4^2/T$.
An empty window never triggers refinement.

**Definition 3 (balanced grouping).** Divide a window into two groups of
equal length and equal first moment. This is equivalent to equal integrals
for every affine density, so $M\mid T=t$ is fair binomial when the density
is affine and we use the central half versus the two outer quarters.

**Proposition 2 (why quarters).** Among all balanced binary groupings,
the central half versus its complement maximizes absolute probability
separation for every convex or concave density. For convex $f$, subtract
the secant through the two ends of the central half. The residual is
nonpositive inside and nonnegative outside. Every admissible group
integrates the secant equally, so the central half minimizes the group
integral and its complement maximizes it. Reverse signs for concavity.

**Definition 4 (reference decision).** Estimate a constant slope by a
linear function of a window's two half-counts, unbiased on affine
densities. Constants force opposite coefficients and integrating $x$
fixes the normalization,
$$
 \hat b_I=\frac{4(N_R-N_L)}{nH^2},\qquad
 \hat b_{I_L}-\hat b_{I_R}=\frac{16D_4}{nH^2}.
$$

**Proposition 3 (one versus two slopes).** For a quadratic target on
the window the difference of expected squared derivative loss per unit
length, two slopes minus one, is
$$
 \frac{112p_I}{nH^4}-(1+1/n)\frac{f''^2H^2}{16}.
$$
The half-count slope has variance $16p_I/(nH^4)-b_I^2/n$ with $b_I$
the midpoint slope. Splitting quarters the projection bias and multiplies
the leading variance by eight. Since $\mathbb E(D_4^2-T)=n(n-1)
(f'' H^3/32)^2$, the unbiased estimate favors splitting just when
$$
 Z>c_n=\frac{11n-3}{4(n+1)} .
$$
The same calculation gives the pilot order $H\asymp n^{-1/5}$ by
balancing $f''^2H^2/12$ with $16f/(nH^3)$ locally. These are ordinary
slope comparisons used to design the pilot. The final histogram has its
own loss. [Full derivations](quarter-theory.md).

**Definition 5 (cost of searching).** Given $A$ candidate windows,
allow each to spend $1/A$ of its original conditional expected cost of
a false split, uniformly over affine densities. Preserve the original
decision for $A=1$. Among symmetric upper-tail rules that remove splits
from the reference decision choose the most permissive one allowed.

**Theorem 2 (budget rule).** For $B_t\sim\operatorname{Bin}(t,1/2)$,
$Z_t=(2B_t-t)^2/t$, write
$$
 W_t(E)=\mathbb E[(33+79Z_t)\mathbf1_{\{Z_t\in E\}}].
$$
Flag a window if and only if
$$
 T>0,\qquad Z>c_n,\qquad A W_T([Z,\infty))\le W_T((c_n,\infty)).
$$
For a fixed affine window $f(u)=a_0+bu$ of positive mass, put
$s=bH/(8a_0)$. Conditional on $T,|D_4|$, the expected increase in
integrated squared derivative loss is
$$
 \frac{16T}{n^2H^3}\{3+4Z+15s^2(Z-1)\}.
$$
This follows by expanding the two squared slope losses and averaging
over the two signs. The ratio of a stricter tail's cost to the original
tail's cost increases with $s^2$, since $(Z-1)/(3+4Z)$ increases.
At $|s|=1/4$ the braces multiplied by 16 give $33+79Z$.
Including the observed value and all more extreme ones gives the rule.
Sum expectations to get the one-decision benchmark, allowing overlaps.
See [proof and binomial evaluation](quarter-budget.md).

The guarantee prices a sum of hypothetical local decisions on fixed
windows. It does not price the merged histogram, missed bends or the use
of data-dependent coordinates. The selector's role in the asymptotic
histogram theorem below is separate.

## 3. The complete estimator

**Definition 6 (coordinates and pilot grids).** Work in $z=(x-c)/s$.
On the unit interval take $(c,s)=(0,1)$ and core $E=[0,1]$. Otherwise
take $s=4\,\mathrm{IQR}$ using type 7 sample quantiles and $c=0$ on the
half-line or the sample median on the line. Require $s>0$. With
$R=\max(1,\lceil\log(n+1)/4\rceil)$ take $E=[0,R)$ or $[-R,R)$.
Write $L=|E|$. All subsequent quantities through filling bins are in
these coordinates. Use right-closed bins including the left endpoint
on the unit interval, left-closed bins elsewhere.

Let $K=2\max(2,\operatorname{round}(2n^{1/5}))$ cells per unit.
Tabulate once at $8K$ on $E$, then merge pairs down through $K/2$.
Count all $A=\sum_{b=2K,4K,8K}(Lb-3)$ windows of four consecutive
cells at the indicated resolutions. Apply Theorem 2 at **all** scales.
On each base cell of width $1/K$ use the maximum of $K$ and the
resolutions of all flagged windows overlapping it in positive length.
This is the pointwise least resolution satisfying every flag.

**Definition 7 (intensity estimate).** On each grid of resolution $b$
write $F_j=bN_j/n$ and
$$
 S_j=2b(\sqrt{F_{j+1}+3b/(8n)}-\sqrt{F_j+3b/(8n)}),\qquad
 U_{b,j}=\left(\frac{[\operatorname{avg}_{k\sim j}S_k^2-2b^3/n]_+}{6}\right)^{1/3}.
$$
Here $k\sim j$ ranges over incident edges, one at an end and two in
the interior. The identity $4((\sqrt f)')^2=f'^2/f$ motivates $S$.
Linearizing at positive equal neighboring heights gives the nominal
noise subtraction $2b^3/n$. The clipped estimate need not be unbiased.
For each base cell of selected resolution $b$ restrict the full-grid
pair $(U_b+U_{b/2})/2$ to that cell. Call the assembled field $U$.
Set
$$
 \eta=n^{-1/6},\qquad V=(1-\eta)U+\eta\max(1,L^{-1}\int_E U).
$$

**Definition 8 (physical edges).** Start with $Q_0=V$. At a true
endpoint, use inward coordinate $u\in[0,1]$ on the first local fine
cell of width $h=1/b$. For count $k\ge2$ require
$\sqrt{12k}|\bar u-1/2|\ge2$. Fit
$F(1-d+2du)$ with $F=k/(nh)$ and $d$ equal to $6(\bar u-1/2)$ clipped
to $[-1,1]$. These are the mass and constrained linear least-squares
coefficients on the cell. Substitution in the oracle gives the candidate
$$
 A_e(u)=\left(\frac{4Fd^2}{6h^2(1-d+2du)}\right)^{1/3}.
$$
Use it throughout this cell only if its average exceeds the existing
constant. It is integrable even at a zero of the line. On $[0,1]$ skip
both corrections if $\operatorname{round}(r\int_E V)\le1$.
The half-line has only the left correction, the line has none.
Artificial core cutpoints get no correction. [Formula and inverse](../sim/boundary.R).

**Definition 9 (quantile grid and density).** Set
$m=\max(1,\operatorname{round}(r\int_E Q_0))$. Cut $E$ into $m$
equal-$Q_0$-mass intervals. Strict positivity makes each cut unique.
The code uses linear inversion on constant pieces and, where corrected,
the inverse of the integrated linear-power formula. On unbounded
domains append regular exterior cells of width $1/r$ from the cutpoints.
Use all $n$ observations, with height $N_I/(n w_I)$ on each cell.
Divide standardized heights by $s$ when returning to $x$. Only occupied
exterior bins are stored. R rounding uses ties to even.

**Theorem 3 (full-sample efficiency).** For each fixed $H^2(D)$ density
in exact arithmetic, the preceding histogram satisfies
$$
 n^{2/3}\|\hat f-f\|_2^2\ \longrightarrow\ C(f)
 \quad\text{in } L^1.
$$
In particular, its MISE ratio to the deterministic oracle tends to one
when $C(f)>0$. For the uniform density on $[0,1]$ the limit is zero,
so a ratio is unavailable.

**Proof by reduction.** The [local pilot result](quarter-pilot.md)
allows any measurable choice among these four resolutions. Pointwise
error of the chosen field is at most the sum of the four absolute errors.
All the pilot estimates therefore hold simultaneously, including the
slope lower bounds away from stationary points. The final field remains
constant on the common fine grid away from at most two corrected edge
cells. The number of runs of equal bin widths is
$O(KL+1+r K^{-1/3})$, sufficient for the [uniform sampling bound](uniform-sampling.md)
with polynomial minimum widths. This justifies using the same data to
place and fill the bins. The [weight argument](knot-regularization.md)
controls approximation through stationary points. For unbounded domains
use [weighted convergence and the regular tails](fancy-unbounded.md)
and the [uniform moving-coordinate argument](affine-unbounded.md).
These arguments prove the limit for the specified rule regardless of
its finite-sample detection performance. The proofs are written, with
the earlier sample-split result separately [formalized](../LEAN.md).

## 4. Decisions that remain

| Decision | What the mathematics determines | What we still choose |
|---|---|---|
| Objective and fit | Ordinary counts minimize empirical squared loss. The sharp intensity follows for this loss. | Known support, iid model, integrated squared loss, ordinary count heights as the estimator class. |
| Curvature diagnostic | Optimal grouping within balanced binary contrasts. Exact reference cutoff for a quadratic, one-window slope problem. | Two groups, symmetry, ordinary derivative loss as a proxy for final risk. |
| Price of searching | Given the criterion, $33,79$ and the conditional tail follow. | One original decision as budget, equal shares, worst slope, nonrandomized upper tails. No scan significance level remains. |
| Search grid | Order $n^{1/5}$ for a smooth derivative pilot. Least grid satisfying all flags. | Factor 4 in $K$, dyadic steps, ceiling $8K$, window stride, origin, marking every touched base cell. |
| Root pilot | Population square-root identity and leading positive-height noise scale. | $3/8$, incident-edge pooling, positive part, averaging two resolutions after cube roots. |
| Stabilization | $n^{-1/6}$ is sufficient for the stated theorem. | Mixture form, reference floor 1, multiplier 1. Neither the exponent nor its multiplier is uniquely risk-optimal. |
| Boundary fit | Linear fit and its intensity conditional on this model. | One edge cell, at least two points, threshold 2, only increasing edge mass, one-bin exception. The threshold is separate from the scan. |
| Coordinates and tails | Affine equivariance and vanishing scaled exterior loss for this schedule. | Median, four IQRs, log radius divided by four, constant 1 in exterior width. |
| Discretization | Equal-mass cuts given a field and count. | Nearest integer, minimum one bin, tie convention. |

The two most consequential unresolved choices from the [audit](histogram-audit.md)
are the resolution range relative to the physical feature size and when
to apply the edge replacement. A smooth density may still oscillate
faster than every scanned grid. No assertion of finite-sample optimality
or superiority to all competing estimators is intended.
