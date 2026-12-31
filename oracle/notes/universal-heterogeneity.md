# Universal heterogeneity and the sharp constant

The [homogeneous comparison](homogeneous-gap.md) gives the current
width and price exclusions. At [prices from 1.6](#equal-bins-at-price-two)
there is a strict comparison on an explicit class of densities.

See [the merge bound](gap-analytic.md) and [noise response](noise-response.md) for tighter exterior ranges than §4 below.

Research draft. The strict numerical conjecture remains open.
The reduction below is an equivalence. A separate result in §3
identifies the logarithmic order when heterogeneity is extreme.

## 1. Exact best constant

Use the assumptions and optimisation accuracy of the
[fixed-width theorem](h1-fixed-width.md), including the matched price.
The infimum is over fixed tuning pairs **after** taking the sample
limit. Put
$$
 J=\int |f'|^2,\quad I=\int(f|f'|)^{2/3},\quad
 r_*=\frac{3}{2\sqrt[3]6}=0.8254818122\ldots .
$$
Write $L_f(c,\lambda)$ for the limiting scaled MISE, $L_f^*$ for its
infimum. Define the universal constant
$$
 K_*=\inf_{\delta>0,\lambda\ge0}R(\delta,\lambda),\qquad
 R(\delta,\lambda)=C(\delta^{3/2},\lambda)/\delta .
$$
This is exactly the unit-slope risk of the
[homogeneous comparison](homogeneous-gap.md). Indeed set $x=\delta y$
and divide the cumulative observation by $\sqrt\delta$. The floor
becomes one, the slope becomes $\delta^{3/2}$ and the price stays
unchanged. Total squared loss is invariant and the horizon shrinks
by $\delta$. The local probability limit also holds in mean for
exact optimisers by the dyadic moment bound on $B+N$ divided by
length. Thus even the liminf in that comparison is a limit.
The [Brownian hindsight theorem](knot-noise.md#hindsight-over-all-widths-and-prices)
also gives attainment in the definition of $K_*$.

**Theorem** (**Lean**: the lower bound [`miseConstant_ge`](../lean/Penalised/Homogeneous.lean) and equality for
$3x^2$, [`square_best`](../lean/Penalised/Homogeneous.lean), with $R(\delta,\lambda)=C(\delta^{3/2},\lambda)/\delta$ as the definition).
Over all nonconstant densities in $H^1[0,1]$,
$$
 \inf_f L_f^*/I=K_*.
$$
Indeed let $D=\{f>0,\ |f'|>0\}$ and $u=(|f'|^2/f)^{1/3}$ there.
Evenness and scaling give the exact decomposition
$$
 L_f(c,\lambda)=
 \int_D (f|f'|)^{2/3}R(cu,\lambda)\,dx
 +\frac{C(0,\lambda)}c\int_{D^c}f\,dx .
$$
Both terms are nonnegative, so $L_f^*\ge K_* I$. No interchange
of minimisation with integration is needed. Conversely take
$f(x)=3x^2$. Then $u=12^{1/3}$ almost everywhere, $J=12$,
$I=12^{1/3}$ and the flat term vanishes. Varying $c$ covers every
floor. Equality follows, also for the strictly positive example
$3(1+x)^2/7$ with its own constant $u$. For $J=0$ the proposed
inequality is trivial and $L_f^*=0$ by sending $c$ to infinity.

Hence the proposed strict improvement **is equivalent to**
$K_*>r_*$. A proof using heterogeneity alone cannot evade the
unit-slope problem. The rounded decimal $0.8254818$ is slightly
smaller than $r_*$, so the comparison requires the exact threshold.

## 2. Regular bins and a conditional neighbourhood

For equal-width projection $P_h$ with $1/h$ integral,
$h^{-2}\|f-P_h f\|_2^2\to J/12$ for every $H^1$ density.
For smooth functions use Taylor expansion. The difference of the
scaled unsquared norms for $f,g$ is bounded by
$\|(f-g)'\|_2/\pi$ by interval Poincaré. Smooth approximation gives
the assertion. The integrated variance is
$(1-\sum p_i^2)/(nh)$ with $\sum p_i^2\le h\|f\|_\infty$.
Optimising gives $r_*J^{1/3}$ for the scaled regular benchmark.
For $J>0$ a bounded count cannot give vanishing bias by continuity,
and widths outside the balancing order cannot improve the constant.

Put $H_f=I/J^{1/3}$. It belongs to $(0,1]$ by Hölder, with $f'=0$
almost everywhere on the zero set. If $K_*>r_*$, regular bins
strictly win whenever $H_f>r_*/K_*$. This is open in the relative
$H^1$ topology away from constants by uniform convergence of the
densities and $L^2$ convergence of their derivatives. In particular,
if the 462 **exact** expectation tests in the homogeneous note have
minimum $D_0>0$, one may use
$K=r_*+\min(0.83-r_*,D_0)$ in this criterion. Estimated margins
do not establish its hypothesis.

### Equal bins at price two

**Corollary (Computer-assisted).** Under the fixed-width hypotheses
of §1, for a nonconstant $H^1[0,1]$ density with $H_f=I/J^{1/3}$
at least the threshold in a column, we have
$$
 \inf_{c>0,\ \lambda\ge p} L_f(c,\lambda)
 \ \ge\ r I\ >\ r_* J^{1/3}.
$$

| Least price $p$ | 1.6 | 1.7 | 1.8 | 2 |
|:--|--:|--:|--:|--:|
| Least $H_f$ | 0.99 | 0.98 | 0.96 | 0.935 |
| Risk factor $r$ | 0.834 | 0.844 | 0.860 | 0.884 |

This compares limiting mean integrated squared errors at fixed tunings.
In particular it covers least squares with the matched penalty and
twice log likelihood with penalty $2(m-1)$ at $\lambda=2$.
The [sample loss law](h1-fixed-width.md#theorem) for general fitting
powers is in Lean ([`power_mise_limit`](../lean/WidthPower/Mean.lean)). An independent AI agent checked the
deduction from that law. No human has read this corollary.

Indeed the [price bound](homogeneous-gap.md#a-lower-bound-inside-the-unresolved-region)
gives $R(cu,\lambda)>r$ throughout $D$ in §1. Drop the nonnegative
flat term and multiply $r$ by the threshold in the column. All four
products exceed $0.8255>r_*$. For $f(x)=1/2+x$ we have $J=1$ and
$$
 H_f=I=\tfrac34[(3/2)^{4/3}-(1/2)^{4/3}]>0.99,
$$
using $1.1447^3<3/2$ and $0.79371^3>1/2$. In this example equal bins
win at every price from $1.6$ on. At price two the lower bound on
the limiting risk is more than $1.06$ times that of optimally tuned
equal bins. The comparison at the best unrestricted price remains open.

## 3. A separate unconditional order result

For universal $0<b<B<\infty$ and $J>0$,
$$
 b I [\log(e/H_f)]^{2/3}\le L_f^*
 \le B I [\log(e/H_f)]^{2/3}.
$$
**Status.** Lean, [`bestMise_order`](../lean/WidthLog/Order.lean), for every nonconstant $f\in H^1[0,1]$,
zeros allowed. The Lean proof differs from the one below. For slope $\theta$, price $\lambda$ and least width 1 let
$h$ be the best score and $C$ the loss, both per unit of length. One inequality,
$h+KC\ge\frac5{18}\lambda|\theta|/\sqrt C$, holds for all $\theta\ne0$ and $\lambda\ge0$. Equal bins bound $h$ from above
and give the price cost. Cutting out single unit blocks with a large increment makes $h$ negative on a
horizon of order $e^{3\lambda}$ and gives the noise cost with $A=3$. The upper bound uses that $h$ is concave
in the weight of the loss. No human has read this. The explicit constants in the paper proof below are not in Lean.

This does not give the required numerical constant near $H_f=1$.
The upper bound is [the Gaussian comparison in §3](regular-comparison.md).
It uses only $E_f[f'(X)^2/(f(X)J)]=1$ and the one-third moment
$H_f$, so the same integration applies with zeros and unbounded slopes.

**Price cost.** Uniformly in the floor, for unit slope,
$R(\delta,\lambda)\ge b_1(1+\lambda)^{2/3}$. For bounded prices
use the positive [true-loss oracle lower bound](brownian-constant.md).
For $\lambda\ge1$ and $\delta\ge\lambda^{1/3}$ use the bias alone.
Otherwise compare to equal lengths approaching $2\lambda^{1/3}$.
The expected optimal score per length is at least
$-(1/3+1/2)\lambda^{2/3}+o(1)$. Write $v$ for the finite-horizon
mean loss per length. From [§1 of the homogeneous note](homogeneous-gap.md)
with drift parameter one, the same score is at most
$$
 v+1+\sqrt{12v}-\lambda/\sqrt{12v}.
$$
Here we dropped the negative bias term. If $v\le\lambda^{2/3}/1200$
this is at most $(1/1200+1+0.1-10)\lambda^{2/3}$, a contradiction
on long horizons. Consequently $L_f(c,\lambda)\ge b_1 I(1+\lambda)^{2/3}$.

**Noise cost.** There are absolute constants $b_2,A>0$ such that
$C(\theta,\lambda)\ge b_2\exp(-A\lambda)$ for all slopes. For
$|\theta|>1$ the floor bias suffices. For $|\theta|\le1$ repeat
only the shape step of the [common cut proof](fixed-width-constant.md)
on complete blocks of length 12. In recentered coordinates require
$\|W-MP\|_\infty\le1$ for the increments starting at the block left,
where $P=(3/2-|x|)_+$ and $M=M_0\sqrt{1+\lambda}$. A universal
$M_0$ makes the divided drift, path error and $\lambda/M^2$ small
enough for that step, with kink radii below $1/10$. Two consecutive
real cuts are then near $-3/2$ and $0$. Their intervening bin has
length below two and absolute noise increment at least $M$ for
large $M_0$, contributing at least $M^2/2$ to $N$. Different
successful blocks charge disjoint bins. By Cameron–Martin and
symmetry of the unit ball the event has probability at least
$$
 P(\|W\|_\infty\le1)\exp(-M^2\|P'\|_2^2/2)
 =P(\|W\|_\infty\le1)\exp(-3M^2/2).
$$
Average over blocks and pass to the mean limit. This proves the
noise bound without any assumption on the mass of flat regions.

**Combining.** Write $a=cJ^{1/3}$. The floor bias and the noise
cost give
$$
 L_f(c,\lambda)/J^{1/3}
 \ge\max\{a^2/12,b_2 e^{-A\lambda}/a\}
 \ge b_3 e^{-2A\lambda/3}.
$$
If $\lambda\ge 3\log(1/H_f)/(4A)$ the price cost gives the
claim. Otherwise the last display gives at least $b_3\sqrt{H_f}$,
which dominates a constant times $H_f[\log(e/H_f)]^{2/3}$ on
$(0,1]$. Take the infimum. This proves that the logarithm is
necessary for this family with a single global floor and price.

## 4. Narrowing the remaining numerical question analytically

Here is an improvement on the exterior ranges in the homogeneous
note. For unit slope,
$$
 R(\delta,\lambda)\ge0.83
 \quad\text{if}\quad
 \lambda\ge24,\quad\text{or}\quad\delta\le2\cdot10^{-9},
 \quad\text{or}\quad\delta\ge3.16 .
$$
The last case follows from the bias. Suppose otherwise that the mean
loss is at most $0.83+o(1)$ along some sequence. Write $v$ for mean
bias per length. The expected score per length is bounded above by
$$
 0.83+1/s+s\sqrt{12v}-2v-\lambda/\sqrt{12v}+o(1)
$$
by the Brownian drift bound in the homogeneous note.

**Large prices.** At $s=0.56$ and $\lambda\ge24$ the bound increases
up to $v=0.83$ and a neighbourhood thereof (differentiate).
It gives $2.724-\lambda/\sqrt{9.96}+o(1)$.

For a lower bound place windows of length $d=2.3$ at spacing $L=5.5$
and put one knot at the Brownian minimum of each. Lengths are at
least $3.2$. Discard windows within $2L$ of the horizon ends and
join to the endpoints, at bounded expected cost. For a window let
$U$ be its minimum time relative to its start, $D$ its drop to the
minimum and $V$ the Brownian increment across the window. Then
$$
 EU=d/2,\quad \operatorname{Var}U=d^2/8,\quad ED=\sqrt{2d/\pi},
 \quad E[UV]=-d\sqrt{2d/\pi}/3.
$$
Indeed $U/d$ is arcsine and conditional on $U$ the drop and rise
have Rayleigh means $\sqrt{\pi U/2}$ and $\sqrt{\pi(d-U)/2}$.
Integrate using the first and third half moments $2/\pi,4/(3\pi)$
of the arcsine law.

Successive lengths have the marginal law of $L+U'-U$ for independent
copies. The expected bias per length is $L^2/12+d^2/16$ by cubing.
The noise per length is at least $(L-d)/L^2$ by the independent
Gaussian increment in the intervening gap and Jensen for reciprocal
length. To calculate the cross term write $w_i$ for the Brownian
level at minimum $i$. The sum of the two adjacent lengths is
$2L+U_{i+1}-U_{i-1}$. In the trapezoid expression for $-2X$ the
common area has zero mean and the expected endpoint contribution is
$$
 -E[(2L+U_{i+1}-U_{i-1})w_i]=2L ED+E[UV].
$$
Indeed the dependence of the level at window start on the preceding
window contributes exactly the covariance with its increment.
At the exterior edges the expected endpoint terms are bounded by
recentering at the start of the bounded end region, whose level is
independent of its increments. Thus the comparator gives at least
$$
 \sqrt{2d/\pi}(2-d/(3L))-L^2/12-d^2/16+(L-d)/L^2-\lambda/L .
$$
At price 24 this exceeds $-4.859$, whereas the upper bound is below
$-4.880$. The lower bound decreases more slowly thereafter.

**Small floors.** It now suffices to handle $0\le\lambda\le24$.
Use $s=0.7$ in the upper bound and maximise the terms involving $v$
other than price. This gives $2.994-\lambda/3.16+o(1)$.
In unit windows spaced four apart choose one bin achieving the
largest absolute increment among $m=500000000$ disjoint equal bins.
Use the intervening gaps as bins. By the lower Mills inequality
the expected largest squared standardised increment exceeds 36,
as witnessed by the finite lower sum
$$
 \sum_{j=1}^{80}
 \left[1-\exp\left(-m\sqrt{2/\pi}\frac{\sqrt j}{j+1}e^{-j/2}\right)\right].
$$
The chosen grid positions are independent and uniform between windows.
Cubing the gap lengths as before gives bias at most $4^2/12+1/24$
per length including the tiny bins. The cross term has zero mean by
global sign symmetry. Thus the score is at least
$(36-2\lambda)/4-4^2/12-1/24+o(1)$, strictly above the upper
bound even at 24, the tightest endpoint. This proves the exclusions.

**Remaining obstruction.** By continuity of $C$ it now suffices
to prove pointwise strictness on the compact rectangle
$[2\cdot10^{-9},3.16]\times[0,24]$. No uniform slack need be
postulated on that rectangle. The existing finite reduction is
another sufficient route. Neither the comparison above nor the
Monte Carlo estimates prove strictness in the interior.
