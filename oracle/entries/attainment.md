# Matching the oracle from the sample

*Written by an AI agent. No human has read this. The literature check is incomplete.*

## The answer

**Use the sample twice.** First estimate the density. Then choose the partition whose histogram comes
closest to that estimate in squared distance. Use the original counts for every bin height. The first
estimate, called the *pilot*, guides only the choice of edges.

* **Risk.** If the pilot has mean squared $L^2$ error $o(n^{-2/3})$, a sufficiently close fit matches the [oracle](oracle-loss.md)
  to first order. On $[0,1]$ one cross-validated linear spline works for every density in $H^1$. It
  even works if we limit the partitions in advance, for example to trees, and compare with the oracle
  under the same restriction.
* **Computation.** One can match the risk in linear time. At a million observations the algorithm
  below considers all mergers of just 448 consecutive cells.
* **Bin count.** For nonuniform densities the fast rule has too few bins to reproduce the free oracle's count. A fit to the
  same spline with free edges and a small tolerance can reproduce both the count and the distribution
  of the number of observations per occupied bin.
* **Jumps.** A different first estimate gives the oracle risk to first order for every density of
  bounded variation, even on the whole line. How soon it does so depends greatly on the density.

## Setting

Draw $X_1,\ldots,X_n$ independently with density $f$. Unless stated otherwise the domain is $[0,1]$
and $f\in H^1[0,1]$, meaning that $f$ is absolutely continuous with square integrable derivative.
A partition $P$ divides $[0,1)$ into finitely many half-open intervals $I$. Write
$$
H_P|_I=\frac{N_I}{n|I|},\qquad N_I=\#\{i:X_i\in I\},\qquad
L(H)=\|H-f\|_2^2,\qquad L_*=\inf_P L(H_P).
$$
The oracle knows both $f$ and the observations. We use an infimum because it can fail to have a minimizer.
Risk is mean loss over the sample. A rule *attains* the free oracle risk if
$$
n^{2/3}\mathbb E_f[L(\widehat H)-L_*]\to0.
$$
By the [oracle limit](oracle-loss.md#1-the-least-loss) this means that $n^{2/3}\mathbb E_f L(\widehat H)\to CJ$ with $J=\int(f|f'|)^{2/3}$.
If $f$ is not uniform, the two risks therefore have ratio tending to one. For $f=1$ one bin gives $L_*=0$
almost surely, so we use the difference. All limits are for a fixed density unless stated otherwise.
The symbols are in the [common table](../README.md#symbols).

## 1. How accurate must the pilot be?

**Lean** ([`PilotNear.attain`](../lean/GeneralPilot/Compact.lean), [`compact_excess`](../lean/GeneralPilot/Excess.lean)).
Let $g=g_n$ be jointly measurable in the sample and the argument, with $g\in L^2$ for every sample.
Choose a partition with measurable loss such that, almost surely,
$$
\|\widehat H-g\|_2^2\le\inf_P\|H_P-g\|_2^2+\tau_n
$$
for a deterministic $\tau_n\ge0$. Then on that sample
$$
\sqrt{L_*}\le\|\widehat H-f\|_2\le\sqrt{L_*}+2\|g-f\|_2+\sqrt{\tau_n}.
$$
Consequently the rule attains the free oracle risk whenever
$$
\mathbb E_f\|g-f\|_2^2=o(n^{-2/3}),\qquad \tau_n=o(n^{-2/3}). \tag{1}
$$

**Why.** Compare with any $P$. Going from $f$ to $g$ costs at most $\|g-f\|_2$. Optimality up to
tolerance costs at most $\sqrt{\tau_n}$ in norm. Going back to $f$ costs another $\|g-f\|_2$. Take
the infimum over $P$, then the $L^2$ norm over samples. The root risk of the oracle is $O(n^{-1/3})$,
so squaring gives the result. No independence enters the comparison.

**Which features matter?** Consider ten observations with counts $2,3,5$ in the three thirds. Allow
just one cut, at $1/3$ or $2/3$. A pilot $g(x)=c+sx$ chooses between two histograms.

| Cut | Heights | $\int H^2$ | $\int xH$ |
|---|---|---:|---:|
| $1/3$ | $0.6,1.2$ | $1.080$ | $17/30$ |
| $2/3$ | $0.75,1.5$ | $1.125$ | $7/12$ |

**Lean** ([`heights`](../lean/AttainmentExample.lean), [`table`](../lean/AttainmentExample.lean),
[`distance_difference`](../lean/AttainmentExample.lean), [`second_cut_iff`](../lean/AttainmentExample.lean)). The second squared distance minus the first is $0.045-s/30$. Every slope above $1.35$
gives the second cut, whatever $c$ is. Adding a constant to any square integrable pilot leaves all comparisons unchanged
(Lean, [`near_shift`](../lean/SmallClaims/Shift.lean)), because each histogram integrates to one. So (1) can be stronger than needed:
the pilot $f+c$ gives the oracle loss for every $c$ (Lean, [`shift_exact`](../lean/SmallClaims/Shift.lean)).
See [ranking two pilots](../notes/pilot-ranking.md) and [averaging](../notes/pilot-averaging.md).

## 2. One pilot for many partition classes

**Lean** ([`cvSpline_risk`](../lean/GeneralPilot/Spline.lean), [`data_driven_histogram`](../lean/GeneralPilot/Spline.lean)).
Put $M=2^k$, the largest power of two with $M^3\le n$. For $q=1,2,4,\ldots,M$ take the empirical
projection onto the continuous linear splines on $q$ equal intervals. With projection kernel $K_q$,
this is $g_q(x)=n^{-1}\sum_i K_q(x,X_i)$. For $n\ge2$ choose a measurable minimizer of
$$
\operatorname{CV}(q)=\int g_q^2-\frac{2}{n(n-1)}\sum_{i\ne j}K_q(X_i,X_j).
$$
Use $q=1$ for $n=1$. The selected pilot satisfies the risk condition in (1) for every $H^1$ density.
A measurable free fit with $\tau_n=n^{-3}$ exists and attains the oracle risk.

**Why.** The squared approximation error of linear splines is $o(q^{-2})$ for fixed $f$. On each
interval the interpolating line has slope equal to the mean derivative there, and these means converge
to $f'$ in $L^2$. Estimating the coefficients costs $O_f(q/n)$. Take $q$ a small fixed fraction of
$n^{1/3}$, rounded down to a power of two, then let that fraction decrease to zero. The best candidate
beats $n^{-2/3}$. The [`cv_risk`](../lean/GeneralPilot/CV.lean) bound charges at most four times
that risk plus $O_f((k+1)/n)$.

**Lean** ([`class_data_driven`](../lean/ClassRule/Trees.lean), [`exists_near`](../lean/ClassRule/Basic.lean)).
Let $\mathcal P_n$ be any deterministic nonempty countable family of partitions, possibly changing
with $n$. Replace the free infimum by the one over $\mathcal P_n$ both for the fit and for the oracle
$L_{\mathcal P_n}$. Any measurable choice within $n^{-3}$ of the best squared distance to the selected
spline on every sample satisfies
$$
0\le\sqrt{\mathbb E_fL(\widehat H)}-\sqrt{\mathbb E_fL_{\mathcal P_n}}=o(n^{-1/3}).
$$
For nonuniform $f$ the ratio of these risks tends to one. The error bound is independent of the class.
Indeed the comparison in section 1 uses only competitors in the class, and the free risk bounds the
denominator from below. In an enumeration take the first sufficiently close fit. This covers recursive partitions
with any fixed nonempty finite menu of split patterns ([`tree_rule`](../lean/ClassRule/Trees.lean)).

At real sample sizes the oracle's risk is reached slowly, and more slowly for larger classes. **Simulation**
([data](../sim/haar_adaptive/scaling.csv), rows `Truth` and `SplineWide`): mean loss of the rule divided by that of the oracle of the same
class, averaged over six densities with 1,000 samples each. The cuts are rounded to a grid of $64(n/500)^{1/3}$ cells.

| $n$ | Halving | Cuts at 30, 50 or 70 percent | All cuts on the grid |
|--:|--:|--:|--:|
| 125 | 1.64 | 2.20 | 2.65 |
| 500 | 1.26 | 1.63 | 1.84 |
| 2000 | 1.14 | 1.37 | 1.46 |

**Lean** ([`MenuOK.finite`](../lean/SharpRisk/PooledFinite.lean)).
One can choose the pilot family as well. For each $n$ take a deterministic list of $N\ge1$ measurable
kernels with $N=o(n^{1/3})$. Each column must be in $L^2[0,1]$, with squared norm at most $Dn$ for
arguments in $(0,1]$. The operators and their transposes must have squared $L^2$ operator norms at most $A$, with $A,D$ fixed. Form the linear estimates and minimize the same score measurably. For $n\ge2$,
$$
\sqrt{\mathbb E_f\|g_{\rm CV}-f\|_2^2}
\le \sqrt{\mathbb E_f\min_j\|g_j-f\|_2^2}+A'\sqrt{N/n},
$$
where $A'$ depends on $f$, $A$ and $D$. The minimum is *inside* the expectation, so the benchmark can use the best estimate for each sample.
The [proof](../notes/pooled-pilot-sharp.md) bounds the fluctuations of both score and loss around
their respective means simultaneously over the list. A list containing the spline candidates inherits
their rate. See the five-family construction [`five_sharp`](../lean/SharpRisk/FivePilots.lean) and
[larger lists](../notes/large-pilot-class.md).

## 3. A linear-time fit

**Lean** ([`linear_time_sharp`](../lean/LinearTime/Theorem.lean), [`square_bound`](../lean/LinearTime/Work.lean)).
Keep the spline above and allow histogram edges on the regular grid of $m=(k+1)M$ cells. An exact
closest grid histogram attains the **free** oracle risk for every $H^1[0,1]$ density. The [algorithm](../notes/linear-time-sharp.md)
uses at most $161n$ units of table work for $n\ge1$, counting updates, kernel queries and predecessor
comparisons with unit-cost arithmetic.

1. Count observations on the histogram grid. On each spline cell of the finest level store sums of
   $1,x,x^2$ or equivalent interpolation weights. They suffice for all the scores because the kernels
   are affine in each argument on each cell and quadratic on the diagonal.
2. For each possible last bin $I=[i/m,j/m)$ compute its cost from prefix sums. With $p=N_I/n$ and $u=\int_I g$, it is $c(i,j)=\int_I g^2+(p^2-2pu)/|I|$.
3. Set $d_0=0$ and $d_j=\min_{i<j}\{d_i+c(i,j)\}$. Follow the minimizing predecessors back from $m$.

There are $m(m+1)/2$ candidate last bins and $m^2\le4n$. At the same time $m/n^{1/3}\to\infty$, so
the grid oracle has the free risk to first order. This last argument works for **any** deterministic
regular grid of positive size with that limit and any pilot satisfying (1), given an exact grid fit
with measurable loss ([`grid_pilot_sharp`](../lean/SharpRisk/FewBins.lean)).

**Lean** ([`many_sharp_fits`](../lean/ManyFits/Final.lean)). Many different histograms attain the risk. Let $p_n\ge1$ be integers
with $\log p_n=o(n^{1/3})$. Take any regular grid of $m$ cells with $m/n^{1/3}\to\infty$ and $m=o(n^{2/3})$,
for example the next power of two above $n^{5/12}$. One rule produces from the sample a finite family $\mathcal A_n$ of
partitions with edges on this grid. For every density in $H^1[0,1]$
$$
n^{2/3}\,\mathbb E_f\max_{P\in\mathcal A_n}L(H_P)\to CJ,
$$
and with probability tending to one the family has at least $p_n$ histograms that differ in $L^2[0,1]$.
Every member has at most $m$ bins, so $m$ also sets a budget.

**Why.** Start with one sharp fit on the grid. Choose a few short windows whose total length tends to zero. In them replace the bins
by equal bins of length about $n^{-1/3}$, and halve any of these. The windows have vanishing bias, and each bin costs noise $O_f(1/n)$.
Cutting the first fit at the ends of the windows costs little, by fourth moments of the counts. A halved bin changes the function
unless both halves hold the same number of observations, which is rare.
The step from one fit to the family holds for every rule on the grid with a limit of the scaled risk
([`worst_risk`](../lean/ManyFits/Main.lean), [`many_different`](../lean/ManyFits/Final.lean)).

**Lean** ([`many_count_fits`](../lean/CountFits/Final.lean), [`count_rule`](../lean/CountFits/Final.lean)). The whole rule can use the numbers of observations in the
$m$ grid cells and nothing else. The family $\mathcal A_n$ is then a function of these counts, with the same two limits.
The first fit alone needs only $m/n^{1/3}\to\infty$. Its pilot is the spline above, after both arguments of the kernel are averaged over the
grid cells. For $f\in H^1[0,1]$ the averaging changes the mean square error by $O_f(m^{-2})=o(n^{-2/3})$, and it does not increase the variance bound.
So cross-validation over the levels $1,2,4,\dots\le n^{1/3}$ works as before.
The [paper proof](../notes/two-theorems.md) uses another [pilot from counts](../notes/full-sample-counts.md), which an [AI referee](../reviews/full-sample-007.md) checked.

## 4. Risk and bin counts answer different questions

The counts of the oracle itself are in [What the best partition looks like](best-partition.md).

**Lean** ([`uniform_rule`](../lean/Uniform/Rule.lean), [`FittedRule`](../lean/SharpCount/ContentsRules.lean)).
Choose a free fit to the cross-validated spline within $n^{-3}$. One such rule works for every fixed
$H^1[0,1]$ density and gives the following limits almost surely along an iid sequence.
$$
n^{2/3}L(\widehat H)\to CJ,\qquad
\frac{k(\widehat H)}{n^{2/3}}\to\kappa\int_0^1(f|f'|)^{1/3}.
$$
Here $k$ counts occupied bins and $\kappa>0$ (Lean, [`countC_pos`](../lean/SharpCount/KappaConst.lean)).
For nonuniform $f$ the proportions of occupied bins containing $j$ observations converge in total
variation to $e^{-j}j^{j-1}/j!$, $j\ge1$. The proof counts contacts of the empirical and fitted distribution
functions. Small changes in loss alone cannot control how many contacts are missed. See [the count argument](../notes/attainment.md)
and the [Lean proof guide](../lean/SharpCount.lean).

**Lean** ([`oracle_count_ae`](../lean/AlmostSure/FinalMain.lean), [`oracle_contents_ae`](../lean/AlmostSure/FinalMain.lean)).
The same count and contents limits hold almost surely for every sequence of partitions within deterministic
tolerance $0\le\tau_n=o(n^{-7/3})$ of $L_*$, again requiring nonuniformity for the contents. The
tolerance is on the loss against $f$. For the spline rule the tolerance is on the squared distance
to the spline.

**Lean** ([`projected_pilot`](../lean/GeneralPilot/Pilot.lean), [`sharp_count_mean`](../lean/SharpCount/SharpMean.lean)).
Start with any pilot as in section 1 satisfying the risk condition in (1). Project it once onto continuous
linear splines with $\lceil n^{1/3}\rceil$ equal intervals. This preserves the risk condition and
controls the slope error on short windows. With $0\le\tau_n=o(n^{-7/3})$ for the free fit to the
projection, the absolute error in the displayed count limit is bounded for all near fits at once
by a random variable of mean tending to zero. Only the pilot uses the spline grid.

**The two requirements differ.** For nonuniform $f$ the fast grid
rule has at most $2\sqrt n$ bins, so its count divided by $n^{2/3}$ tends to zero, although it reaches the same risk.

**Lean** ([`reflected_ratio_one`](../lean/GridCounts/RatioOne.lean)). When both fits use the same
regular grid, the reflected Gaussian pilot recovers the oracle's occupied count to vanishing relative
error in probability, even allowing all ties. See [the first row of the grid comparison](../notes/ratio-one-general.md)
for the density, bandwidth and grid assumptions. The proof compares both counts with the same sum of
local Gaussian means.

## 5. Tails and jumps

On $\mathbb R$ and $[0,\infty)$ use finitely many disjoint bounded bins covering all observations, with height zero outside. The bins must lie in the domain. In each case $L_*$ ranges over those fits and $CJ$ integrates over that domain.

**Lean** ([`gauss_cv_rule`](../lean/KernelCv/Kernels.lean), [`half_cv_rule`](../lean/HalfRisk/Rule.lean)).
For $f\in H^1$ on the line or half-line, take a Gaussian kernel estimate with bandwidth $2^{-j}$
chosen by least-squares cross-validation over $0\le j\le\lfloor\log_2 n\rfloor$. On the half-line
reflect the kernel at zero. In each case, for every positive deterministic $\tau_n=o(n^{-2/3})$,
a rule fitting this estimate to tolerance $\tau_n$ attains the oracle risk for every such density.
Symmetry cancels the first-order bias and translation continuity of $f'$ makes the squared bias $o(b^2)$
at bandwidth $b$. Selection balances this with a variance of order at most $1/(nb)$. The [bandwidth calculation](../lean/KernelCv.lean)
is specific to the selector. See the [Sheather–Jones example](../notes/sj-cusp.md) for a different
selector and the [expanding core](../notes/linear-time-line.md) for a computational approach.

**Lean** ([`oneRule`](../lean/JumpRisk/Main.lean), [`halfOneRule`](../lean/JumpRisk/LineMain.lean),
[`lineOneRule`](../lean/JumpRisk/LineMain.lean)).
On each of $[0,1]$, $[0,\infty)$ and $\mathbb R$ there is one sample rule for which
$$
n^{2/3}\mathbb E_f L(\widehat H)\to CJ
$$
for every density of bounded variation, without a moment assumption. This is the [oracle limit on the interval](../lean/JumpRisk/Oracle/Main.lean)
and [on both unbounded domains](../lean/JumpRisk/Line/Main.lean). The derivative in the integral
exists almost everywhere. A step density gives zero, so this asserts $o(n^{-2/3})$ risk there without
specifying the next term.

**Why.** Use three disjoint parts of the sample to fit clipped lines on dyadic trees, select the
tree and choose the clipping height. Then fit a histogram with **all** the observations to tolerance
$1/(n+1)$. Where the density is differentiable, a line can approximate it on a short interval to
first order. Finer branches handle jumps. Total variation bounds the number of extra pieces, and
on the line the bounds for scaled risk on successive unit intervals are summable. This gives one
pilot ([`lineOnePilot`](../lean/JumpRisk/LineTree/Main.lean)) satisfying (1). See the [bounded variation proof](../notes/bounded-variation.md).

**Lean** ([`jump_order`](../lean/PilotJump/Main.lean), [`jump_floor`](../lean/PilotJump/Main.lean)).
Suppose instead that $f$ is piecewise $H^1$ on finitely many pieces of $[0,1]$ with at least one
interior jump. Take the reflected Gaussian pilot with deterministic bandwidth $b$, fix $K\ge0$, and
fit it with free edges to tolerance at most $K/n$, with measurable loss. There are $b_0,a,A>0$ that
depend on $f$ and $K$, such that for all $n\ge1$ and $0<b\le b_0$
$$
a\Bigl(\frac1{nb}+b\Bigr)\le\mathbb E\|\widehat H-f\|^2\le A\Bigl(\frac1{nb}+b\Bigr).
$$
So no choice of $b\le b_0$ gives a faster rate than $n^{-1/2}$. The density $\frac32$ on
$[0,\frac12)$ and $\frac12$ on $[\frac12,1]$ is [an example](../lean/PilotJump/Main.lean) (`half_rule`).

**Why.** Long bins average more points than the pilot does, so they are closer to the pilot than $f$ is, by order $1/(nb)$.
One bin across the ramp that replaces the jump is also closer than the jump itself, by order $b$. The fit is at
least as close as both of these. If it were much closer to $f$ than the pilot is, its distance
to the pilot would be nearly that of $f$.

**Paper** ([kernel pilots at jumps](../notes/pilot-jumps.md), AI-refereed subject to the quoted local
estimates, last repairs not reread). If $b\to0$ and $b\ge n^{-1+\varepsilon}$ for a fixed $\varepsilon>0$, the
mean loss of an exact fit is $(1+o(1))\bigl(\frac{c_1}{nb}+c_2b\sum_j\Delta_j^2\bigr)$. Here $\Delta_j$ are the
jumps, $c_1$ depends on the kernel only and $c_2=\frac12\Phi^{-1}(\frac34)$. An observation at a cut
may go to either side.

## 6. Other ways to attain the risk

**Lean** ([`histLoss_slope`](../lean/SlopeRule/Basic.lean), [`slope_sharp_grow`](../lean/SlopeRule/Main.lean)).
For the unit interval put $E_H(x)=F_n(x)-\int_0^x H$, with $F_n$ the empirical distribution function.
Integration by parts gives, almost surely,
$$
L(H)=K_{f'}(H)+\int f^2-\frac2n\sum_i f(X_i),\qquad
K_s(H)=\int H^2-2\int E_Hs.
$$
Thus one can estimate the slope directly. Let $\beta_n\to\infty$ be deterministic and let $s_n$ be
a sample estimate in $L^2$ with integrable squared error satisfying $\beta_n^4\mathbb E_f\|s_n-f'\|_2^2\to0$.
Minimize $K_{s_n}$ to deterministic tolerance $o(n^{-2/3})$ with all bin lengths at most $\beta_n n^{-1/3}$.
Every such rule with measurable loss attains the free oracle risk. The width bound controls $\|E_H\|_2$
for all competitors and hence the effect of the slope error. Without the cap, even a consistent slope
can fail for $f(x)=2x$ ([`cap_needed`](../lean/SlopeRule/CapNeeded.lean)). See [slope fits](../notes/knot-density-slope.md),
[series estimates](../notes/slope-series.md) and [bin budgets](../notes/slope-budget.md).

**Lean** ([`penalized_sharp`](../lean/FrequencyRule/Rule.lean)).
Select the number $m$ of cosine frequencies by least-squares cross-validation over powers of two
up to $n^{1/3}$. Put $a=n^{1/3}/m$ and let $P_m$ project onto the constant and the first $m$ cosines.
For any deterministic $\tau_n>0$ of order $o(n^{-2/3})$ there is a rule attaining the free oracle
risk by minimizing
$$
\int H^2-\frac2n\sum_i H(X_i)+4a\|H-P_mH\|_2^2
$$
within $\tau_n$, with bin lengths at most $a^{1/4}n^{-1/3}$. The [penalty](../notes/penalized-sharp.md)
charges the part of the histogram that its own smooth approximation misses. Compare with a [price per bin](width-and-price.md).

**Lean** ([`attainment`](../lean/IntrinsicBudget/Sharp.lean)).
For a fixed budget $\nu>0$ let $K=\max(1,\lfloor\nu n^{1/3}\rfloor)$ and let $L_K$ be the [least loss with at most $K$ bins](oracle-loss.md#2-how-many-bins-are-needed),
including empty bins. One rule based on counts alone uses at most $K$
bins and has $n^{2/3}\mathbb E_f[L(\widehat H)-L_K]\to0$ for every $H^1[0,1]$ density. It minimizes
the residual from [the histogram's own blockwise lines](../notes/intrinsic-histogram.md) on a grid
with prescribed cuts. The prescribed cuts fix the mass of each subblock, so a flat fit across a whole
block is possible only if its subblocks have matching empirical heights. The [budget construction](../INTRINSIC-LEAN.md#pilot-free-budget-theorem)
has a regular fallback when the required cuts would exceed the budget.

**Lean** ([`average_pilot`](../lean/JumpRisk/AverageMain.lean), [`average_rule`](../lean/JumpRisk/AverageMain.lean)).
A pilot can average trees instead of selecting one. Cut the sample into three parts of size $m=\lfloor n/3\rfloor$. The first gives the
least squares line on every piece of every dyadic tree of depth at most $m$, clipped to $[0,B]$. Call the fit $g_T$. The second part
$W_1,\ldots,W_m$ gives a tree with $L_T$ pieces the weight $e^{-mS_T/(2B)}$, where
$$
S_T=\int_0^1g_T^2-\frac2m\sum_ig_T(W_i)+\frac{32B}mL_T .
$$
The pilot is the weighted mean of all $g_T$. The third part selects $B$ from $2\lfloor\log_2m\rfloor+4$ values by its own least squares score. This pilot
satisfies the risk condition in (1) for every density of bounded variation on $[0,1]$, so the nearest histogram attains the risk.
The same holds on $\mathbb R$ for the pilot ([`average_pilot_line`](../lean/JumpRisk/AverageMain.lean)). The averaged score is at most the
score of any one tree plus a price per piece ([`gibbs`](../lean/JumpRisk/Tree/Average.lean)), and the loss of a mean is at most the mean loss.
So the bound for the best single tree carries over ([`avg_risk`](../lean/JumpRisk/Tree/Average.lean)).

**Lean** ([`lik_pilot`](../lean/JumpRisk/Weights/Main.lean), [`lik_rule`](../lean/JumpRisk/Weights/Main.lean)).
The weights can also be likelihoods in place of squares. Fix a power $0<\alpha<1$, a weight $0<\omega<1$, shifts
$\sigma_1,\ldots,\sigma_S\in[0,1]$ with $S\ge1$, and depths $d_n$ with $2^{d_n}\ge n$. The pilot is built as follows.

* *The prior.* Put $N=n/(1-\omega)$. A dyadic interval $I$ that is not at depth $d_n$ is split with probability $\frac12$, and carries a constant
  or a line with probability $\frac14$ each. At depth $d_n$ it carries a constant. A split gives the left half the share $\frac{1+t}2$ of the mass.
  A line is proportional to $1+tu$, where $u\in[-1,1]$ is the position in the interval. The numbers $t$ are independent and symmetric on $[-1,1]$. With $\zeta=(N|I|+1)^{-1/2}$,
  $P(|t|\le x)$ is proportional to $1-(1+\log(1+x/\zeta))^{-1}$.
* *The weights.* A density $g$ from the prior gets the weight $\mathcal L(g)^\alpha$, where
  $\mathcal L(g)=\prod_ig(X_i)\cdot\exp\bigl(\frac{n\omega}{1-\omega}\int\log g\bigr)$. The second factor acts like
  $\frac{n\omega}{1-\omega}$ evenly spread observations. The weighted mean of all $g$ estimates $(1-\omega)f+\omega$.
* *The shifts.* Move the sample by $\sigma_i$ around the circle, take the weighted mean, and move it back. Average over $i$.
* *The cap.* Subtract $\omega$, divide by $1-\omega$, and clip to $[0,\widehat B]$. Here $\widehat B$ is twice the largest height of the
  histogram with $\lceil n^{3/4}\rceil$ equal bins.

This pilot satisfies the risk condition in (1) for every density of bounded variation on $[0,1]$. So the histogram of the same sample
nearest to it, up to $\frac1{n+1}$ in squared distance, attains the risk of the free oracle. The rule does not depend on $f$. With $\omega=0$ the
risk condition holds for densities of bounded variation that are bounded away from zero. Lean checks the density $\frac12+x$ with
$\alpha=0.9$, $\omega=0.01$ and 16 shifts, and a density with a jump with $\omega=0$.

*Idea of the proof.* Three steps.

1. Write $h=(1-\omega)f+\omega$ and let $\Pi$ be the prior. Let $A$ be any set of densities that are at least a constant $a>0$. The mean squared
   Hellinger distance of the weighted mean from $h$ is at most a constant, which depends on $\alpha$ and $a$, times
   $\sup_{g\in A}\int(g-h)^2+\frac1N\log\frac1{\Pi(A)}$ ([`mixture_bound`](../lean/JumpRisk/Weights/MixtureRisk.lean)).
2. Take a dyadic tree with about $\varepsilon n^{1/3}$ pieces whose lines are close to $h$. Let $A$ be the trees with this shape and nearly the same $t$.
   Then $\log\frac1{\Pi(A)}$ is at most about $\varepsilon n^{1/3}\log\frac1\varepsilon$. So the bound is $o(n^{-2/3})$ as $\varepsilon\to0$ ([`tree_rate`](../lean/JumpRisk/Weights/RateLimit.lean)).
3. The cap is between $\sup f$ and a multiple of it with high probability. Then squared error is at most a multiple of the squared Hellinger distance.

**Paper** ([tree averaging](../notes/practical-first-estimate.md), [AI review](../reviews/practical-first-estimate-referee.md)). The same holds
for the version in the simulation. It differs in three ways. The sample is first counted in $2^{d_n}\le4n$ cells. A line needs at least four cells. The shifts
move the root, an interval of length 2, so that intervals are cut off by 0 and 1 and get their own prior.

## 7. Can one sample size work for a whole class?

Here uniform attainment means that the ratio of the rule's risk to the free oracle risk tends to
one uniformly over the densities. The denominator must be positive.

**Lean** ([`uniform_rule`](../lean/Uniform/Rule.lean)).
The free spline rule of section 4 can be chosen to attain uniformly on every compact subset of $H^1[0,1]$
consisting of densities and excluding the uniform density. The same rule works uniformly for fixed
$\alpha,A,\eta>0$ on differentiable densities with
$$
|f'|\le A,\qquad |f'(x)-f'(y)|\le A|x-y|^\alpha,\qquad \max f\ge1+\eta.
$$
Compactness makes spline approximation uniform. Staying away from the uniform density keeps the scaled
oracle risk bounded below.

**Lean** ([`no_uniform_mean`](../lean/NoUniform/Main.lean), [`no_uniform_ball_mean`](../lean/NoUniform/BallMain.lean)).
For each $A>0$ there exists $\eta>0$ such that at all large $n$, every measurable histogram rule
has risk at least $1+a$ times the positive oracle risk at some $A$-Lipschitz density with $f\ge1/2$
and $\max f\ge1+\eta$. Here $a>0$ is absolute. For every $H^1$ density $f_0$ and every $\rho>0$,
the corresponding factor on the closed $H^1$ ball of radius $\rho$ about $f_0$ is at least $1+a(f_0)\min(\rho^2,1)$
with $a(f_0)>0$. The hard densities have small local perturbations whose signs affect the best partition
but are difficult to learn from the data. See [uniformity](../notes/uniformity.md).

**Lean** ([`ratio_five`](../lean/WeakTrend/Main.lean), [`ratio_lower`](../lean/WeakTrend/Main.lean),
[`oracle_limit`](../lean/WeakTrend/Main.lean)). Take the two densities $1\pm b_n(x-1/2)$ with
$b_n\ne0$ and $\sqrt n\,b_n\to0$. For free cuts the best worst-case ratio of the risk to that of the
corresponding oracle tends to five. This allows every estimator that is jointly measurable, with or
without a random seed. The constant $1$, which is the histogram with one bin, attains the limit.

The risk of one bin is exactly $b_n^2/12$ and that of the oracle is $(1/60+o(1))b_n^2$. The oracle
can cut where the empirical and the true distribution function agree. Then only the bias
$b_n^2|I|^3/12$ of each bin $I$ is left. A partition that does no worse than one bin can
only cut near such points. The mean sum of the cubed gaps between them tends to $1/5$, by an
exact count of the observations in $n$ cells of equal probability. No estimator beats
$(1-o(1))b_n^2/12$ for both signs, since the two sample laws merge.

**Lean** ([`shape_limit`](../lean/WeakTrend/ShapeLimit.lean), [`cross_oracle`](../lean/WeakTrend/ShapeLimit.lean),
[`shape_ratio`](../lean/WeakTrend/ShapeRatio.lean)). The same holds for other shapes. Take the densities
$1\pm b_nh$ with $\int_0^1h=0$, where $h$ is Lipschitz and not zero on $[0,1]$, and $b_n$ is as above. Then the risk of
the free oracle is $(D(h)+o(1))b_n^2$ and the best worst-case ratio tends to $\int h^2/D(h)$. One bin attains it. Here
$$
D(h)=\int_{0<s<t<1}\operatorname{Var}_{(s,t)}(h)\,\frac{ds\,dt}{2\pi\sqrt{s(t-s)(1-t)}}>0,
$$
and $\operatorname{Var}_{(s,t)}(h)$ is the variance of $h$ at a uniform point of $(s,t)$. For the line $D=1/60$.
The oracle splits $[0,1]$ where the empirical and the true distribution function agree: the histogram with exactly these
cuts has the same loss up to $o(b_n^2)$ in mean.

**Lean** ([`grid_one`](../lean/WeakTrend/Grid.lean), [`grid_risk`](../lean/WeakTrend/Grid.lean)). On a coarse
grid the oracle gains nothing. Let the cuts be multiples of $1/m$, let $n$ divide $m$, and let $h$ have Lipschitz constant $A$.
If $|b_n|Am\le4$, then for every sample no histogram on the grid is closer to $1+b_nh$ than one bin. A bin can only
have an excess mass that is a multiple of $1/m$, and moving one unit between two bins costs more than it gains.

**Lean** ([`gaps_bridge`](../lean/WeakTrend/BridgeMean.lean), [`bridge_loss`](../lean/WeakTrend/BridgeMean.lean),
[`free_prob`](../lean/WeakTrend/Bridge.lean)). In the limit these cuts are the zeros of a Brownian bridge.
Take the bin of this histogram that contains an independent uniform point. It converges in law to the
interval between two zeros of the bridge that contains such a point. This interval has the density
$1/(2\pi\sqrt{s(t-s)(1-t)})$ above, and $D(h)$ is the mean of $\int(h-\bar h)^2$, where $\bar h$ is the mean of $h$ between
two neighbouring zeros. The density follows from the probability $\frac2\pi\arcsin\sqrt{s(1-t)/(t(1-s))}$ that the
bridge has no zero in $[s,t]$.

**Paper** ([weak trends](../notes/weak-trends.md), two AI reviews). The loss of the oracle divided by $b_n^2$ converges in law to the
loss between the zeros of one bridge. The limits also hold for continuous $h$ and for grids with
$b_nm\to\infty$. For the line and $n\mid m$ the bound $4$ is sharp: if $b_nm\to c$ with $4<c<\infty$, the ratio tends to a
number strictly above $1$.

## Finite samples and open questions

**Simulation.** The [spline benchmark](../notes/linear-time-benchmarks.md) used 200 paired samples
for each density. On $1+0.7\cos(8\pi x)$ the mean squared loss at $n=500$ fell from $0.24920$ to
$0.05016$ when the finest spline went from four to eight intervals on the same 32-cell histogram
grid. Adding twelve observations then gave $0.04952$. The wave completes a whole cycle on each quarter
and its inner product with every line there is zero (Lean, [`waves_blind`](../lean/LinearStudy/Waves.lean)).

**Simulation.** For a line with two jumps the mean loss of the tree averaging rule was about 7.9
times the best fine-grid loss at $10^3$ observations and 4.3 times at $10^6$. The latter comparison
used only eight samples. The program uses numerical integration and a restricted grid.

* Can a rule with the bounded variation guarantee bring the excess down appreciably at jumps in this
  range of sample sizes?
* What is the best uniform excess on small $H^1$ balls as the radius shrinks?
* How fast can one compute the best tree from a menu other than halving? The nodes of different trees rarely coincide. Rounding the cuts
  to $M$ cells leaves at most $M^2$ nodes, but the limit theorem with rounded cuts is not proved.
* How far can the grid count comparison of section 4 extend without further hypotheses on the lattice problem?

## Earlier work

Least-squares cross-validation for density estimation goes back to Rudemo (1982) and [Bowman (1984)](https://doi.org/10.1093/biomet/71.2.353),
listed in the [bibliography](../note/histograms.bib). Here the score chooses the first estimate.
The second step searches over partitions with empirical bin heights. The [general pilot notes](../notes/general-pilots.md)
discuss other choices of the first estimate.

**Estimate first, then approximate.** [Kon and Plaskota (2005)](https://doi.org/10.1016/j.jco.2004.11.001) study this plan for a random function with a known prior, where the answer must lie in a given nonlinear family. The best approximation of the posterior centre has
at most 4 times the least error that is possible from the same data (Corollary 1, p. 218). For a Gaussian prior and mean squared error in a Hilbert norm nothing does better (Remark 3, pp. 218–219). So the plan is known.
Three things differ here: $f$ is fixed and unknown, the heights are the counts of the same sample, and the comparison is with the best histogram for that sample, with factor one. That was [not found](../../literature/trees-and-hindsight.md).
