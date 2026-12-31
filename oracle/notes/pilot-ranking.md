# Which pilot gives the best histogram?

**Minimizing density MISE can select a worse histogram, even if the pilot
is already constant on every grid cell.** A two-cell example gives an
11.85% risk penalty. A separate example with continuously differentiable
pilots gives 23.08%. In the six-density benchmark we found a smaller,
replicable reversal between ordinary spline and Bernstein pilots.
Replacing pooled leave-one-out CV by five-fold CV on the fitted histogram
performed poorly here.

The underlying distinction is that the pilot decides *where to put
knots*. Afterward the data supply the bin masses. A pilot can estimate
the density badly yet make every knot decision correctly. In fact,
[even with two consistent pilots](#a-diverging-penalty-with-two-consistent-density-pilots),
optimizing pilot risk can cost a factor of order $\log n$ after fitting.

## A two-cell example with ordinary shrinkage

Take $f(u)=1/2+u$ on $[0,1]$ and $n=20$. The only possible interior
knot is $1/2$. Write $K$ for the number of observations in the right
half and $D=2K/20-1$. Then $K\sim\mathrm{Binomial}(20,5/8)$,
$\mathbb E D=1/4$ and $\mathbb E D^2=7/64$.

Write $h_a$ for heights $(1-a,1+a)$. The target cell averages are
$h_{1/4}$. The only feasible empirical histograms are $h_0$ and $h_D$.
For any pilot with cell averages $h_a$ the split wins just when

$$
(D-a)^2<a^2,\qquad\text{equivalently}\qquad D(2a-D)>0.
$$

Ties go to the flat fit. Under the true density this means splitting for
$0<D<1/2$. With the empirical heights, splitting when $D$ is too large
overshoots the true contrast.

Use the fixed reference heights $(7/8,9/8)$, putting probability $9/16$
on the right. Mix the reference and the empirical counts with data
weight $t\in[0,1]$. The pilot is $h_{a_t}$ with $a_t=(1-t)/8+tD$.
It is nonnegative, has mass one and uses no unknown density in its
definition. Its integrated squared loss uses

$$
\|h_a-f\|^2=\frac{1}{48}+(a-1/4)^2.
$$

Thus even if we drop the common within-cell term, the **unique**
optimal tuning for estimation is $t=1/4$.

$$
\mathbb E\|h_{a_t}-f\|^2=\frac{25}{768}+\frac{(t-1/4)^2}{16}.
$$

| Data weight | Pilot MISE | When the fit splits | Histogram MISE |
|---|---:|---|---:|
| $1/4$ | 0.0325521 | $0<D<3/8$ | 0.0564617 |
| $1/3$ | 0.0329861 | $0<D<1/2$ | 0.0504782 |

At $1/3$ the rule attains the true grid oracle for **every sample**.
This weight need not be the only optimal histogram tuning. The
reference and true slope were chosen to illustrate the phenomenon.
There is no reason for $1/3$ to work for every density.

Only $K=14$ changes the loss. Here $D=0.4$, so the split requires a
pilot contrast above $0.2$. The two pilots give $0.19375$ and $0.21667$.
The split is better by $D/2-D^2=1/25$. This count occurs with probability
$0.149586\ldots$, giving the exact excess histogram risk

$$
\frac{1}{25}{20\choose14}(5/8)^{14}(3/8)^6
=0.00598345\ldots
$$

A 1.33% increase in pilot MISE buys the oracle decision. Conversely the
MISE winner pays 11.85% extra downstream. The entire difference is a
single crossing of a decision boundary. [Shrinkage.lean](../lean/LinearStudy/Shrinkage.lean)
checks the tuning, the oracle comparison, the binomial law under the
actual i.i.d. model and both expected histogram losses.

## Why the oracle tuning works on every sample

Let $x$ be the vector of empirical density heights on $G$ equal cells,
$q$ the pilot's cell averages and $p$ the cell averages of $f$.
Use squared norm $G^{-1}\sum_i v_i^2$. For grid histograms $h$, the
within-cell part of squared distance to a continuous pilot is common to
all $h$. Each $h$ is constructed by averaging $x$ in groups of cells.

Set $M=(1+x)/2$. All the candidates lie on one sphere.

$$
\|h-M\|^2=\tfrac14\|x-1\|^2.
$$

Indeed, $\langle h-1,x-1\rangle=\|h-1\|^2$ by preservation of bin
masses. Subtract the losses of any two such histograms $h,k$. The
squared terms about $M$ cancel, leaving a linear function of $q-M$.
For $q_\lambda=M+\lambda(q-M)$,

$$
\|h-q_\lambda\|^2-\|k-q_\lambda\|^2
=\lambda\big(\|h-q\|^2-\|k-q\|^2\big).
$$

Every positive $\lambda$ preserves **the entire ordering**, ties
included. At zero all partitions tie. This extends the
half-amplitude identity below to arbitrary pilots.
It concerns exact comparisons with a common tie rule. Rounding,
absolute tolerances or an additional penalty may change the result.

*The half-amplitude identity* (**Lean**, [Half.lean](../lean/LinearStudy/Half.lean)). Shrink the
empirical grid histogram itself, $q=1+t(x-1)$. Since $\langle h-1,x-1\rangle=\|h-1\|^2$,

$$
\|h-q\|^2=t^2\|x-1\|^2+(1-2t)\|h-1\|^2 .
$$

For $t<\frac12$ the single bin is best, for $t>\frac12$ the finest grid, and at $\frac12$
all partitions tie. The same holds for true bin probabilities with a smoothed density as pilot.
For $f=1+0.7\cos8\pi x$ reflected Gaussian smoothing multiplies the cosine by
$t=\exp(-32\pi^2b^2)$, so the best histogram jumps from the finest grid to one bin at
$b=\sqrt{2\log2}/(8\pi)$. An estimate from the sample has noise in many frequencies, and
the identity does not give such a jump for it.

For example, consider mixing any reference $b$ with the empirical
histogram. For $t<1/2$ the following two scores order all partitions
identically.

$$
(1-t)b+t x
\quad\text{and}\quad
1+\frac{1-t}{1-2t}(b-1).
$$

The first is on the ray from $M$ through the second with multiplier
$1-2t$. In our example $b-1=(p-1)/2$. At $t=1/3$ the second score is
exactly $p$. More generally, for $b=1+\alpha(p-1)$ with
$0<\alpha\le1$, taking $t=(1-\alpha)/(2-\alpha)$ recovers the oracle
ordering on any grid. This is a calibration identity under known
attenuation. The second score need not itself be a nonnegative density
for general $b$.

Two useful qualifications follow.

* **Shrinkage toward the flat density alone is special.** For
  $1+t(x-1)$ the histogram is flat below half amplitude and the
  finest fit above it. With $S=\|p-1\|^2$ and $V=\mathbb E\|x-p\|^2$,
  the best fixed pilot weight $S/(S+V)$ selects the better of those
  two endpoints, since its position relative to $1/2$ is determined
  by $S-V$. At $S=V$ use a fixed endpoint for ties. If $S=V=0$ the
  endpoints agree. The nonflat reference changes this behavior.
* **The unrestricted Bayes problem has a positive answer.** Given
  data $X$, the feasible set is fixed. With a square-integrable
  random density and posterior mean $m$, conditional expected squared
  error at $h$ equals $\|h-m\|^2+\mathbb E[\|f-m\|^2\mid X]$.
  Projecting the posterior mean is therefore Bayes optimal for this
  action set too. Our reversals concern fixed-density risk within
  specified families of estimators.

### Even consistency of the pilot is unnecessary

Take any normalized, possibly signed pilot on the grid. Replace it by

$$
q'_n=M+\frac{1/n}{1+\sum_i|q_i-M_i|}(q-M),\qquad n\ge2 .
$$

The multiplier is strictly positive. $q'_n$ integrates to one and
$\|q'_n-M\|_\infty\le1/n$. Since $M_i\ge1/2$, this is a bona fide
density. It gives exactly the original set of optimal partitions on
every sample. Use the same deterministic tie rule.

On the grid of the [pooled sharp theorem](pooled-pilot-sharp.md),
$G\to\infty$ and $G/n\to0$. Consequently

$$
\mathbb E\|x-f\|^2=\|p-f\|^2+\frac{G-\|p\|^2}{n}\longrightarrow0
$$

by the multinomial variance formula and cell approximation. Hence
$q'_n$ tends in mean square to $(1+f)/2$ and its MISE tends to
$\|1-f\|^2/4$, strictly positive for every nonuniform $f$.
Start with the sharp pooled pilot and this inconsistent pilot yields
the **same sharp histogram**. This construction illustrates the lack
of a necessary pilot MISE rate. In floating point, deliberately
shrinking the gaps is undesirable.

There is also a less restrictive sufficient condition. Put
$e(q)=\inf_{\lambda\ge0}\|p-M-\lambda(q-M)\|$. If $h$ wins against
$k$ at $q$, Cauchy–Schwarz and the ordering identity give

$$
\|h-f\|^2-\|k-f\|^2\le 2\|h-k\|\,e(q).
$$

Since $\|h-k\|\le\|h-f\|+\|k-f\|$, the root risk of the fitted
histogram is at most the grid oracle root risk plus
$2\sqrt{\mathbb E e(q)^2}$, by factoring and applying Minkowski.
Thus $\mathbb E e(q)^2=o(n^{-2/3})$ suffices for sharpness on a
sharp grid. It is a bound, and ranking pilots by this diagnostic
can still fail. [Projection.lean](../lean/LinearStudy/Projection.lean)
proves the finite-grid identities, the normalized construction and
the bound for each multiplier. The limiting and root-risk arguments
here are paper deductions.

## A diverging penalty with two consistent density pilots

**Proposition (paper proof).** There is a single sequence of menus of
two genuine density estimators, independent of $f$, with the following
property for every fixed nonuniform $H^1[0,1]$ density. Both estimators
are MISE consistent. Choosing by the smaller expected pilot loss gives
histogram risk of order $n^{-2/3}\log n$. Choosing by the smaller
expected histogram loss gives sharp risk of order $n^{-2/3}$. The same
two rates hold when both judges can use the truth to choose again on
each sample.

Use the [dyadic grid](../lean/SharpRisk/DyadicPool.lean) with a fixed
offset, so $G\asymp n^{1/3}\log n$. First compute a good pilot $r$
without optimizing any partition. Take the
[pooled pilot](pooled-pilot-sharp.md), average on the grid and project
the vector of heights in Euclidean distance onto
$\{v:v_i\ge0,\ \sum_i v_i=G\}$. This is a continuous, nonexpansive map
fixing $p$. Cell averaging is an orthogonal projection. Consequently

$$
\mathbb E\|r-f\|^2=\mathbb E\|r-p\|^2+\|p-f\|^2=o(n^{-2/3}).
$$

Indeed the first term is at most the original pilot MISE and the second
is $O(G^{-2}\|f'\|^2)$ by the interval Poincaré inequality. Fitting
to $r$ is sharp by [grid_pilot_sharp](../lean/SharpRisk/FewBins.lean).
The **only** two candidates in the comparison are

$$
A=x,\qquad B=(1-\delta)r+\delta M,\qquad \delta=n^{-1/4}.
$$

Both are normalized and nonnegative. For $n>1$ fitting to $B$ gives
exactly the same decisions as fitting to $r$, since $B$ is on its
positive ray. Fitting to $A$ returns $x$ itself, a feasible histogram
with zero fitting loss. The pilot and histogram risks therefore obey

| Candidate | Pilot MISE | Histogram MISE |
|---|---|---|
| $A$ | $\sim G/n$ | $\sim G/n$ |
| $B$ | $\sim n^{-1/2}\|1-f\|^2/4$ | Sharp, $O(n^{-2/3})$ |

The first row follows from the multinomial variance formula above.
For the second, in mean square over data and location,

$$
\frac{B-f}{\delta}
= \frac{1-\delta}{\delta}(r-f)+\frac{x-f}{2}+\frac{1-f}{2}
\ \longrightarrow\ \frac{1-f}{2}.
$$

Since $G/n=o(\delta^2)$, the **fixed** pilot-risk winner is eventually
$A$, while $B$ wins after fitting. The [oracle constant](../lean/SharpRisk/Main.lean)
is positive and the density factor is positive for nonconstant $f$
(otherwise the absolutely continuous function $f^2$ has derivative
zero almost everywhere). The histogram risk ratio grows as $\Theta(\log n)$.

**The judge who can see each sample.** We also have
$(A-f)/\delta\to0$ in mean square. Thus the judge minimizing realized
pilot ISE selects $B$ on an event $E$ with probability tending to zero.
For example on $E$ the triangle inequality bounds $\|1-f\|/2$ by the
sum of $\|(B-f)/\delta-(1-f)/2\|$ and $\|(A-f)/\delta\|$.

To pass to expected loss, the fourth moment satisfies
$\mathbb E\|x-f\|^4=O((G/n)^2)$. Write $x-p=n^{-1}\sum_i Y_i$
with independent centered single-observation grid contributions
$Y_i$, each of norm at most $2\sqrt G$. In the expansion of
$\mathbb E\|\sum_iY_i\|^4$, every term
$\mathbb E[\langle Y_i,Y_j\rangle\langle Y_k,Y_l\rangle]$
with a singleton index vanishes by conditioning. The remaining
$O(n^2)$ terms are bounded by $16G^2$ each. The deterministic cell
bias is smaller. Therefore

$$
\mathbb E[1_E\|x-f\|^2]\le
\sqrt{\mathbb P(E)\,\mathbb E\|x-f\|^4}=o(G/n).
$$

The total contribution from fitting $B$ on $E$ is bounded by its
unconditional histogram risk, also $o(G/n)$. So the pilot judge's
histogram risk is still asymptotic to $G/n$. The downstream judge
is squeezed between the sharp grid oracle and the sharp $B$ fit.

This is an existence result for a deliberately constructed menu.
The good intermediate pilot $r$ is used to build $B$ and is excluded
from the comparison. The ordinary five-family menu retains a good
benchmark and its sharp theorem is unaffected. The result rules out
a general constant-factor transfer from optimal pilot ranking to
optimal histogram ranking, even when the pilots are consistent.
The asymptotic probability argument is on paper. The exact ray identity
and the earlier sharp pilot and grid theorems have Lean proofs.

## A second reversal with smooth pilots

Keep the same $f$, data and two cells. With $z=2u-1$, use

$$
q_t(u)=1+tD\cdot4z(1-|z|),\qquad 0\le t\le1.
$$

These pilots are continuously differentiable, nonnegative and integrate
to one. Their half-cell heights are $1\pm(2t/3)D$. The split-minus-flat
fitting loss is $(1-4t/3)D^2$. Integrating the two quadratics on each
half and using the moments of $D$ gives

$$
\begin{aligned}
\mathbb E\|q_t-f\|^2
 &=3/56+(7/120)(t-5/7)^2,\\
\mathbb E\|P_G q_t-f\|^2
 &=1/21+(7/144)(t-6/7)^2,\\
\mathbb E\|\widehat H_t-f\|^2
 &=\begin{cases}1/12 & t\le3/4,\\13/192 & t>3/4.\end{cases}
\end{aligned}
$$

Here $P_G$ takes cell averages. The pilot MISE winner retains $10/21$
of the empirical contrast, just below half. The cell-average winner
retains $4/7$, just above. At $6/7$ the pilot MISE is $46/45$ of its
minimum. At $5/7$ the histogram MISE is $16/13$ of its minimum.
Even two equal-risk pilots ($4/7$ and $6/7$) give different histogram
risks. Cell averaging fixes the ranking in this example. The first
example shows why this repair is incomplete.
[PilotChoice.lean](../lean/LinearStudy/PilotChoice.lean) verifies the
continuous pilot, cell integrals, minimization and risk calculations.

## How much of this survives our usual benchmark?

We reused the [five-family menu](pooled-pilot-sharp.md) with four
levels $J=1,2,4,8$ per family, $n=500$, and the six unit-interval
densities from [the catalogue](../../splines/sim/audit_lib.R).
The main grid has 32 cells. All 20 candidates share the same
observations. The dynamic program considers all grid predecessors.
For the additional 12- and 64-cell comparisons we keep the same menu.

### Fixed estimators and a fresh confirmation

For each density and grid, 500 simulations with known truth selected
three fixed candidates by average pilot, cell and final histogram
loss. We froze those choices before evaluating them on 1,000 fresh
simulations. On 32 cells the pilot and histogram choices disagreed
for Ramp, Bowl and Peak. Only Bowl favored the proposed histogram
choice on those test draws. The 500-draw rankings have sampling error.

We then fixed the Bowl comparison and drew **20,000 additional
paired samples**. Bowl is a $0.3$/$0.7$ mixture of
$\mathrm{Beta}(1,6)$ and $\mathrm{Beta}(6,1)$. The spline uses four
intervals. The Bernstein pilot uses $J=2$, hence 16 beta components.

| Mean loss or count | Spline | Bernstein | Paired difference ± MC SE |
|---|---:|---:|---:|
| Pilot ISE | 0.015627 | 0.031533 | −0.015906 ± 0.000101 |
| Cell error $\|q-p\|^2$ | 0.015059 | 0.031150 | −0.016090 ± 0.000100 |
| Ray error $e(q)^2$ | 0.012149 | 0.013858 | −0.001709 ± 0.000054 |
| **Final histogram ISE** | **0.035636** | **0.035079** | **+0.000557 ± 0.000047** |
| Approximation on selected bins | 0.019051 | 0.018968 | +0.000082 ± 0.000051 |
| Empirical bin mass error | 0.016585 | 0.016110 | +0.000475 ± 0.000039 |
| Bins | 16.34 | 15.50 | +0.84 ± 0.02 |

For each realized partition $\mathcal P$, including one chosen on these
same observations, let $p_B$ and $\hat p_B$ be true and empirical bin
probabilities. Exact orthogonality gives

$$
\|\widehat H-f\|^2
=\|P_{\mathcal P}f-f\|^2+
  \sum_{B\in\mathcal P}\frac{(\hat p_B-p_B)^2}{|B|}.
$$

The spline gives roughly half the pilot MISE yet 1.59% *higher*
histogram MISE. About 85% of the observed difference is in the
empirical mass term. That term includes partition selection effects.
Treating the selected bins as fixed and inserting a multinomial
variance would generally be wrong. The bin count difference alone
does not identify a cause. See [the paired estimates](../sim/pilot_ranking/bowl.csv).

### Hindsight and implementable choices

The following table uses 1,000 test draws per row and the 32-cell
grid. For the first two columns imagine a judge who knows $f$ and
chooses again on **each sample**. The risk increase compares the mean
final loss from the lowest-ISE pilot with the mean lowest final loss
in that same menu. Both judges are infeasible. The last two columns
compare implementable procedures and report the percentage change in
final risk from changing the validation target. Positive means worse.

| Density | Pilot judge misses best histogram | Risk increase in hindsight | Cell vs ordinary LOO | Histogram vs pilot, same 5 folds |
|---|---:|---:|---:|---:|
| Gentle | 41.3% | 8.37% | −1.05% | −2.10% |
| Waves | 38.8% | 1.83% | +0.87% | +4.87% |
| Ramp | 67.1% | 5.21% | +1.70% | +19.81% |
| Bowl | 75.6% | 8.18% | +1.40% | +15.11% |
| Peak | 52.2% | 7.55% | −0.51% | +1.93% |
| Modes | 18.0% | 0.91% | +0.41% | +7.91% |

Cell LOO applies the usual least-squares leave-one-out score to
$P_G q$ with the exact self-contribution removed. For five-fold CV
we train each candidate on 400 observations, score the pilot or
its fitted histogram $v$ on the other 100 using
$\int v^2-2\,\mathrm{mean}_{\rm held\ out}v(X_i)$, average over the
five folds, then refit the selected candidate on all 500 observations.
On every density the histogram selector also had higher test risk
than ordinary pooled pilot LOO. A single five-fold run here provides
no general ordering of validation methods.

We also varied the amplitude of the LOO-selected pilot around the
flat density. Shrinking by 10% helped Gentle by 5.85% but hurt Modes
by 5.55%. Expanding by 10% helped Modes by 1.49% but hurt Gentle by
7.24%. There is little support here for a universal adjustment.
I would retain ordinary pooled pilot LOO as the default.

The split calculation suggests a more focused question. For adjacent
widths $a,b$, empirical heights $u,v$ and pilot averages $y,z$, the
reduction in pilot loss from splitting is

$$
\frac{ab}{a+b}(u-v)\{2(y-z)-(u-v)\}.
$$

The useful information is which side of the half-contrast boundary the
true averages lie on and the cost of crossing it. A promising target
for further study is whether one can stabilize close decisions using
estimated uncertainty in just those contrasts. The full dynamic
program compares whole partitions, so a local test alone would need
a separate justification.

## Reproduction and checks

Use the project Lean toolchain and mathlib cache, base R, NumPy
and SciPy. Run from the repository root. These simulations overwrite
the five result tables in [pilot_ranking](../sim/pilot_ranking/).

```sh
python3 -B oracle/lean/LinearStudy/check_ranking.py
cd oracle
export OPENBLAS_NUM_THREADS=1
python3 -B sim/pilot_ranking/compare.py
python3 -B sim/pilot_ranking/bowl.py
python3 -B sim/pilot_ranking/validation.py
```

* The [checker](../lean/LinearStudy/check_ranking.py) builds the
  dependencies, compiles the local study in a fresh directory and
  audits the [listed declarations](../lean/LinearStudy/RankingCheck.lean)
  plus the original half-amplitude results. It permits only
  `propext`, `Classical.choice` and `Quot.sound`.
* [compare.py](../sim/pilot_ranking/compare.py) replays 30 archived
  family averages on the original 200 draws per law before the fresh
  runs. It checks direct leave-one-out scores on a 13-point subset,
  quadrature at two orders, nested-grid histogram identities and
  grid-oracle lower bounds. Grid masses use analytic CDFs. The DP
  prefers the leftmost predecessor within $2\cdot10^{-14}$ of the
  minimum. The strict-loss frequency ignores gaps up to $10^{-10}$.
* [candidates.csv](../sim/pilot_ranking/candidates.csv) and
  [fixed.csv](../sim/pilot_ranking/fixed.csv) give the fixed choices.
  A, B and C denote winners by pilot, cell and histogram loss on
  training draws. In [hindsight.csv](../sim/pilot_ranking/hindsight.csv)
  all losses are final histogram ISE averages. `by_hist` uses the
  best of 20 fitted histograms on each draw. `grid_oracle` optimizes
  over all feasible partitions using the truth directly. Ratio SEs
  use $\mathrm{SE}(A-r B)/\bar B$ with $r=\bar A/\bar B$.
* [bowl.py](../sim/pilot_ranking/bowl.py) uses a separate seed and
  checks the invariance of the achieved loss under a ray multiplier
  of 0.7. [validation.py](../sim/pilot_ranking/validation.py) matches
  all 120 fixed-candidate means on 32 cells and all six LOO baselines.
  It checks the mixing identity at empirical weight $1/6$ and checks
  equality of the two fold scores for feasible regular histograms.
  [validation.csv](../sim/pilot_ranking/validation.csv) includes
  paired uncertainty for the ratios. The simulations are numerical
  evidence, separate from the Lean results.
