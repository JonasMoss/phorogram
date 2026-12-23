# General pilots in Lean

**Plan for [How good must a pilot be?](general-pilots.md).** First prove
the transfer for any accurate estimator followed by a linear spline
projection. In parallel, prove a finite cross-validation inequality.
Join these with a data-driven example using linear splines. Neither route
requires a KDE calculation.

## Status

**Both integration tests are proved**, in [GeneralPilot](../lean/GeneralPilot.lean),
with the three standard axioms. A second agent compared the
statements with this plan. No human has read them.

| Row of the table below | Status | Declaration |
|---|---|---|
| `projected_pilot` | Proved | `projected_pilot`, `projected_fitsWell` |
| `compact_excess` | Proved | `compact_excess` |
| `compact_count_upper` | Proved | `compact_count_upper` |
| `compact_joint` | The sharp risk. Count and contents are open | `pilot_sharp_risk` in [SharpRisk](../lean/SharpRisk/Pilot.lean) |
| `cv_hats_joint` | (R), (P'), (D), the sharp risk and the upper count bound for a rule computed from one sample | `cvSpline_fitsWell`, `data_driven_sharp` |

The [sharp oracle risk](sharp-risk-lean.md) is proved. The sharp count and the contents are open in Lean.
Differences from the plan:

* The candidates are $1,2,4,\ldots$ cells up to $n^{1/3}$. The lower cutoff $n^{1/6}$ is not needed.
* $n^{2/3}\tau_n\to0$ suffices for everything proved so far. The condition $n^{7/3}\tau_n\to0$ belongs to the sharp count and contents.
* The density can be uniform in these results.
* The convergence of the cell means uses density of continuous functions in $L^2$. It needs no almost everywhere limit.
* In the lemma of [general pilots, section 4](general-pilots.md#4-choosing-the-pilot-from-the-same-sample) the constant in the diagonal term also depends on $\|T_jf\|_2^2$, which is at most a constant times $\|f\|_2^2$.

## What counts as success

Fix a nonuniform $H^1[0,1]$ density $f$. Allow zeros, flat pieces and
nonzero endpoint slopes. Write $d=n^{-1/3}$ and $X\sim f^{\otimes n}$.
For any measurable $L^2$ pilot $q_n(X)$, possibly computed from this
same sample, assume
$$
n^{2/3}\,\mathbb E\|q_n-f\|_2^2\longrightarrow0. \tag{R}
$$
Let $g_n$ be its Lebesgue $L^2$ projection onto continuous linear splines
on $J_n=\lceil n^{1/3}\rceil$ equal intervals. Use all finite histogram
partitions of $[0,1]$ with empirical bin masses. A fit is within deterministic
$\tau_n>0$ of the infimum **for $g_n$**, with $n^{7/3}\tau_n\to0$.
Only the pilot uses the spline grid.

| Proposed declaration | Required conclusion | Inputs |
|---|---|---|
| `projected_pilot` | $g_n$ satisfies (R) and the local slope condition (D) below | Projection, cell estimates and (R) for $q_n$ |
| `compact_excess` | $n^{2/3}\mathbb E[L_f(H)-L_*]\to0$ for every selection with measurable realized loss | (R) for the fitted pilot and the compact comparator |
| `compact_count_upper` | A common integrable envelope for counts of all near-fits with expectation $O(n^{2/3})$ | (R), comparator and count majorant |
| `compact_joint` | Sharp expected risk and uniform convergence in probability of normalized counts and contents | Two separate sharp results below |
| `cv_hats_joint` | Same conclusions with (R) proved from the sample alone | Finite selection, moments, linear hats and the sharp results |

Here $L_f(H)=\|H-f\|_2^2$ and $L_*=\inf_H L_f(H)$ on the same sample.
For `compact_joint` the targets are
$$
n^{2/3}\mathbb E L_f(H)\to C\int_0^1(f|f'|)^{2/3},\qquad
n^{-2/3}m\to\kappa\int_0^1(f|f'|)^{1/3},\qquad
\sum_{k\ge1}|D_k/m-p_k|\to0.
$$
$m$ is the occupied count, $D_k$ the count of bins with $k$ observations
and $p_k=e^{-k}k^{k-1}/k!$. Keep $C,\kappa>0$ common to all densities.
The last two assertions must hold simultaneously for every near-fit on
one high probability event. Include the oracle pilot $g=f$ as a test.

**Proof status.** The first three rows and input 1 below are proved. Input 2 still
has only written arguments for this generality. Pass them as explicit
theorem hypotheses to conditional results, then discharge each separately.

1. **Sharp compact oracle risk.** The limit of $n^{2/3}\mathbb E L_*$
   in [one-rule, §2](one-rule.md#2-the-bandwidth). It is needed only
   to identify the constant in risk.
2. **Sharp count and contents transfer.** The (P') and (D) case of
   [attainment, Theorem 1(b,c)](attainment.md#1-statements). The
   [existing count theorem](../lean/H1Counts/Final.lean) proves order
   for the oracle extrema. [The Borel theorem](../lean/BorelCounts/TotalVariation.lean)
   is for the linear density and allows a sample-dependent tolerance.
   Neither supplies this input.

## Interfaces to agree on first

Use namespace `OracleCount.GeneralPilot` in a new Lake library
`GeneralPilot` with source directory `oracle/lean`. Preserve the default
targets. Follow the `module` and `public import` conventions in
[H1Counts](../lean/H1Counts.lean).

* Use [H1Density](../lean/H1Counts/Public.lean), its continuous extension
  and law lemmas, and `Fin n → ℝ` with `iidLaw (densLaw f) n`.
  State estimates for positive $n$, CV for $n\ge2$. Give harmless
  defaults at excluded indices. Use $T^3=n$, $T\ge1$, $d=1/T$ in
  finite bounds. Convert to real powers once at the limit.
* Separate `Lp ℝ 2 (volume.restrict (Set.Ioc (0:ℝ) 1))` from pointwise
  functions. Retain actual continuous representatives for splines and
  jointly measurable kernels for evaluations. Prove equality with the
  corresponding $L^2$ elements. Signed pilots need no density instance.
* Define `PilotNear g X B τ` by `FreePartition B` and comparison of
  `histLoss g X B` with every competitor plus $\tau$. Reuse
  [exists_near](../lean/StepCounts/Bound.lean). Connect to
  [infLoss](../lean/H1Counts/Counts.lean) via equality of integrated and
  summed losses for continuous representatives. The weak inequality
  implies the strict version with $2\tau$. Use countable grid approximations
  to prove measurability of infima. Choose the first enumerated candidate
  within positive tolerance for a feasible rule. Preserve half-open bin
  conventions when moving knots at observations.
* For each $\epsilon,\delta>0$, eventually require a measurable event
  with complement of probability $\le\delta$ on which every eligible fit
  has $m>0$ and both count and contents errors are $\le\epsilon$. Use
  `occupied`, `sizeCount X B (k+1)` and `borelMass (k+1)`. Require
  summability alongside the infinite sum. This avoids assuming
  measurability of an uncountable supremum.
* (P') means $\|g_n-f\|_2/d\to0$ in probability, by Markov from (R).
  For (D), require absolute continuity, deterministic $r_n\ge0$ with
  $\|r_n\|_1\to0$, and nonnegative $\nu_n,W_n$ with
  $|g_n'-f'|\le r_n+\nu_n$ a.e., $\nu_n(y)\le W_n(x)$ for all
  $|y-x|\le d$ in the interval, and $\int\min(1,W_n)\to0$ in probability.
  Use this sufficient version of (D) throughout. Require measurable
  bounds on the random integrals. Set $\nu_n$ to zero at spline knots.

## First parallel work packages

Agree on `Basic.lean` first. Each row then owns different files under
`oracle/lean/GeneralPilot/`. The integrator owns the library root, Lake
entry and axiom audit.

| Owner | Proposed files | First deliverable | Depends on |
|---|---|---|---|
| Compact comparison | `Compact.lean`, `Excess.lean` | `compact_excess` and the simultaneous upper bound | Basic and existing compact estimates |
| Spline analysis | `Cells.lean`, `Interpolate.lean` | Nodal approximation and explicit slope bounds | Basic only |
| Projection | `Hats.lean`, `Project.lean` | Measurable projection with a continuous representative, then `projected_pilot` | Basic, then spline analysis |
| Selection | `Selection.lean`, `PairMoment.lean`, `CV.lean` | Finite same-sample oracle inequality | Independent until the first example |

**First integration test.** Combine projection and compact comparison.
Given arbitrary $q_n$ satisfying (R), prove vanishing scaled excess, the
upper count envelope, (P') and (D) **without either sharp input**.
Only a separate corollary should take the two sharp hypotheses.

## Proof routes

### Compact comparison

Use [attainment and risk_transfer](../lean/TailCounts/Attain.lean).
The former applies to any nonempty family in a seminormed space.
Specialize it to the compact sample's histograms. Prove integrability
before using the real-valued integral. For the selected loss $s$, oracle
loss $o$ and $e=2\|g-f\|_2^2+\tau/2$, derive
$$
o\le s,\qquad \sqrt s\le\sqrt o+2\sqrt e,\qquad
s-o\le 2\eta o+(2/\eta+4)e\quad(\eta>0).
$$
[`Dens.cheap`](../lean/H1Counts/Upper.lean) gives a competitor with
$nL_f\le D(X)$ and $\mathbb E D=O(T)$. Thus $T^2\mathbb E o$ is bounded.
Use the last inequality, let $n$ grow and then $\eta$ decrease. This
extracts the excess part of `risk_transfer` under a weaker hypothesis.
For sharp risk use `risk_transfer` itself once the oracle limit is supplied.
Risk alone needs only $n^{2/3}\tau_n\to0$.

For the simultaneous upper count use $s\le 2o+8e$ in
[`Dens.majorant`](../lean/H1Counts/Bound.lean). Its single a.e. bound
$m\le V+24Tns$ has $\mathbb EV=O(T^2)$. Substitution gives a measurable
common bound of the required order without selecting the largest count.

### Linear splines

1. On cells $(i/J,(i+1)/J]$ of length $h=1/J$, let $a=I_J f$ be the
   nodal interpolant. Its slopes $s_J$ are cell means of $f'$ by
   [`h1_iff`](../lean/H1Counts/Public.lean). Reuse
   [`meshTag_spec`](../lean/Count/Jump.lean) and the interval summation
   pattern in [Mesh](../lean/Count/Mesh.lean). These integration cells
   do not change the convention for histogram observations.
2. Show $s_J\to f'$ a.e. by differentiability and convergence of both
   endpoints. The two linearization errors divided by $h$ tend to zero.
   Use $\|s_J-f'\|_2^2=\|f'\|_2^2-\|s_J\|_2^2$ and dominated convergence
   for $\min(s_J^2,(f')^2)$ to deduce $L^2$ convergence. Apply
   [`integral_cauchy`](../lean/Count/Energy.lean) to the primitive on
   each cell to get $\|a-f\|_2\le h\|s_J-f'\|_2=o(h)$.
3. Let $S$ be the span of the nodal hats. Recover pointwise coefficients
   using the inverse of the finite-dimensional synthesis map onto $S$.
   Prove injectivity by continuity and nodal evaluation. Use the
   orthogonal projection $\Pi$ and the checked inequality below with
   $a\in S$. Then $\|\Pi q-f\|_2^2\le\|q-f\|_2^2+\|a-f\|_2^2$.
4. Put $v=\Pi q-a$, $r_n=|s_J-f'|$ and $\nu_n=|v'|$ off the knots.
   For an affine piece of slope $b_i$ and midpoint $c_i$,
   $\int_{I_i}v^2=h v(c_i)^2+h^3 b_i^2/12$. Set
   $W_n(x)^2=\sum_i b_i^2\mathbf1_{\{\mathrm{dist}(x,I_i)\le d\}}$.
   For the more general range $d/2\le h\le2d$,
   $$
   \int W_n^2\le (h+2d)\sum_i b_i^2\le60h^{-2}\|v\|_2^2
   \le240d^{-2}\|q-a\|_2^2.
   $$
   The last step is projection contraction. Take expectations and use
   (R), then Markov and Cauchy–Schwarz. This proves (D) using finite sums.

### Same-sample selection

For deterministic candidates use the ordered-pair score in
[general pilots, section 4](general-pilots.md#4-choosing-the-pilot-from-the-same-sample).
For candidate $j$ with kernel $K_j$, this is
$$
\mathrm{CV}_j=\|g_j\|_2^2-\frac{2}{n(n-1)}\sum_{i\ne l}K_j(X_i,X_l).
$$
Shift all scores by the same $\|f\|^2+2(P_n-P)f$ to obtain $S_j$.
Use $L_j=\|g_j-f\|^2$, $M_j=\mathbb E L_j$ for each fixed candidate,
$\eta=1/n$ and
$$
U=\sum_j \frac{(S_j-M_j)^2+(L_j-M_j)^2}{M_j+\eta}.
$$
Completing the square bounds both absolute errors by $(M_j+\eta)/4+U$
even when $M_j=0$. The checked inequality below applies to every tie.
Prove measurability of the first minimizing index on a nonempty finite
list. Never replace the realized $L_{\hat j}$ by the table entry $M_{\hat j}$.

* Prove one reusable lemma for centered ordered-pair averages. If both
  one-coordinate means of $W$ vanish and $W$ is square integrable, then
  $\mathbb E U_n(W)^2\le2\mathbb E W(X_1,X_2)^2/[n(n-1)]$. Expand
  `Finset.univ.offDiag` twice. Disjoint and one-index overlaps vanish
  by independence and centering. Bound reversed pairs by $2ab\le a^2+b^2$.
* Apply it to the centered score kernel and to inner products of independent
  centered $L^2$ columns. Bound the separate diagonal term using the column
  fourth moment. Prove $\mathbb E[(S_j-M_j)^2+(L_j-M_j)^2]\le C_f M_j/n$
  assuming uniformly bounded $L^2$ operator norms and
  $\operatorname{ess\,sup}_t\|K_j(\cdot,t)\|_2^2\le Cn$. Check the
  adjoint cancellation for asymmetric kernels. For $N$ candidates this
  gives $\mathbb E U\le C_f N/n$ without independence across candidates.
* **First example.** For $J$ a power of two in $[n^{1/6},n^{1/3}]$,
  take the spline projection kernel at width $b=1/J$. Bound point
  evaluation by the cell identity to get diagonal leverage $\le C/b$.
  Thus $M_b\le o(b^2)+C_f/(nb)$. Compare at $Ad\le b\le2Ad$ for fixed
  $A>1$, then let $A$ grow. The $O(\log n)/n$ remainder is negligible.
  The resulting estimate satisfies (R).
* **Skip the final projection for this example.** Take the largest
  eligible dyadic $J_{\max}$. All candidate grids are nested inside
  this deterministic grid and $1/J_{\max}\in[d,2d)$. Whichever candidate
  wins is already a linear spline on that grid. Apply step 4 with
  $a=I_{J_{\max}}f$ and $v=g_{\hat j}-a$. The same bound holds with
  $\|g_{\hat j}-a\|_2$ on the right. The deterministic part $r_n$
  stays independent of the winning index.

**Second integration test.** With the dyadic linear estimator, exhibit a
measurable histogram rule, for example with $\tau_n=n^{-3}$ for $n>0$.
Discharge (R) and (D), then prove scaled excess and the upper count bound
from the density assumptions alone. The sharp joint corollary should now
depend on exactly the two remaining sharp inputs.

## Closing the sharp results and extending the class

Run these tracks independently of the first example.

* **Risk constant.** Follow the compact block argument in [one-rule](one-rule.md).
  Formalize lower and upper block comparisons, convergence of the local
  free and pinned risks to a common constant, and integration over
  Lebesgue points with domination by block averages of $1+(f')^2$.
  Then instantiate the oracle limit hypothesis.
* **Count constant.** Start with [the local constant](mean-constant.md)
  and [the compact part of the limit proof](limit-theorem.md). Track
  existence and uniqueness of the local limit separately. In
  [attainment](attainment.md) use the (P') route through sections 2–5,
  including Proposition 6 and the contribution away from the good set.
  Section 6 needs (D) for the lower bound. Keep deterministic small
  exceptional sets separate from random unions of windows of width $d$.
  Check that the number of exceptional splits is $O(n^3\tau_n)=o(n^{2/3})$.
* **Contents.** Follow attainment section 7 and [the renewal proof](borel-law.md).
  Prove fixed positive size frequencies uniformly over fits. Use the
  total mass of the Borel law and a finite truncation to obtain the
  summable absolute discrepancy. Split reusable lemmas out of conflicting
  imports if needed. Only then close the uniform transfer hypothesis.

After the first example, prioritize fixed-degree splines, then local
polynomial density fitting with deterministic spans, the beta pilot and
second-derivative penalties. For smooth pilots prove the interior test
$d\,\mathrm{TV}_V(g')\to0$ in probability for every compact interior $V$.
This allows direct use without final projection. Check the bandwidth
lower bound in probability before summing curvature estimates. The
full-space penalized density fit has nonpolynomial pieces. Penalized cubic
splines use a restricted space. Adaptive LOESS, a grid of histogram knots,
gamma tails, almost sure limits and the full transition law are separate
problems.

## Build and review

The following Lean block is a reproducible import and proof check.
It covers the Hilbert space comparison and the deterministic final step
of CV. The library now contains the probabilistic and spline estimates.
Keep imports narrow. `H1Counts.Near` and `BorelCounts.Near` have
different argument orders. Count and KernelPilot both declare
`measurable_sampleMass`, the second one as
`KernelPilot.measurable_sampleMass`. Both still declare `phase`, so
`Count.Splitting` and `KernelPilot.Fourier` cannot be imported together. Test any added imports
together before depending on a library root.

From the repository root with the pinned Lean and mathlib v4.37.1, run

```sh
lake build H1Counts.Public TailCounts.Attain BorelCounts.Enumerate BorelCounts.Renewal
awk '/^```lean$/ {p=1; next} /^```$/ {p=0} p' oracle/notes/general-pilots-lean.md | lake env lean --stdin
```

Once the new library exists, require `lake build GeneralPilot` and
`lake env lean oracle/lean/GeneralPilotCheck.lean` after every integration.
Use `#check` to inspect remaining hypotheses and `#print axioms` for all
public results. Allow only `propext`, `Classical.choice` and `Quot.sound`.
Keep conditional and unconditional theorem names distinct. Test ties,
zero risk, flat regions, knots at observations, the uniform-density
exclusion and strict versus weak tolerances. Record progress in
[the Lean inventory](../COUNT-LEAN.md) after an independent review.

```lean
import H1Counts.Public
import TailCounts.Attain
import BorelCounts.Enumerate
import BorelCounts.Renewal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith

namespace OracleCount.GeneralPilot

theorem projection_error {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) [S.HasOrthogonalProjection] (q f a : E) (ha : a ∈ S) :
    ‖S.starProjection q - f‖ ^ 2 ≤ ‖q - f‖ ^ 2 + ‖a - f‖ ^ 2 := by
  have hp := S.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem q)
  have ha' := S.starProjection_eq_self_iff.mpr ha
  rw [Submodule.norm_sq_eq_add_norm_sq_starProjection (S.starProjection q - f) S]
  apply add_le_add
  · simpa only [map_sub, hp] using
      pow_le_pow_left₀ (norm_nonneg _) (S.norm_starProjection_apply_le (q - f)) 2
  · have h := pow_le_pow_left₀ (norm_nonneg _) (Sᗮ.norm_starProjection_apply_le (a - f)) 2
    simpa only [map_sub, Submodule.starProjection_orthogonal_val, hp, ha', sub_self] using h

theorem selection_bound {ι : Type*} {S L M : ι → ℝ} {η U : ℝ} {h k : ι}
    (hmin : S h ≤ S k) (hk : 0 ≤ M k) (hη : 0 ≤ η)
    (hs : ∀ j, |S j - M j| ≤ (M j + η) / 4 + U)
    (hl : ∀ j, |L j - M j| ≤ (M j + η) / 4 + U) :
    L h + M h ≤ 4 * M k + 2 * η + 7 * U := by
  linarith [(abs_le.mp (hs h)).1, (abs_le.mp (hs k)).2, (abs_le.mp (hl h)).2]

end OracleCount.GeneralPilot

#print axioms OracleCount.GeneralPilot.projection_error
#print axioms OracleCount.GeneralPilot.selection_bound
```
