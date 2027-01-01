# AIC for irregular histograms and the cube root information criterion

**What can a correction fix?** A CIC can only return a fit that
survived the first search. The [general definitions](#definition-and-a-sufficient-condition-for-cic-attainment)
separate correction accuracy, attainment and efficiency.
[Two nested sieves](#is-this-a-sieve-problem) illustrate why even
the order in which coordinates enter can determine the risk rate.

**To select a count from one sample at any width**, score each fitted
histogram against the same cross-validated spline. This [feasible
correction](#10-one-feasible-score-for-every-width) matches hindsight
to first order for nonuniform $H^1$ densities and least squares
(Lean, [`spline_count`](../lean/BinNumber/Main.lean)). It estimates differences in realised optimism.

**How good is hindsight?** Below the cube-root width even the best
count among the fitted irregular histograms loses to a simple equal
grid by a diverging factor. See [the two risk ratios](#11-perfect-correction-attainment-and-the-cost-of-fitting-first)
(Paper, AI-refereed). A [Gaussian best subset example](#best-subsets-can-miss-a-detectable-pair)
shows the same cost of fitting first in variable selection, even with
uniform relative correction accuracy (Paper, unrefereed).

**Without a pilot**, [one split with a correction for short bins](#12-subsampling-with-a-correction-for-short-fitted-bins)
also attains hindsight in the smooth least-squares setting across
the width regimes (Paper, unrefereed).

For a fixed number of bins the cube root information criterion (CIC)
charges **four times the leading excess risk** under the smoothness and
identification conditions of section 2.
There are two ways to compute the correction. The limiting Brownian maximum
has a fast recursion. A paired subsample estimate avoids estimating the
density derivative. Neither justifies extrapolating a fixed-count formula
to the counts used for density estimation.

For two bins and the linear density, the expected risk and correction
are proved in Lean directly for iid data. Even **perfect CIC**, using
the exact expected optimism, can pay for a split the population does
not need. Section 2 gives the limiting regret for a fixed versus a free
split and explains why one versus two bins is an easier comparison.

**With growing counts, perfect CIC matches hindsight to first order**
in the least-squares setting of section 6. The ratio of expected losses
is in Lean ([`perfect_matches`](../lean/CountCurve/Main.lean)) for
strictly positive nonconstant $C^1$ densities, all feasible counts and
minimum width $w\to0$ with $n^{1/3}w$ tending to a positive constant
or to infinity. It uses exact expected optimism at each count. The
limit of the loss is in Lean too when $n^{1/3}w$ tends to a positive constant ([`perfect_limit`](../lean/NumberPrice/Main.lean), [`number_top`](../lean/NumberPrice/Main.lean) at the maximum count). For the linear
density that count is [locally best](#does-perfect-cic-take-the-largest-count)
in the limit (Paper) but loses for small positive width constants (Lean for $c\le1/25$).
The Brownian derivative at signed prices and the final selection
bound of the paper proof are in Lean too.

**One split of the sample** suffices to estimate the correction when
$n^{1/3}w$ tends to a positive finite constant (Lean, [`halves_match`](../lean/CountCurve/Halves.lean)). See
[the one-sample rule](one-sample-cic.md).

[Section 7](#7-perfect-cic-below-the-cube-root-width) extends the risk
comparison to much smaller widths, including $w=1/n$. The common
risk then pays for extreme counts. [Section 8](#8-the-threshold-for-perfect-cic)
gives the sharp threshold on paper. For $w=o(n^{-1/3})$, matching
hindsight in expected least-squares risk holds exactly when
$n^2w\to\infty$ under the hypotheses there. At $w=1/(100n^2)$
section 7 gives a finite-sample counterexample for the linear density.
This threshold is for unconditional optimism. [Section 9](#9-conditioning-on-extreme-spacings)
gives a correction using short fitted bins and a counterexample for
raw close pairs (Paper, AI-refereed).

**Likelihood behaves differently** (Paper). For $f=1/2+x$, with uniform
mixing at weight $1/n$, perfect CIC still matches hindsight in forward KL
[far below $n^{-2}$](likelihood-count.md).
For the same density at $w=1/n$, with observation cuts and no mixing,
[irregular RMG with coefficient one](likelihood-count.md#removing-the-count-cap)
matches forward KL hindsight (Computer-assisted, AI-refereed).
Its penalty [exceeds perfect optimism to first order](likelihood-count.md#rmg-and-perfect-optimism)
at the critical count (Lean, [`rmg_exceeds`](../lean/RmgGap/Main.lean)).
The [clipped linear pilot alone](likelihood-count.md#a-lower-bound-for-hindsight)
attains forward KL hindsight in Lean.
A [pilot correction with reduced RMG weight](likelihood-count.md#a-pilot-correction-with-a-smaller-rmg-penalty)
matches perfect optimism in expectation near that count (**Lean**)
and [attains hindsight](likelihood-count.md#trading-cuts-for-a-long-gap) (**Lean**).

*No human has read this. AI agents refereed sections 6, 7 and 8 and the sparse
cluster argument, and found no gap ([sections 6 and 7](../reviews/perfect-cic-referee.md),
[largest count](../reviews/growing-count-cic-referee.md)). For the comparison bound in section 1 and sections 9–11 see the
[three further AI reports](../reviews/growing-count-cic-referee.md#attainment-and-inefficiency-at-0165689d). [Section 2](../reviews/fixed-count-cic-referee.md)
is refereed too. Sections 3 and 4 are unrefereed drafts, except the formulas for the linear density. The literature
check is incomplete. Build the Lean results with* `lake build HistogramAIC`
*from the repository root,* `lake build FactorFour` *for section 2,* `lake build CountCurve` *for section 6, and* `lake build ClosePair` *for the failure in section 7.*

## 1. Three problems with different targets

Let $X_1,\ldots,X_n$ be iid with density $f$ on $[0,1]$, law $P$ and
empirical law $P_n$. Partition the interval by $0=t_0<\cdots<t_k=1$,
with widths $\ell_j=t_j-t_{j-1}\ge w$. Use left-closed bins and include
1 in the last one. A histogram with masses $v_j$ has heights $v_j/\ell_j$.
Write $R$ for $R_n$ with $P$ in place of $P_n$.

| Fit | Training contrast per observation $R_n(g)$ | Loss $R(g)-R(f)$ |
|---|---|---|
| Least squares | $\int g^2-2P_ng$ | $\int(g-f)^2$ |
| Likelihood | $-P_n\log g$ | $\mathrm{KL}(f\Vert g)$ |

The [repository price convention](../entries/width-and-price.md) uses
twice the likelihood contrast. The [MSc thesis](https://github.com/JonasMoss/cuberoot/blob/f58eb26569fa9c6d16ab049a6206d4ae55002de9/JonasMaster.lyx#L34596-L34890)
maximises rewards. It treats **four** CICs, crossing these two contrasts
with estimated masses $v_j=P_n(I_j)$ or prespecified positive masses
summing to one. In the second case only cuts are fitted. Equal masses are
a special case. We use minimisation and ordinary empirical scores throughout.

Let $\hat g_k$ be the fitted histogram, $g_k^*$ the population minimiser
and $L_k=R(\hat g_k)-R(f)$. Include the width and scoring convention in the
definition of each candidate.

1. **Estimating risk.** For each $k$ estimate the optimism
   $O_n(k,w)=E[R(\hat g_k)-R_n(\hat g_k)]$. Adding it to the training
   contrast estimates $E L_k$ up to $R(f)$. This is the AIC question.
2. **Choosing a count.** Compare $E L_{\hat k}$ both with $\min_k E L_k$
   and with the stronger $E\min_k L_k$. The second lets truth choose
   among the fitted histograms on this sample. The [partition oracle](../entries/oracle-loss.md)
   can also move the cuts using truth. Pointwise unbiasedness does not
   control the regret of minimising a random criterion.
3. **Choosing the search space.** Varying $w$ or charging for the positions
   of cuts can change the fit even at fixed $k$. For likelihood a constant
   price per bin leaves that fit unchanged. The usual weighted least-squares
   price in this repository can change it.

### Definition and a sufficient condition for CIC attainment

Here CIC retains its historical name, cube root information criterion.
The general definition requires no particular rate. An index can be
a number of variables, a sieve dimension or a tuning parameter. Use the same units for training and testing.
For a fixed action $g$ let $R_n(g)$ be a random training contrast
with $E R_n(g)=R(g)$, the population contrast. Let $R(f)$ be
the optimal population value. A procedure first generates a
nonempty finite list of measurable fits $\hat g_k$ from the data.
The rule for generating the list, including any search at fixed $k$,
is specified before the correction. It can use any fitting method.
Write
$$
 T_k=R_n(\hat g_k),\qquad L_k=R(\hat g_k)-R(f)\ge0,\qquad
 \Delta_k=R(\hat g_k)-T_k .
$$
A **CIC procedure** chooses a measurable minimiser $\hat k_C$ of
$C_k=T_k+p_k$ and returns the original $\hat g_{\hat k_C}$.
Specify which gap the correction $p_k$ targets.

* **Ideal** uses the realised gap $\Delta_k$, as in
  [Arlot's terminology](#connections-with-model-selection).
  It recovers the best loss on this list for this sample.
* **Perfect** uses the expected optimism $O_k=E\Delta_k$ at each
  fixed index. Then $E C_k=E L_k+R(f)$.
* **Feasible** uses only the observations, known design and any
  auxiliary randomness. It may estimate $O_k$ or the realised
  differences $\Delta_j-\Delta_k$. Feasibility describes access
  to information. A perfect correction can also be feasible.

Use measurable tie rules throughout. For means and ratios use a
deterministic finite index set $\mathcal K_n$, allowed to grow, with
integrable losses, contrasts and penalties. If availability is random,
specify a fallback for fixed-index expectations and say which indices
enter the minimisation. The comparisons below using a best fixed index
assume the entire list is available.

### Which properties belong to the correction?

Fix the centring of $p_k$ and $O_k$. On a specified deterministic
window $W_n\subseteq\mathcal K_n$ with $O_k>0$, call
$$
 \max_{k\in W_n}|E p_k/O_k-1|\to0
 \quad\text{mean calibration},\qquad
 E\max_{k\in W_n}|p_k/O_k-1|\to0
 \quad\text{correction consistency}.
$$
At a zero target use absolute error on a stated scale or remove
that index from the ratio. Adding a common random offset to the
penalties can change both properties while preserving every ranking.
In particular, a good estimate of realised *differences* need not
estimate the levels. These definitions concern penalties. Consistency
of a fit usually means its loss tends to zero.

### Which properties belong to the search?

Specify a larger list or family $\mathcal G_n(X)$ of admissible
outputs containing all $\hat g_k$. For example one could keep every
subset least-squares fit before retaining only the training winner
of each size. Require a measurable infimum. Define
$$
 B_n=E\inf_{g\in\mathcal G_n(X)}[R(g)-R(f)],\qquad
 H_n=E\min_k L_k,\qquad F_n=\min_k E L_k,\qquad
 R_C=E L_{\hat k_C}.
$$
For each index imagine a row of candidate fits. Training keeps
one winner per row and discards the rest. The larger oracle can
choose any retained or discarded output.
Hindsight can choose among the fitted outputs after seeing the data.
The fixed oracle must choose the index in advance. Thus $B_n\le H_n
\le F_n$ and $H_n\le R_C$. Specify the larger family carefully.
Allowing all parameter values, including the truth, can make
$B_n=0$ even when every data-based fit has positive risk.

**Paper.** With positive finite denominators,
$$
 \frac{R_C}{B_n}
 =\underbrace{\frac{R_C}{H_n}}_{\text{selection cost}}
  \underbrace{\frac{H_n}{B_n}}_{\text{cost of fitting first}} .
$$
Call $R_C/H_n\to1$ **attainment** and $H_n/B_n\to1$
**path efficiency** relative to $\mathcal G_n(X)$.
**Overall efficiency** relative to that family is equivalent to
both together, since both factors are at least one. With zero
denominators use the additive decomposition
$R_C-B_n=(R_C-H_n)+(H_n-B_n)$ on a stated scale. All these are
comparisons of expected losses. No AI agent has refereed this
general argument and no human has read it.

### When does correction accuracy suffice?

**Paper.** Correction consistency implies mean calibration by
Jensen's inequality. To connect either property with selection,
write $\operatorname{osc}(u)=\max_k u_k-\min_k u_k$ over the
whole list. For any correction,
$$
 0\le R_C-H_n
 \le E\operatorname{osc}(p-\Delta)
 \le E\operatorname{osc}(p-O)+E\operatorname{osc}(\Delta-O).
$$
Indeed, for a hindsight minimiser $i$, compare $C_{\hat k_C}$
with $C_i$. The upper bound on realised regret is
$(p_i-\Delta_i)-(p_{\hat k_C}-\Delta_{\hat k_C})$. Take expectations
and apply subadditivity. Thus the mean correction works if the
second oscillation is $o(H_n)$ in expectation. For the estimated
correction it then suffices to have consistency over the whole
list and $\max_k O_k=O(H_n)$ with all $O_k>0$, since the first
oscillation is bounded by twice the largest absolute error.
A guarantee confined to a window needs additional control
of regret when either minimiser escapes.

There is also a route using only mean calibration and a bound on
the bias **after** tuning. Put $X_C=E[\Delta_{\hat k_C}-p_{\hat k_C}]$,
the expected shortfall of the reported score. For any fixed $j$,
$$
 R_C=X_C+E\min_k C_k-R(f)
 \le X_C+E L_j+E p_j-O_j.
$$
Taking $j$ to minimise expected loss shows that $F_n/H_n\to1$,
$X_C\le o(H_n)$ and $|E p_j-O_j|=o(H_n)$ suffice. Mean calibration
at $j$ gives the last bound when $O_j=O(H_n)$. For perfect CIC
this shortfall is the [excess optimism](#connections-with-model-selection)
from tuning. No AI agent has refereed these comparisons and no
human has read them.

### Which implications can fail?

**Paper.** The following table summarises the logical relations for positive
optimisms and positive finite benchmarks, with correction accuracy
evaluated over the entire list.

| Property | What it forces without further assumptions |
|---|---|
| Mean calibration | None of the other properties |
| Correction consistency | Mean calibration |
| Attainment | No correction or efficiency guarantee |
| Path efficiency | No correction or selection guarantee |
| Overall efficiency | Attainment and path efficiency, which together also suffice |

All $3\times2\times2$ combinations allowed by these statements
occur even for two sizes and a search between two projections. This
argument has had no independent AI review and no human has read it.

**Proof.** Observe $Y=\theta+n^{-1/2}(s_1\sqrt U,s_2\sqrt V,s_3\sqrt W)$
in a three-dimensional location experiment. The signs are mutually independent,
fair and independent of the positive squared amplitudes. Their law
and the amplitude law are known. Use the quadratic contrast
$T(g)=\|g\|^2-2Y^\top g$, so the excess loss is $\|g-\theta\|^2$.
At size one fit either coordinate 1 or coordinate 2. At size two
add coordinate 3 to either choice. Each fit keeps the observed values
on the chosen coordinates and sets the rest to zero. The full benchmark
uses all four fits. Training keeps the larger of $|Y_1|,|Y_2|$ at
both sizes, breaking ties in favour of the first.

Evaluate at $\theta=0$. Put $A=\max(U,V)$ and $B=\min(U,V)$.
The two training winners have losses $A/n$ and $(A+W)/n$, so the
path and full hindsight risks are $EA/n$ and $EB/n$ respectively.
The training scores are the negatives of those losses. Take $EW=1$.
The perfect penalties are therefore $2EA/n$ and $(2EA+2)/n$.

Three choices control the properties separately.

* **Path efficiency.** Take $U=V=1$ for efficiency. For inefficiency
  take $U,V$ independent, each equally likely to be $1/2$ or $3/2$.
  The ratio of path to full risk is then $(5/4)/(3/4)=5/3$.
* **Calibration and consistency.** Use $p_1=2EA/n$ and $p_2=p_1+d/n$.
  Choose $d=2$ for perfect correction, $d=2+\operatorname{sign}(Y_1)/2$
  for exact calibration without consistency, or $d=3$ for neither.
  The second choice has constant absolute relative error
  $1/(4EA+4)$ at size two. All formulas use only data and the
  known noise law. The deviations change the penalty difference.
* **Attainment.** Size two wins exactly when $W>d$. Take $W=1$
  for attainment. For failure take $W=5$ with probability $1/9$
  and $W=1/2$ otherwise, independently of $U,V$. Either way
  $EW=1$. In the latter experiment every correction above has
  selected risk $(EA+5/9)/n$ and fails to attain path hindsight.

In particular perfect correction can fail on an efficient path, and
a miscalibrated correction can achieve overall efficiency. The example
concerns efficiency relative to the four specified fits. Allowing an
empty fit at the null would make the full benchmark zero.

### Comparing realised gaps on the root loss scale


The score form alone imposes little restriction. Any ranking can be
written this way. Here is a check on a proposed correction that does
not refer to the selected count.

**Paper.** Assume finite real contrasts, gaps and corrections almost
surely, nonnegative losses and $H_n=E\min_k L_k<\infty$. Suppose a
measurable $Z_n$ with $E Z_n^2<\infty$ satisfies almost surely,
simultaneously for all $j,k$,
$$
 |(p_j-p_k)-(\Delta_j-\Delta_k)|
 \le Z_n(\sqrt{L_j}+\sqrt{L_k}),\qquad Z_n\ge0 .
$$
Then $R_C=E L_{\hat k_C}$ is finite and
$$
 0\le\sqrt{R_C}-\sqrt{H_n}\le\sqrt{E Z_n^2}.
$$
Indeed compare the selected score with that of a hindsight minimiser
$i$. Since $T_k+\Delta_k=L_k+R(f)$,
$L_{\hat k_C}-L_i\le Z_n(\sqrt{L_{\hat k_C}}+\sqrt{L_i})$.
Cancel the sum of roots when positive. Thus
$\sqrt{L_{\hat k_C}}\le\sqrt{L_i}+Z_n$ even when both losses vanish.
Apply Minkowski.
Thus $E Z_n^2=o(H_n)$ suffices for **attainment**, meaning
$R_C/H_n\to1$ when $0<H_n<\infty$. The condition is sufficient only.
Perfect refers to exact mean correction, and attainment to risk.
Neither definition gives the selector access to other partitions.
An [AI referee](../reviews/growing-count-cic-referee.md#attainment-and-inefficiency-at-0165689d) requested the finiteness assumptions above. No human has read this.

### Mean optimism at fixed counts

**Paper.** The [fixed-bin notes](../note/fixed-bin/README.md) give the
[split and height limit](../note/fixed-bin/histogram-curvature.pdf) on
page 4 for a vanishing width floor. **Lean** for a fixed floor and a unique
optimum: [`square_law`](../entries/fixed-bins.md#1-the-regular-case).

**Paper.** For any deterministic reference $g_k^*$ and finite expectations put
$$
 A_n=R(\hat g_k)-R(g_k^*),\qquad
 B_n=R_n(g_k^*)-R_n(\hat g_k).
$$
Then $O_n=E(A_n+B_n)$ by unbiasedness at the reference. For fixed cuts and
empirical heights, least-squares optimism is exactly
$2\sum_j p_j(1-p_j)/(n\ell_j)$ with $p_j=P(I_j)$ by binomial variances.
It is generally wrong to treat the selected cuts as predetermined.

The analogy with a jump information criterion is to evaluate the **noise at
the selected point** of the local optimisation. In a change-point problem
with displacement $1/n$ and linear population loss the gain can be order
one on the total scale. Here quadratic loss and $n^{-1/3}$ displacement
give order $n^{1/3}$ on that scale. The multiplier below uses Brownian
scaling and quadratic curvature. A jump limit would need its own calculation.

## 2. Fixed count and a width floor with slack

**Lean.** For least squares with empirical heights, [factor_four](../lean/FactorFour/Main.lean)
proves the limits of $n^{2/3}EA_n$ and $n^{2/3}O_n$ below, with ratio four, for every $k\ge2$ and every $f$
as in the next paragraph. Heights that differ need not be assumed:
[coef_ne](../lean/FactorFour/Positive.lean) derives this from uniqueness. The theorem says that the
limit $C/3$ is positive and the same for all fits. In the proof $C$ is the mean of a
[Brownian maximum](../lean/FactorFour/Limit.lean), but the theorem does not state this formula.

**Lean.** For likelihood with empirical heights, [factor_four_log](../lean/FactorFour/LikeMain.lean)
proves the same two limits, again for every $k\ge2$ and with ratio four. The fit is within
$o(n^{-2/3})$ of the best plain likelihood, and is scored after the mixing described below. Heights that differ
follow from uniqueness here too ([log_coef_ne](../lean/FactorFour/LikeLocal.lean)). The conditions hold for
$f(x)=1/2+x$, two bins and every $w\le9/20$, and the best cut then lies between $0.456$ and $0.458$ ([line_factor_four_log](../lean/FactorFour/LikeExample.lean)).
Such fits exist ([exists_log_fits](../lean/FactorFour/LikeExists.lean)). The limit of $n^{2/3}$ times the extra loss is $0.214$ there, against $0.418$ for least squares
(Simulation, [referee's run](../reviews/fixed-count-cic-referee.md#findings)).

Prescribed masses remain on paper.
[Where the Lean proof differs](#how-the-lean-proof-differs) is described below.

**Paper.** Fix $k\ge2$, $0<w<1/k$ and $f$ positive and $C^1$ on $[0,1]$.
Use either mass rule above. Keep any prespecified masses fixed across
sample sizes. For each cut vector $t$ let $g_t$ use population masses
(or the prescribed ones), and $g_{n,t}$ use the corresponding sample rule.
Assume that $M(t)=R(g_t)$ has a unique minimiser $t^*$ with all widths
strictly above $w$, positive definite Hessian $H$, and distinct neighbouring
heights $c_j=g_{t^*}|_{I_j}$. Take a measurable fit within deterministic
$o(n^{-2/3})$ of the infimum of the raw training contrast. For likelihood
with empirical masses score the raw fit after mixing with uniform mass
$1/n$ on **both** training and test data. This avoids infinite forward KL
on rare empty bins. We use $n\ge2$.

Set $Q(u)=u^\top Hu/2$ and
$$
 W_\sigma(u)=\sum_{j=1}^{k-1}\sigma_j W_j(u_j),\qquad
 \sigma_j=\sqrt{f(t_j^*)}
 \begin{cases}
 2|c_{j+1}-c_j| & \text{least squares},\\
 |\log c_{j+1}-\log c_j| & \text{likelihood}.
 \end{cases}
$$
Use independent two-sided standard Brownian motions. Define
$C=E\sup_u\{W_\sigma(u)-Q(u)\}$. The proposed fixed-count result is
$$
 n^{2/3}(E A_n,E B_n,O_n)\ \longrightarrow\
 (C/3,C,4C/3).
$$
Thus minimise $R_n(\hat g_k)+4\widehat C_k/(3n^{2/3})$.
For an integrable limiting maximiser $Z$ with finite expected quadratic
cost this agrees with the thesis expression $E W_\sigma(Z)$. Indeed
$E\sup(W_\sigma-aQ)=a^{-1/3}C$ by $u=a^{-2/3}v$.
Testing $Z$ at every $a>0$ gives a supporting line of slope $-E Q(Z)$
at 1, hence $E Q(Z)=C/3$. The fixed-count proof below avoids any
uniqueness or moment transfer for selected locations.

### Proof via expected minimum values

**Lean.** [cube_root_correction](../lean/HistogramAIC/Calibration.lean)
takes scaled expected excess $A$, improvement $B$, and expected tilted
minima $F_n(q)$. It assumes for $|q|\le1/2$
$$
 F_n(0)\le -B\le F_n(0)+d_n,\qquad F_n(q)\le -B+qA,\qquad
 d_n\to0,\qquad F_n(q)\to-C(1+q)^{-1/3}.
$$
Then $A\to C/3$, $B\to C$ and $A+B\to4C/3$. Two secants at zero
squeeze the slope. This reuses [the price argument](../lean/Penalised/Secant.lean).
For empirical heights the hypothesis is verified in Lean, for both losses, see
[below](#how-the-lean-proof-differs). The verification that follows is on paper and also covers prescribed masses.

**Paper.** Write $A_n(t),B_n(t)$ for the same comparisons using $g_{n,t}$
with the stated scoring convention and reference $g_{t^*}$. Take
$$
 F_n(q)=E\inf_t n^{2/3}\{-B_n(t)+qA_n(t)\}.
$$
The selected fit gives the upper tests in the Lean statement with
$A=n^{2/3}EA_n$, $B=n^{2/3}EB_n$. Uniform mixing raises raw training
negative log likelihood by at most $-\log(1-1/n)$, since it preserves
at least $1-1/n$ of every occupied height. Raw empirical heights minimise
that contrast at fixed cuts. Thus the expected scaled shortfall tends
to zero. Infima may use the finitely many count allocations, closing
their feasible cut sets from within by positive rational slack on strict
faces, as in [the measurable fit argument](h1-fixed-width.md).

Put $\Delta(t)=M(t)-M(t^*)$, $e_n=\sup_x|(P_n-P)[0,x)|$ and
$s_t=-2g_t$ or $-\log g_t$. Uniformly over feasible cuts,
$$
 A_n(t)=\Delta(t)+O((e_n+1/n)^2),\qquad
 -B_n(t)=\Delta(t)+(P_n-P)(s_t-s_{t^*})+O((e_n+1/n)^2)
$$
on $2e_n<w\min f/2$. Indeed empirical masses differ by at most $2e_n$.
The deterministic heights minimise population contrast at fixed cuts,
so the first variation in a mass perturbation of sum zero vanishes.
For the sample expansion use the same Taylor bound plus the product
of mass and empirical errors. All heights stay in a fixed positive
compact interval there. With prescribed masses the remainders vanish.
The exceptional event has exponentially small probability by DKW and
the scored contrasts are $O(1+\log n)$ everywhere. Thus the uniform
scaled remainder tends to zero in every fixed finite moment.

Here are details for passing the infimum through the limit. Write
$G_n(x)=(P_n-P)[0,x)$, $r=\|t-t^*\|_\infty$. Telescoping the bin
scores gives a sum of the fixed jumps times
$G_n(t_j)-G_n(t_j^*)$, plus $O(r e_n)$ since the heights and scores
are Lipschitz. The [KMT coupling](../../vendor/kmt/README.md) replaces
$G_n(x)$ by $n^{-1/2}$ times a bridge at $F(x)=P[0,x]$, with uniform
error $O_{L^m}(\log(n)/n)$ for every fixed finite $m\ge1$. Continuity
and one-sided limits cover strict cuts. For $t=t^*+n^{-1/3}u$ on a
fixed box the bridge's linear term disappears after scaling. The remaining
Brownian increments lie in disjoint neighbourhoods, with time changes
$n^{1/3}(F(t_j)-F(t_j^*))\to f(t_j^*)u_j$ uniformly. Scaling and continuity
give the local limit $(1+q)Q-W_\sigma$ in the uniform topology, signs
absorbed by symmetry.

For a ball $r\le R n^{-1/3}$, $R\ge1$, the supremum of the absolute
scaled noise has $L^m$ norm at most $K_m\sqrt R$ up to the diameter
of the scaled domain. This follows from the Brownian maximal inequality
on the two sides of each cut, and $R n^{-1/6}=O(\sqrt R)$ for the
coefficient and bridge errors. Compactness, uniqueness and curvature
give $\Delta\ge c r^2$ globally for some $c>0$. On a shell $R$ to $2R$
the positive improvement above zero is therefore bounded by
$(U_{2R}-cR^2/2)_+$ apart from the single uniform remainder, with
$\|U_{2R}\|_m\le K_m\sqrt{2R}$. Its expectation is $O(R^{2-3m/2})$
by the moment bound. Summing over dyadic shells controls the tails
uniformly, and the same estimate holds for the limit. The value at
$t^*$ is zero up to the remainder. This proves convergence of expected
minima, with the claimed constant by Brownian scaling.

The same comparison against $t^*$ bounds the probability of selecting
a shell by $O_m(R^{-3m/2})$ using the remainder's bounded moments.
Taking $m$ arbitrarily large gives bounded moments of every fixed order
for $n^{1/3}r$ at the fit and for $n^{2/3}A_n,n^{2/3}B_n$ (use
Cauchy–Schwarz on each shell). These bounds use fixed $k,w$ throughout.

**Conjecture.** The associated joint parameter limit is
$n^{1/3}(\hat t-t^*,\hat c-c)\Rightarrow (Z,Dc(t^*)Z)$.
This needs a unique limiting argmax or a tie argument. At fixed cuts
the empirical height error is only $O_P(n^{-1/2})$. The derivative here
is of the deterministic height map, which differs between mass rules.

### How the Lean proof differs

The steps are in [oracle/lean/FactorFour](../lean/FactorFour.lean). They follow the argument above for
both losses, with these changes.

* The cuts are real. Suprema are taken over rational displacements near $t^*$. A real cut is moved slightly to the
  left, which does not change the strict-left counts ([round](../lean/FactorFour/Compare.lean)).
* Away from $t^*$ the noise is bounded by $e_n$, so $Cn^{2/3}e_n^2$ controls the gain there
  ([upper](../lean/FactorFour/Bounds.lean)). No sum over shells is needed.
* In the window all errors are at most $\epsilon\Delta(t)$ plus terms that vanish in mean. This changes $1+q$ to
  $1+q\pm2\epsilon$, and $\epsilon\to0$ at the end.
* In the window the Gaussian noise has exactly the law of independent two-sided Brownian motions, one for each cut
  ([field_law](../lean/FactorFour/Law.lean)). An
  [integrable envelope](../lean/FactorFour/Noise.lean) with an arbitrarily small quadratic term gives convergence in mean.
* $\Delta(t^*+h)=Q(h)+o(|h|^2)$ is the only expansion of the loss that is used
  ([expansion](../lean/FactorFour/Local.lean)).
* The limit theorem is stated once, for any loss whose scores have the expansion above up to a small error
  ([limits](../lean/FactorFour/Ratio.lean)). Least squares and likelihood are two cases of it.
* For likelihood the error is at most a constant times $(1+\log n)(e_n^2+n^{-2})$ for every sample in $[0,1)$. If $e_n$ is small, this is the
  Taylor bound above. Otherwise the scores are $O(1+\log n)$ and $e_n^2$ is bounded below. So the second moment of $e_n$ is
  enough, and the exponential DKW bound is not used.

### Other shapes of the loss

The scaling argument for the factor four gives $2p$ if the loss grows like $|u|^p$ around the best cut.

* **Lean** for Brownian motion, for every $p>1/2$ and all cuts whose score comes within a tolerance tending to zero of the maximum ([`meanMax_scale`](../lean/HistogramAIC/PowerFactor.lean),
  [`power_factor`](../lean/HistogramAIC/PowerFactor.lean)).
* **Paper**, [AI-refereed](../reviews/fixed-count-cic-referee.md), for a fixed density with $p>1$. The window around the best cut then holds more and more observations. A smooth density has $p=2$, and that case is Lean for samples as well.
* The case $p=1$ describes a jump that shrinks slowly as $n$ grows. Its factor is two, as in the AIC of [Ninomiya (2005)](../../literature/bins-and-penalties.md#ye-efron-and-ninomiya), which charges 6 per change point.
* At a jump of *fixed* size only finitely many observations lie in the window. The factor then depends on the jump, and was 1.6 to 2.0 (**Simulation**,
  [table](../reviews/fixed-count-cic-referee.md#findings)).

### Two bins under iid sampling

**Lean.** For least squares, empirical heights, $f(x)=1/2+x$ and
$w=1/10$, [linear_cic and unconditional](../lean/HistogramAIC/Linear.lean)
prove all three limits above. Here $t^*=1/2$, the population heights
are $3/4,5/4$, and
$$
 M=\sup_{u\in\mathbb R}\{W(u)-u^2/4\},\qquad C=E M.
$$
[peak_int and constant_pos](../lean/HistogramAIC/Peak.lean) give
$0<C<\infty$. Thus [factor_four](../lean/HistogramAIC/Linear.lean)
gives $O_n/E A_n\to4$. The [fitting rule](../lean/HistogramAIC/Sample.lean)
allows any measurable rational cut within $1/(1+m)$ of the best **scaled**
training score, $m=n^{1/3}$.
One exists by taking the first acceptable cut in an enumeration.
[compete, mise and optimism_contrast](../lean/HistogramAIC/Contrast.lean)
show that the bound holds against **every real cut**, that
$m^2(\mathrm{MISE}-1/48)\to C/3$, and that the correction is exactly the
expected test minus training contrast for $n>0$. The strict left count
is locally constant from the left, even with ties. The rational lower
endpoint is included. This avoids requiring attainment at a discontinuity.

Here is how the proof controls the error in the Wiener approximation.
Write $F(t)=(t+t^2)/2$, $e_t=P_n[0,t)-F(t)$,
$h_t=e_t^2/[t(1-t)]$ and $\Delta_t=(t-1/2)^2/4$. Exactly,
$$
 A_n(t)=\Delta_t+h_t,\qquad
 B_n(t)=e_{1/2}-e_t-\Delta_t+h_t.
$$
The [tilted value theorem](../lean/HistogramAIC/Mean.lean) applies the
[empirical bridge coupling](../lean/HaarRisk/PaperKmt.lean) to the
difference of the two counts. DKW gives $E\sup_t m^2 h_t\le100/m$.
The [uniform comparison](../lean/HistogramAIC/Sandwich.lean) absorbs
the bridge correction into an arbitrarily small change of curvature
and an integrable error. More precisely, if $r_n\to0$ bounds the second
moment of the scaled coupling error, take
$\epsilon=\sqrt{|r_n|+1/m}$. The two bounding Gaussian problems have
curvatures $1+q\pm\epsilon$, with mean error at most $6\epsilon+200/m$.

The [Gaussian field identity](../lean/HistogramAIC/Clock.lean) uses the
exact clock $m(F(t)-F(1/2))$. At curvature $b>0$ the maximum has the law
of $b^{-1/3}$ times the maximum at curvature one with $m$ replaced
by $mb^{2/3}$. [window_mean](../lean/HistogramAIC/Window.lean) uses an
[integrable quadratic envelope](../lean/HistogramAIC/PathBound.lean)
on both half-lines. This gives convergence in mean before taking
secants. No finite-sample equality to a Wiener process is assumed.

### What perfect CIC selects

Compare [perfect CIC](#definition-and-a-sufficient-condition-for-cic-attainment)
with hindsight on the same fits to isolate the role of the population gap.

**Lean.** In the linear experiment above, offer one bin and the fitted
two-bin histogram. [perfect_cic, leading_cic and regret](../lean/HistogramAIC/Selection.lean)
give the same expansion for perfect CIC, CIC with penalty $4C/(3m^2)$
and hindsight,
$$
 E L_{\rm selected}=\frac1{48}+\frac{C}{3m^2}+o(m^{-2}).
$$
In fact any deterministic penalty difference tending to zero works.
The expected regret relative to hindsight is $O(1/n)$. One bin has
loss $1/12$, leaving a gap of $1/16$. Once the scaled fitting tolerance
and the unscaled penalty difference are at most $1/256$ and $m\ge1$,
both choices agree on two bins whenever the CDF discrepancy is at most
$1/256$. Bounded losses and the DKW second moment suffice.

**Lean.** [near_ties](../lean/HistogramAIC/NearTies.lean) proves the limits in the next
paragraph, for every measurable fit with the tolerance above. It also proves $0<\Pr(M>\tau)<1$.
[near_ties_price](../lean/HistogramAIC/NearTies.lean) gives the same for any penalty difference with scaled
limit $\tau>0$. Ties go to the fitted cut.

Now keep two bins and choose between the fixed midpoint
and the free fit above. This is a choice of width floor ($1/2$ versus
$1/10$). Both population losses are $1/48$. With $\tau=4C/3$,
$$
 \Pr(\text{perfect CIC chooses free})\to\Pr(M>\tau),\qquad
 m^2(E L_{\rm CIC}-1/48)\to \tfrac13 E[M\,\mathbf 1_{\{M>\tau\}}]>0.
$$
Hindsight and the best deterministic choice have zero limit at this
scale. Thus the expression on the right is also the limiting scaled
regret. The same result holds for any deterministic free minus fixed
penalty with scaled limit $\tau$.

The proof on paper is as follows. Here $A_n(1/2)=B_n(1/2)=h_{1/2}$ has expectation $15/(16n)$
by the binomial variance. The fixed penalty is twice that, so the scaled
penalty difference $\tau_n$ tends to $\tau$. Put
$J_n(q)=\sup_t m^2[B_n(t)-qA_n(t)]$. For each fixed $|q|\le1/2$,
$J_n(q)$ converges in law and first moment to $(1+q)^{-1/3}M$.
Indeed the same pathwise comparisons as above sandwich it between
variables with that limiting law, up to errors vanishing in mean.
The Gaussian window convergence applies also along the two varying
curvatures. The midpoint gives $J_n(q)\ge0$, so first moment convergence
gives uniform integrability.

There is no atom at $\tau>0$ (Lean, [peak_ne](../lean/HistogramAIC/PeakAtom.lean)). Regress $W(u)$ on
$Z=(W(1)+W(-1))/2$. The coefficient is $\min(|u|,1)$ and the residual
process is independent of $Z$. Conditional on the residual, increasing
$Z$ strictly increases any positive maximum, by testing a maximiser
away from zero. Maxima exist by the quadratic tail bound. The normal
variable $Z$ has no atoms. Also $M\ge W(1)-1/4$ gives the positive tail.
This proves the selection probability since the free fitting error is
$o(1)$ on the $m^2$ scale and the midpoint term tends to zero.

For the loss, take expected maxima over the **two search spaces**,
$$
 V_n(q)=E\max\{(1-q)m^2h_{1/2},J_n(q)-\tau_n\}
 \ \longrightarrow\ V(q)=E[((1+q)^{-1/3}M-\tau)_+].
$$
Testing the selected fit at both signs of $q$ gives
$V_n(q)\ge V_n(0)-o(1)-qm^2 E A_{n,\rm selected}$.
Take $n\to\infty$ at fixed positive and negative $q$, then $q\to0$.
The no-atom argument and domination by a constant times $M$ give
$-V'(0)=E[M\,\mathbf 1_{\{M>\tau\}}]/3$. The secants therefore
give the formula without taking a joint argmax limit.

The Lean proof uses secants for the probability too, by moving $\tau$ in place of $q$. It shows
$E(J_n(q)-\tau_n)_+\to V(q)$ directly from the pathwise comparisons
([aboveMean_limit](../lean/HistogramAIC/Truncated.lean)), without a limit in law. A positive maximum is shown to increase
strictly in $Z$ from points near the supremum, so no maximiser is needed.

**Simulation.** [Code](../sim/cic/selection.cpp) and
[output](../sim/cic/selection.txt) give $\Pr(M>4C/3)\approx0.2493$
and scaled regret $0.1879$, compared with $C/3\approx0.4185$ for always
fitting freely. In samples of size $n=1000$ the first share is $0.35$ ([table](../reviews/fixed-count-cic-referee.md#findings)). The Monte Carlo standard errors are $0.0004,0.0002,0.0003$,
respectively. Each of 32 independent batches uses 16,384 paths and
estimates its own threshold. On $[-12,12]$ replace the parabola by
chords of length $h=1/16$, shifting the maximum by at most $h^2/16$.
Given the two drifted endpoint values $a,b$, the bridge crosses
$v\ge\max(a,b)$ with probability $\exp(-2(v-a)(v-b)/h)$, so we can
sample each interval maximum directly. The standard errors omit
truncation, chord and finite-batch bias. Compile with
`g++ -std=c++17 -O3 oracle/sim/cic/selection.cpp -o /tmp/cic-select`
and run `/tmp/cic-select`.

**Paper.** A count comparison can also have a tie. For uniform data
offer one bin and a freely fitted split with $w=1/10$. Here the regular
cube root hypotheses fail. The two-bin ISE and training gain over one
bin are **both** $M_n/n$ with
$M_n=\sup_t n(P_n[0,t)-t)^2/[t(1-t)]$ up to $o(1)$ in $M_n$ for an
$o(1/n)$ near fit. Hence the exact penalty is twice the expected ISE.
The empirical process limit and DKW give convergence of $M_n$ in law
and mean to $U=\sup_{w\le t\le1-w}\mathbb B(t)^2/[t(1-t)]$ for a standard
Brownian bridge $\mathbb B$. Its law has no atoms by conditioning on
the residual after regression on $\mathbb B(1/2)$. The coefficient is
strictly positive throughout the interval, so any fixed positive
maximum of the absolute standardised bridge has at most two possible
values of the conditioning variable. Consequently
$n E L_{\rm CIC}\to E[U\,\mathbf 1_{\{U>2 E U\}}]>0$, whereas one bin
and hindsight have zero loss.

## 3. Estimating the correction from the observations

**Lean.** [overlap](../lean/HistogramAIC/Calibration.lean) treats an
arbitrary training block, an independent nonempty iid validation block
and integrable training and validation scores (integrable per-point
score for almost every training block). If $r=b/n$ and $S$ is a uniform
size-$b$ subsample without replacement, independent of the iid data,
exchangeability gives the same block experiment. With the **same**
fit in both terms and a contrast affine in the empirical measure,
$$
 E[R_n(\hat g_S)-R_S(\hat g_S)]=(1-r)O_b(k,w).
$$
Indeed the full score mixes training and validation with weights $r,1-r$.
Lean proves the product-block identity. The reduction by exchangeability
is the usual iid reordering.

**Paper.** The [archived implementation](https://github.com/JonasMoss/cuberoot/blob/f58eb26569fa9c6d16ab049a6206d4ae55002de9/OppgaveR/cicBias.R#L79-L87)
uses this comparison in reward units, by default with a half sample.
When $O_n\sim D n^{-\alpha}$ at the same fixed candidate, the ratio of
the unadjusted mean to the target tends to $(1-r)r^{-\alpha}$ for a
limiting fraction $0<r<1$. At half size this is 1 for $\alpha=1$ and
$2^{-1/3}\approx0.794$ for $\alpha=2/3$. Multiply by $r^{2/3}/(1-r)$
in the latter regime. This corrects a mean, without guaranteeing
concentration. The archived [score function](https://github.com/JonasMoss/cuberoot/blob/f58eb26569fa9c6d16ab049a6206d4ae55002de9/OppgaveR/histogram_base.R#L66-L86)
also transfers $1/m$ mass from the first to last bin when evaluating
on $m$ observations. For a fixed histogram this adds $(d_k-d_1)/m$
to its reward, with $d_j=\log c_j$ or $2c_j$. Undo this term to use
the exact identity. Its size is lower order for bounded endpoint scores
at fixed count. The calculation alone cannot diagnose the historical
simulation results.

### A paired estimator

**Lean.** Let $R_X(g_Y)$ denote the contrast on block $X$ of the fit
learned from $Y$. For independent identically distributed blocks of size $b$ use
$$
 U_b=\tfrac12\{R_Y(g_X)-R_X(g_X)+R_X(g_Y)-R_Y(g_Y)\}.
$$
[paired_mean and paired_center](../lean/HistogramAIC/Pairs.lean) give
$E U_b=O_b$ under integrability and exact cancellation of any reference
score depending only on the evaluation block. [replicas_mse](../lean/HistogramAIC/Pairs.lean)
gives mean squared error about the mean of $\operatorname{Var}(V)/m$
for the average of $m>0$ independent copies of any square-integrable $V$.

**Paper.** Under section 2's assumptions, split the sample into
$m=\lfloor n/(2b)\rfloor$ independent pairs with $b\to\infty$, $b/n\to0$.
Refit at the same $k,w$ and use
$$
 \widehat O_n=(b/n)^{2/3}\frac1m\sum_{i=1}^m U_{b,i}.
$$
Then $n^{2/3}(\widehat O_n-O_n)\to0$ in mean square. Indeed the bias
claim follows from the common limit. To bound the variance, subtract the
reference $g^*_k$ in each score. The training terms are covered by the
moment bounds above. The independent test term conditional on $X$ has
mean $A_b(X)$ and variance at most
$P(s_{g_X}-s_{g^*_k})^2/b$, where $s_g=-2g$ or $-\log g$.
On the good event the numerator is $O(r_X+r_X^2+e_b^2+b^{-2})$ with
$r_X$ the largest cut displacement. The changed intervals have total
length $O(r_X)$ and elsewhere heights change by $O(r_X+e_b+1/b)$.
On the exceptional event use the logarithmic bound. Thus $b^{2/3}U_b$
has bounded second moment. Pairing removes the larger root-$b$ fluctuation
of the reference. The pairs need only be independent of each other.
The final full-sample fit can reuse their observations.

## 4. Computing the Brownian constant

**Paper.** Each population bin contributes a function of two consecutive
endpoints. For both mass rules the Hessian is tridiagonal. On an ordered
grid of $M$ possible displacements per cut, initialise
$V_1(x)=\sigma_1W_1(x)-H_{11}x^2/2$. For $2\le j<k$ use
$$
 V_j(x)=\sigma_j W_j(x)-H_{jj}x^2/2+
 \max_y\{V_{j-1}(y)-H_{j-1,j}yx\}.
$$
Finally take $\max V_{k-1}$. Induction over the last cut proves the
recursion. The inner maximum is the upper envelope of lines with
ordered slopes (reverse if needed). Drop dominated lines at the back,
then advance through breakpoints in query order. Each line enters and
leaves at most once. Handle equal slopes by retaining the largest intercept.
This costs $O(kM)$ operations and $O(M)$ working space for the value
given rows in sequence. It addresses the $M^{k-1}$ obstacle discussed
in the thesis. Grid error, truncation, and estimation of $H,\sigma$ remain.

For $f(x)=1+a(2x-1)$ with $0<a<1$, least squares and empirical masses,
projection error is $a^2\sum \ell_j^3/3$ by direct integration. The
optimum is equally spaced if $w<1/k$. Setting $u_0=u_k=0$ gives
$$
 Q(u)=\frac{a^2}{k}\sum_{j=1}^k(u_j-u_{j-1})^2,\qquad
 \sigma_j=\frac{4a}{k}\sqrt{f(j/k)}.
$$
For $k=2$ the maximiser is distributed as $(2/a)^{2/3}\xi$,
$\xi=\arg\max_s\{W(s)-s^2\}$. Hence $C/3=2^{4/3}a^{2/3}E\xi^2$.

**Simulation.** [Code](../sim/cic/linear.cpp) and [output](../sim/cic/linear.txt)
for $a=0.8$. Compile with `g++ -O3 -std=c++17 oracle/sim/cic/linear.cpp -o /tmp/cic`
and run `/tmp/cic`. The code checks 100 small grids against exhaustive search.
For two bins, $w=0.1$, the finite-sample calculation checks both one-sided
limits at every observation and the width boundaries. The reward is convex
between observations. A one-sided optimum denotes the limiting fit and
training score from that side. Entries are scaled by $n^{2/3}$, with
4,000 independent repetitions per row.

| $n$ | Mean excess | Mean improvement | Sum (Monte Carlo SE) | Improvement / excess |
|---:|---:|---:|---:|---:|
| 250 | 0.846 | 1.823 | 2.668 (0.027) | 2.16 |
| 2,000 | 0.638 | 1.730 | 2.367 (0.023) | 2.71 |
| 16,000 | 0.601 | 1.727 | 2.328 (0.023) | 2.88 |

The predicted ratio is 3. On $[-8k,8k]$ with mesh $1/512$, the estimated
grid maxima $C$ are 1.659, 2.922 and 3.921 for $k=2,4,8$.
Coarsening the mesh by four on the same paths lowers them by 0.041,
0.061 and 0.069. These are biased approximations to continuum values.
No fitted pilot enters the experiment.

## 5. Signed prices and exact counts

**Lean.** The local Brownian experiment uses $[0,T]$, minimum width
one, $dY=\theta y\,dy+dW$ and the increment of $Y$ divided by width
as fitted height. Use ordinary counts and the total costs
$$
 B=\theta^2\sum_I |I|^3/12,\quad N=\sum_I W(I)^2/|I|,\quad
 X=\theta\sum_I\int_I(y-\operatorname{mid} I)\,dW(y),
 \qquad S=B-N+2X,\quad D=B+N .
$$
Here $W(I)$ is the increment and integration by parts defines the
integral for data-dependent cuts. For **every real** price $p$ and
$|q|\le1/2$, [mean_limit_signed](../lean/Penalised/Mean.lean) gives
the limit along integer horizons
$$
 H_\theta(p,q)=\lim_{T\to\infty}\frac1T E\min_\pi
       \{S+p|\pi|+qD\}.
$$
Write $C_\theta(p)=\partial_q H_\theta(p,0)$ and
$$
 J_\theta(p,q)=(1-q)H_{\theta/(1-q)}(p/(1-q),0).
$$
[brownian_deriv_signed](../lean/Penalised/BrownianPeak.lean) proves
that both derivatives in $q$ at zero exist and equal $C_\theta(p)$.
Changing the slope and price in this way adds $q^2B/(1-q)$ to the
tilted objective. It permits use of the ordinary least-squares
maximisation argument at every small tilt.

The sign matters. Forcing many bins may require a subsidy.
The [common cut proof](../lean/Penalised/CommonCut.lean) uses a
Brownian event that forces a cut at the same point in four overlapping
optimisations. Its main local comparison survives either sign.
[clipped_trial](../lean/Penalised/ThreeKnots.lean) inserts at most two
cuts without deleting any, then replaces at most ten interior bins by
four. The count changes by at most six either way. A sufficiently
large tent absorbs $6|p|$ in the comparison, uniformly for nearby
tilts after [rescaling](../lean/Penalised/Localize.lean). In the
integrability and rare-event bounds, a signed price costs at most
$|p|$ per unit length because every bin has length at least one.

**Lean.** For every $0<z<1$, [support_interior](../lean/HistogramAIC/Support.lean)
gives a finite $p$ such that
$$
 H_\theta(s,0)\le H_\theta(p,0)+(s-p)z\qquad(s\in\mathbb R).
$$
Indeed $H_\theta(p,0)-pz$ is continuous. Unit bins drive this objective
to $-\infty$ at the negative end, and repeating bins of integer length
$m>1/z$ does so at the positive end. For $\theta\ne0$ the earlier
[support_interval](../lean/HistogramAIC/Support.lean) also gives
strictly positive prices for a range of small count densities.

**Lean, conditional.** [count_optimism and risk_of_mean_recovery](../lean/HistogramAIC.lean)
apply at any fixed signed price to tilings with integrable costs.
For $k_T/T\to z$, assume their mean unpriced training cost satisfies
$E S_{T,k_T}/T\to H_\theta(p,0)-pz$. Then
$$
 E D_{T,k_T}/T\to C_\theta(p),\qquad
 E(D_{T,k_T}-S_{T,k_T})/T\to C_\theta(p)-H_\theta(p,0)+pz.
$$
Adding back the price gives a mean shortfall $o(T)$ in the free
optimisation. Two tilt secants squeeze the expected loss. At price zero
[free_optimism](../lean/HistogramAIC.lean) gives the corresponding
unconditional calibration for an optimal fit with free count.

### Recovering the training cost with an exact count

**Lean.** [repair_bracket](../lean/HistogramAIC/ReserveBracket.lean)
is a pathwise sufficient condition. Use $n$ consecutive blocks of
integer length $M$, let $B(s)$ sum their minima at price $s$, and
put $r=T-nM>0$. Suppose $p\in\mathbb R$, $\epsilon,u>0$,
$2M+r/u\le r$, and
$$
 B(p)-B(p-\epsilon)\ge\epsilon(k-r),\qquad
 B(p+\epsilon)-B(p)\le\epsilon(k-r/u).
$$
Then some exact $k$-bin tiling has priced cost at most
$$
 B(p)+\epsilon nM+(\theta^2u^2/6+|p|)r
 +600[\operatorname{account}(W,T)-\operatorname{account}(W,nM)].
$$
The account sums squared local oscillations with boundary terms.
Switching individual blocks between the two prices changes the count
by at most $M$ per block. The slack permits the
[equal-bin completion](../lean/HistogramAIC/Reserve.lean).
Only three sums of optimal **values** need probability bounds.
In section 6 the sample version spreads the reserve across the interval
so that the remaining blocks see the full density profile.

## 6. Perfect CIC over all feasible counts

### The result

**Lean** for the ratio of expected losses, [`perfect_matches`](../lean/CountCurve/Main.lean), for all $w\to0$ with $\liminf n^{1/3}w>0$.
**Lean** for the limits of the two expected losses when $n^{1/3}w\to c>0$, [`perfect_limit`](../lean/NumberPrice/Main.lean) and [`hindsight_price`](../lean/NumberPrice/Main.lean).
**Paper** for the rest below, [AI-refereed](../reviews/perfect-cic-referee.md).

Let $f$ be a strictly positive, nonconstant $C^1$ probability
density on $[0,1]$. The derivative can vanish or change sign. Let
$w=w_n$ satisfy $n^{1/3}w\to c\in(0,\infty)$ and $T=1/w$.
Use least squares and empirical heights. At **each** count
$1\le k\le\lfloor T\rfloor$ take a measurable fit within a common
deterministic $o(1/(nw))$ of the infimum of the per-observation training
contrast. Allow all real cuts with widths at least $w$. Set
$$
 \hat k\in\arg\min_k\{R_n(\hat g_k)+E[R(\hat g_k)-R_n(\hat g_k)]\},
 \qquad k^\circ\in\arg\min_k L_k .
$$
For any measurable ties there is a finite $d_*>0$ such that
$$
 nw\,L_{\hat k}\longrightarrow d_*,\qquad
 nw\,L_{k^\circ}\longrightarrow d_* \quad\text{in }L^1,\qquad
 nw\min_k E L_k\longrightarrow d_*.
$$
In particular the expected regret is $o(n^{-2/3})$ and the ratio of
the two expected losses tends to one. Neither selector receives an
interior restriction. Equality of the selected counts is not asserted.
The result includes $f(x)=1/2+x$. The correction is the **exact mean**
for each sample size and each candidate. Extrapolating the fixed-count
CIC formula is a separate problem.

The same proof applies to section 5 with $\theta\ne0$,
$T\to\infty$, cost tolerance $o(T)$, training cost $S$, loss $D$,
correction $E(D-S)$ and normalisation $1/T$ in place of $nw$. The proof
below treats both experiments together. It uses the signed derivative
in Lean. Its uniform stochastic bounds and their assembly for these
experiments are paper arguments. The Lean proof of the ratio goes another way.

### How the Lean proof of the ratio differs

The files are in [oracle/lean/CountCurve](../lean/CountCurve/Main.lean). Write $G_k$ for the realised gap $D_k-S_k$, divided by $T$.
The ratio needs only that the differences $G_k-G_l$ become deterministic, for all $k,l\ge\delta T$ at once.
It does not need the limits $s,d$ or supporting prices.

* **All counts at once** ([`Control`](../lean/CountCurve/Row.lean)). One random variable with a bounded second moment controls the gap
  and the loss of every partition with widths at least $w$. This replaces (3) and (4).
* **Wide bins** ([`ratio_wide`](../lean/CountCurve/WideRegime.lean)). If $nw^3\to\infty$, that bound alone gives the ratio.
* **Critical widths** ([`ratio_critical`](../lean/CountCurve/CriticalRegime.lean)). If $n^{1/3}w\to c>0$, it reduces the claim to the settled differences.
* **Settled differences** ([`settle`](../lean/CountCurve/Settle.lean)). Cut $[0,1]$ into blocks of width $Jw$ and couple each to its own Brownian motion.
  Take a finite ladder of prices $p$ and the weights $q\in\{0,\pm\eta\}$ of the loss. The sum over the blocks of the least score plus $q$ times loss plus $p$ per bin is
  a lower bound for every partition, up to small errors.
* **An exact count without reserve blocks** ([`sweep`](../lean/CountCurve/Sweep.lean)). For the upper bound at a given $k$, lower the price block by block along the ladder.
  The number of bins changes by a bounded amount at each switch, so some switch hits $k$ up to one block. Equal bins in the short strip at the
  right end make it exact ([`build`](../lean/CountCurve/Split.lean)).
* **The largest counts** ([`packed_low`](../lean/CountCurve/PackedMean.lean)). At very negative prices the cost of a block is close to that of the unit grid.
  This is affine in $q$ on average, so one small $\eta$ serves all prices ([`Profile.tilt_all`](../lean/CountCurve/CurveEnds.lean)). No separate argument at $k=T$ is needed.

### The count curve

Set $v(x)=f(x)$ and $a(x)=c^{3/2} f'(x)$ in the sample experiment.
Use $v=1,a=\theta$ in the homogeneous experiment. Put
$\theta_x=a(x)/\sqrt{v(x)}$ and
$$
 j(p,q)=\int_0^1 v(x) J_{\theta_x}(p/v(x),q)\,dx,\qquad h(p)=j(p,0).
$$
The position dependence $p/v(x)$ is needed for an **ordinary** price.
For $0<z<1$, choose any maximiser $p_z$ of $h(p)-pz$ on $\mathbb R$,
and set
$$
 s(z)=h(p_z)-p_z z,\qquad
 d(z)=\partial_q j(p_z,0)=\int_0^1 v(x) C_{\theta_x}(p_z/v(x))\,dx.
$$
Set
$$
 s(1)=\int_0^1(a^2/12-v),\qquad d(1)=\int_0^1(a^2/12+v),\qquad
 d_*=\min_{0<z\le1} d(z).
$$
Below we show that these definitions are unambiguous, that $s,d$
are continuous on $(0,1]$ and that $d(z)$ diverges at zero.
In the sample case write $S_k=n[R_n(\hat g_k)-R_n(f)]$,
$D_k=n L_k$. In the Brownian case use the totals in section 5.
For every fixed $0<\delta<1$ the key assertion is
$$
 E\sup_{\delta\le k/T\le1}
 \left(\left|S_k/T-s(k/T)\right|+\left|D_k/T-d(k/T)\right|\right)\to0.
 \tag{1}
$$
**Lean** ([NumberPrice](../lean/NumberPrice/Main.lean)). For $kw\to z\in(0,1]$ the mean loss, times $nw$, tends to $d(z)$, and the
mean gap to $d(z)-s(z)$ ([`number_is_price`](../lean/NumberPrice/Main.lean), [`number_top`](../lean/NumberPrice/Main.lean)). All maximisers $p_z$ give the same $d(z)$
([`same_loss`](../lean/NumberPrice/Main.lean)). For $p\ne0$ the best fit at the price $p$ has about $h'(p)/w$ bins and the loss $d(h'(p))$
([`price_is_number`](../lean/NumberPrice/Main.lean)). The mean of the least loss tends to $\inf_pd(h'(p))$, written there as
the infimum over $p$ of $\int vC_{\theta_x}(p/v)$ ([`hindsight_price`](../lean/NumberPrice/Main.lean)).
Lean proves the loss half of (1) and the gap half in probability, uniformly in $k$ ([`values`](../lean/NumberPrice/Number.lean)), and not in $L^1$.
It does not state that $d$ is continuous or that its minimum is attained, and it does not cover the homogeneous experiment.
The proof keeps the settled differences of the ratio proof. At each $z$ they come with a price $p$ and a small weight $q$ at which the
block costs touch the curve. Concavity in $q$ and the derivative at $q=0$ then give the loss.

The supremum only includes feasible integers. The common random
reference $R_n(f)$ is crucial when estimating fluctuations and cancels
from the choice of count. Its expectation is $R(f)$.

### A uniform path bound

Rescale the sample by $y=x/w$. On $[0,T]$ use the signal and cumulative
noise
$$
 g(y)=\sqrt{nw}\, f(wy),\qquad
 U(y)=\frac{\#\{i:X_i<wy\}-nF(wy)}{\sqrt{nw}},
$$
where $F$ is the population CDF. Endpoints have no observations almost
surely. In the Brownian model $g(y)=\theta y$ and $U=W$. In either
case define, for an arbitrary partition,
$$
 B=\sum_I\int_I(g-\bar g_I)^2,\quad
 N=\sum_I U(I)^2/|I|,\quad
 X=\sum_I\int_I(g-\bar g_I)\,dU .
$$
Here $\bar g_I$ is the spatial average. Integration by parts uses
the left count at both ends. Expanding the fitted contrast and loss
gives **exactly** $S=B-N+2X,\ D=B+N$. Adding a constant to $g$ has
no effect. For $|q|\le1/4$ write
$$
 P_{p,q}=(1-q)S(g/(1-q),U)+pk
       =S+pk+qD+\frac{q^2}{1-q}B .                           \tag{2}
$$
For the rescaled signal the derivative is uniformly bounded and
$g'(Tx)\to a(x)$ uniformly.

Let $R_i$ be the oscillation of $U$ on the $i$th closed unit cell
truncated at $T$, and $Z=1+T^{-1}\sum_i R_i^2$. All fixed moments of
$Z$ are uniformly bounded. Indeed the
[empirical bridge coupling](../lean/HaarRisk/PaperKmt.lean) couples $U$
to
$$
 U^0(y)=\int_0^y \sqrt{f(wt)}\,dW(t)
$$
up to a uniform count error with $L^r$ norm
$O_r(\log n/\sqrt{nw})$ and a rank-one bridge term
$-F(wy)U^0(T)$. This follows by writing a standard bridge at time
$F(wy)$ as a Brownian motion minus its endpoint times $F(wy)$ and
rescaling. The KMT exponential tail gives the stated moment bound,
also for strict counts by left limits. The bridge increment over any
fixed length $M$ is $O_{M,r}(\sqrt w)$ in $L^r$. Gaussian maximal
bounds on each cell and Jensen give the claim. In the Brownian
experiment use $U^0=U$.

The following estimates hold **simultaneously** for all partitions,
with constants independent of $T$. The same local estimates hold for
a subcollection of bins using only the cells they meet.
$$
 N\lesssim TZ,\qquad |X|\lesssim TZ+\sqrt{B\,TZ},\qquad
 P_{p,q}\ge B/2-C_p T Z.                                    \tag{3}
$$
For $N$ telescope the increment through its cells and use
Cauchy–Schwarz. Each interval of length $\ell\ge1$ meets at most
$\ell+2$ cells and each cell meets a bounded number of bins.
To bound $X$, refine each bin to widths in $[1,2]$. On those pieces,
integration by parts bounds the contribution by a constant times
the sum of local oscillations. On going back to the original means,
the extra sum pairs differences of means with increments. The sum
of squared differences weighted by piece lengths is the decrease of
$B$, at most $B$. The other squared norm is the refined $N$.
This argument permits flat regions. Young's inequality gives the
last bound in (3), locally with a charge $C_p\sum(1+R_i^2)$ over
the touched cells. For bounded widths the same charge bounds the
absolute cost, with a constant depending also on the width bound.

Equal bins of width $T/k$ have $B\lesssim T(T/k)^2$. Testing the fit
against them at $q=p=0$ gives
$$
 D_k/T+|S_k|/T\lesssim (T/k)^2+Z,\qquad
 |D_k-S_k|/T\lesssim Z+(T/k)\sqrt Z.                         \tag{4}
$$
Conversely $D_k/T\ge B/T\ge b_0(T/k)^2$ for some $b_0>0$
for all large $T$. On a fixed positive fraction of the interval
$g'$ has one sign and absolute value bounded below. Restrict each
bin to this patch, optimise its constant again and use the pairwise
variance identity to lower bound the error by a constant times the
cubed intersection length. Jensen over at most $k$ pieces proves
the claim. All bounds allow the stipulated fitting tolerance.

### A free minimum at signed price

Let $V_T(p,q)=\inf_\pi P_{p,q}(\pi)$. For each fixed $p,q$,
$$
 V_T(p,q)/T\longrightarrow j(p,q)\quad\text{in }L^1.         \tag{5}
$$
Here and below one can use measurable infima. For sample fits, on
each block and at each count there are finitely many assignments of
ordered observations to bins. The widths and assignments give linear
constraints on cuts, with some faces strict. Replace strict inequalities
by slack $1/j$ for positive integers $j$ and take the union. On
each nonempty compact feasible polytope the objective for the fixed
assignment is continuous in cuts, by the expansion of least squares.
Its infimum and a near fit are measurable, for example by enumerating
vertices from linear systems and rational convex combinations of
them. This also handles a singleton feasible grid. For Brownian
paths the objective is continuous on compact cut simplices.

1. **Freeze on fixed blocks.** Partition into blocks of integer length
   $M\ge8$, leaving one last block of length in $[M,2M)$.
   Recenter signal and path at the left endpoint $t$. On the ordinary
   blocks uniformly in $t$, the signal differs from $a(t/T)y$ on
   $0\le y\le M$ by $o(1)$ in $C^1$. The noise differs from
   $\sqrt{v(t/T)}(W(t+y)-W(t))$ by $o(1)$ in every fixed $L^r$
   norm of the supremum, by the coupling above and the maximal
   inequality for the integral of the difference of amplitudes.
   The latter Brownian blocks are independent. For bounded block
   length the error in $P_{p,q}$ is $o_{L^1}(1)$ uniformly over
   tilings. Indeed there are at most $M$ bins with denominators at
   least one, the differences of squares use bounded second moments
   of the path suprema and the cross terms use integration by parts.

   Let $j_M(x;p,q)$ denote the expected frozen minimum divided by
   $M$. It is continuous in $x$ by the same estimates. Second
   moments of the frozen minima are bounded for fixed $M$. Therefore
   the sum of ordinary block minima divided by $T$ converges in
   $L^1$ to $\int j_M(x;p,q)\,dx$, by the variance bound for the
   independent sum and Riemann sums. Keeping any fixed periodic
   subset of blocks multiplies this limit by its retained fraction.
   No independence is claimed for the original sample blocks.
   The last block is negligible for fixed $M$. Now let $M$ grow.
   Scaling by the local noise amplitude gives the pointwise limit
   $v(x)J_{\theta_x}(p/v(x),q)$. Bound (3) and the unit-grid trial
   dominate the normalised means independently of $M$.

2. **Force the block boundaries.** Concatenation gives one inequality.
   Conversely, at each intended boundary $t$ use two auxiliary cuts,
   each within one of $t-2$ and $t+2$, respectively. Keep an existing
   cut if near enough, otherwise insert the target. All widths stay
   at least one. Refinement can only decrease the unpriced part of
   (2), since splitting increases the sum of squared increments
   divided by widths for the rescaled cumulative observation.
   Insertion thus costs at most $2|p|$. Replace the intervening
   tiling by two bins meeting at $t$. Both the old and new costs
   there are bounded by the local charge in (3), since the whole
   stretch has length at most six. These neighbourhoods are disjoint.
   The expected total cost of the repairs divided by $T$ is at most $C_p/M$.
   This proves (5) by taking $T$ first and $M$ second.

The signed price bound makes $h$ 1-Lipschitz. The integer-grid trials
in section 5, integrated over $x$, show that $p_z$ exists for every
$0<z<1$. Differentiating $j$ at zero is justified by dominated
convergence. On each frozen block the optimisers at zero and at
$q$ have expected $B+D$ bounded by a constant times $M$ uniformly
in $x$ and $|q|\le1/4$, by (3) and the unit-grid trial. Testing each
at the other tilt in (2) bounds the mean difference quotients uniformly.
The bound passes to the limit and section 5 identifies the derivative.

### Recovering every interior count

Fix $z\in(0,1)$ and $p=p_z$. The inequality $S_k+pk\ge V_T(p,0)$
gives the lower bound. For the upper bound we show that for each
$\xi>0$ there is a neighbourhood of $z$ on which
$$
 \sup_{k/T\ \text{in the neighbourhood}}
     |(S_k+pk)/T-h(p)|\le \xi                                \tag{6}
$$
with probability tending to one. The neighbourhood may depend on
$\xi$, and only finitely many block statistics enter each test.

* Fix $0<\epsilon<1$ and reserve every $L$th ordinary block plus
  the last block. Put $\eta=1/L$. On the retained blocks let $B(s)$
  sum the minima at prices $s=p,p\pm\epsilon$ and tilt zero. By
  step 1 of (5), in the successive limits $T\to\infty$ and
  $M\to\infty$, $B(s)/T$ approaches $(1-\eta)h(s)$. Since $p$
  supports $z$, the limits of the left and right secants of these
  sums per $T$ are respectively at least and at most $(1-\eta)z$.
  Using the last fraction of the interval as a single reserve could
  change this calculation when $f$ varies.
* In each retained block choose a fit within $\gamma$ of the
  minimum at each of $p-\epsilon,p+\epsilon$. If there are $J$
  retained blocks, the summed counts $K_-,K_+$ satisfy
  $$
   K_-\ge [B(p)-B(p-\epsilon)-J\gamma]/\epsilon,\qquad
   K_+\le [B(p+\epsilon)-B(p)+J\gamma]/\epsilon .
  $$
  This follows by testing the same fits at $p$. Every mixture
  obtained by switching blocks one at a time costs at most
  $B(p)+\epsilon T+J\gamma$ at $p$, since each block count is at
  most $M$. We may take $\gamma=T^{-1}$.
* If the reserve has total length $r$, then $r/T\to\eta$. It can
  fill every integer between the sum of $\lceil\ell/u\rceil$ and
  the sum of $\lfloor\ell\rfloor$ over its block lengths $\ell$,
  where $u=2/z$. These integer intervals are nonempty for large
  $M$. Use equal bins inside each block. The normalised endpoints
  are within $\eta/M+o(1)$ of $\eta/u$ and $\eta$, respectively.
  For $k/T=z$ the target retained-count interval divided by $T$
  therefore contains $(1-\eta)z$ with margins approaching
  $\eta(1-z)$ and $\eta(z-1/u)$. Both are positive.
  Take $M$ large, then a small fixed neighbourhood of $z$.
  With probability tending to one $K_-$ is above the lower
  endpoint and $K_+$ below the upper endpoint simultaneously
  for all these $k$. A single switch changes the count by at
  most $M$, less than the interval length. Thus a mixture enters
  each target interval, even if the successive counts are not
  monotone.
* Filling the reserve costs at most $C_{p,u}$ times its unit-cell
  charge. This is $O(\eta T)$ with probability tending to one
  for fixed $M,L$, by the same independent frozen block argument
  applied to the sum of $1+R_i^2$ (its expected cost per cell is
  uniformly bounded). The last block contributes $o_P(T)$.
  Choose $\epsilon$ and $\eta$ small compared with $\xi$, then
  $M$ large compared with the required secant accuracy. The upper
  bound and (5) give (6), including the chosen fits' tolerance.

To recover loss, test the selected tiling at both signs of $q$.
By (2),
$$
 V_T(p,q)/T\le(S_k+pk)/T+qD_k/T+\frac{q^2 B_k}{(1-q)T}.
$$
For $k/T$ near $z$, (4) bounds the last coefficient $B_k/T$ in
probability simultaneously. In fact $Z$ is bounded by a fixed
constant with probability tending to one, using the frozen unit
cells as above. Choose small fixed positive and negative tilts
first, then take the error in (6) small compared with their
magnitudes. The secants of $j$ at zero place every $D_k/T$ in the
neighbourhood within the prescribed tolerance of $d(z)$ with
probability tending to one. This also shows that all supporting
prices give the same $d(z)$ by taking any deterministic $k/T\to z$.

### The nearly packed endpoint

**Lean.** [few_bad and extract](../lean/HistogramAIC/Packed.lean)
give the geometry for any tiling. For a bin $[x,y]$ of length $\ell$,
put a charge of density $\min(\ell-1,1)$ on $[x-1,y+1]$. The total
charge is at most $4(T-k)$ since
$(\ell+2)\min(\ell-1,1)\le4(\ell-1)$. Among disjoint consecutive
blocks of integer length $M\ge 8$ starting from zero, at most
$4(T-k)/\gamma$ can have charge exceeding $0<\gamma<1/2$.
Every remaining block contains $M-2$ consecutive complete bins with
both endpoints within $2\gamma$ of a unit grid of some phase in
$[0,1]$ relative to the block.

**Paper.** At $k/T\to1$ the slack $T-k$ is small but may still diverge.
It would be incorrect to replace all cut locations by the integer
grid. Instead let $p=0$ and fix $q$. We prove a uniform lower
bound on $P_{0,q}/T$ near this endpoint, with limiting value
$$
 e(q)=\int_0^1 \left[\frac{a(x)^2}{12(1-q)}-(1-q)v(x)\right]\,dx .
$$
For every $\xi>0$ there is $\delta'>0$ such that with probability
tending to one **every** tiling with $k/T\ge1-\delta'$ has
$P_{0,q}/T\ge e(q)-\xi$. For equal-bin tilings the corresponding
upper bound holds too.

1. **Unit grids with arbitrary phase.** On a frozen length-$M$
   block take $M-2$ unit intervals starting at
   $\alpha,\alpha+1,\ldots,\alpha+M-3$, $0\le\alpha\le1$.
   Their cost per $M$ approaches the integrand in $e(q)$ uniformly
   in phase in expected absolute supremum, uniformly for bounded
   $a,v$. For fixed phase, successive unit costs are iid with that
   mean and bounded variance. For phases at distance at most $\rho$,
   each summand varies by at most its modulus of continuity on a
   length-two Brownian path segment. Indeed the linear trend can be
   recentered for each unit bin. The modulus tends to zero in mean
   as $\rho\downarrow0$ by path continuity and the integrable bound
   $C(1+\sup_{0\le t\le2}|W(t)|^2)$, also taking the supremum over
   the compact parameter range. Average these moduli and use a finite
   phase net. For fixed $M$, moving the endpoints by at most
   $2\gamma$ within the block, with lengths still at least one,
   likewise costs $o_{\gamma\downarrow0}(1)$ per block in expected
   supremum by compactness and continuity.
2. **Extract grids.** Use the charge test above. Each bin meeting
   the block in positive length contributes at least
   $\min(\ell-1,1)$ there, by enlargement. Hence in a good block
   the total excess of the touching bins is at most $\gamma$.
   Start with the first cut at or after the left edge. Its offset
   is at most $1+\gamma$. Clip the offset to one and the subsequent
   cumulative excess gives the claimed $2\gamma$ error.
3. **Discard the rest.** The total length omitted by these complete
   bins is at most $2T/M+CM(T-k)/\gamma+2M$. All omitted bins have
   length at least one, so the fraction of cells they touch is at
   most a constant times this bound divided by $T$. By (3) their
   cost from below is controlled by the charge on those cells.
   Cauchy–Schwarz bounds that charge divided by $T$ by the square
   root of this fraction times
   $[T^{-1}\sum_i(1+R_i^2)^2]^{1/2}$, bounded by a fixed constant
   with probability tending to one by freezing. For equal bins
   near saturation the widths are at most two, so the same argument
   bounds the absolute omitted cost. Omitting the deterministic
   target on the bad blocks costs at most a constant times their
   length.

Choose $M$ large, then $\gamma$ small, then $\delta'$ small.
The independent frozen-block averaging of (5) applies to the
suprema in step 1 before choosing any good blocks or phases, since
the nonnegative errors can be summed over **all** blocks. This proves
the bounds. At zero tilt equal bins bound the training optimum from
above. Applying (2) with the two lower tests at nonzero tilts gives
the loss as before, since $e(0)=s(1)$ and $e'(0)=d(1)$.
No derivative at an infinite supporting price is needed.

The neighbourhood conclusions for each $z\in(0,1]$ imply continuity
by testing a deterministic sequence of counts approaching each nearby
point and using uniqueness of limits in probability. A finite subcover
of $[\delta,1]$ gives uniform convergence in probability. Bound (4)
provides uniform integrability, proving (1). The lower bound in (4)
and its proof give $d(z)\ge b_0/z^2$, so the minimum exists and
is strictly positive.

### From the count curve to selection

**Lean.** [exact_regret](../lean/HistogramAIC/Regret.lean) gives a
finite-sample check on a restricted family. If the gaps $G_i=D_i-S_i$
and both selected losses are integrable and $|G_i-c_i|\le U$ almost
surely simultaneously for deterministic $c_i$ and integrable $U$,
the expected regret of minimising $S_i+E G_i$ against hindsight is
between zero and $4 E U$. This follows by comparing both choices
with the realised loss curve.

**Lean.** [Controls.localize, full_regret and Row.oracle_limit](../lean/HistogramAIC/FullRange.lean)
handle unrestricted families. Here $D_i$ denotes loss in any common
units, $C_i=S_i+E(D_i-S_i)$ the corrected criterion. Suppose
simultaneously for deterministic weights $b_i$ and a nonnegative
random $A$ that
$$
 D_i\ge b_i^2,\qquad |C_i-D_i|\le A b_i,\qquad
 D_j\le A^2\ \text{for some } j.
$$
The hindsight minimiser $o$ has $b_o\le A$. The CIC minimiser $a$
satisfies $b_a^2\le D_a\le2A^2+A b_a$, hence $b_a\le2A$ and
$D_a\le4A^2$. If $U_R\ge0$ bounds $|C_i-D_i|$ for $b_i\le R$,
compare the choices on $2A\le R$ and bound the remaining loss by
$8A^3/R$. Thus with integrable gaps, selected losses, $U_R$ and $A^3$,
$$
 0\le E(D_a-D_o)\le 2 E U_R + 8 E A^3/R .
$$
For a sequence of experiments, a uniform third moment bound and
$E U_R\to0$ at each fixed $R>0$ suffice. No restriction on the
competing indices or their growth enters this conclusion.

**Paper.** Apply this result to $S_k/T,D_k/T$ with
$b_k=\sqrt{b_0}\,T/k$. Equation (4) bounds the absolute **centred**
gap by $A b_k$ with $A=C(1+Z)$ after increasing $C$ to absorb the
expectation. The maximum feasible count supplies the benchmark.
For fixed $R$, $b_k\le R$ implies $k/T$ bounded below. By (1) the
gap there differs from $d(k/T)-s(k/T)$ uniformly in $L^1$ by $o(1)$.
The same holds after taking expectations, so the supremum of the
absolute centred gap on that set (zero for an empty set) supplies
$U_R$. This proves vanishing expected regret.

Finally the oracle loss is at most the loss at a deterministic count
approaching a minimiser of $d$. For the lower bound, all sufficiently
small $k/T$ have deterministic lower bound $b_0(T/k)^2>d_*+1$,
and (1) handles the rest. This gives $L^1$ convergence for hindsight,
then also for CIC by nonnegative regret. The deterministic optimum
lies between the expected oracle loss and the deterministic test
above. This completes the proof.

### The limiting correction also works

**Paper.** The same conclusion holds over the full range if we minimise
$$
 R_n(\hat g_k)+\frac{d(kw)-s(kw)}{nw}.
$$
For Brownian data minimise $S_k/T+d(k/T)-s(k/T)$. Indeed (4) and
the limit along deterministic counts approaching $z$ imply
$|d(z)-s(z)|\le C(1+1/z)$ with a common constant for $0<z\le1$.
So the same $A b_k$ bound holds for the discrepancy of this criterion
from realised loss in the units of (1), and (1) again supplies $U_R$.
The pathwise [Controls.regret](../lean/HistogramAIC/FullRange.lean)
applies to either criterion. This correction depends on the unknown
density. At the packed endpoint $d(1)-s(1)=2$ for the sample, so
the limiting penalty there is $2/(nw)$. For the linear example
$d(1)=1+c^3/12$.

In fact for either correction there is **uniform relative calibration**.
Use $C_k$ for the corrected criterion after subtracting the common
reference, in the units $S_k/T$. Then
$$
 E\max_{1\le k\le\lfloor T\rfloor}
 \left|\frac{C_k}{D_k/T}-1\right|\to0.
$$
For $k/T<\delta$, divide the $A b_k$ bound by $b_k^2$ to obtain
$A\delta/\sqrt{b_0}$. For $k/T\ge\delta$ use (1) and
$D_k/T\ge b_0$. This relative statement uses the common reference $R_n(f)$.

For both criteria and for hindsight the distance of $k/T$ from
$\arg\min d$ tends to zero in probability. Indeed (4) and the lower
bound on approximation error exclude a neighbourhood of zero with
arbitrarily high probability. On the remaining compact set use (1)
and the positive separation outside any neighbourhood of the minimisers.
Thus a unique minimiser would give the same limiting count density.

For the homogeneous Brownian experiment on a single path and integer
horizons, the uniform errors in (1) also go to zero almost surely.
For each fixed block size use the strong law on the independent blocks,
including each periodic subsequence, in all the preceding averages.
The last bounded-length interval is negligible almost surely by the
second moment bound and Borel–Cantelli. The finite covers and estimates
need only countably many choices, taking tolerances down to zero. The
same pathwise lower bound excludes coarse counts eventually, since
$Z$ stays bounded almost surely. Thus the selected losses per length
also converge almost surely.

### Does perfect CIC take the largest count?

**In Lean, for $c\le1/25$.** No. For $f(x)=1/2+x$ and each $0<c\le1/25$
there is a $\rho>0$ with the following property. With probability
tending to one every fit with at least $(1-\rho)/w$ bins has loss at least
$1/(20nw)$ above hindsight
([`hindsight_leaves`](../lean/CountCurve/Avoid.lean)). Every choice of $k$
whose mean loss matches hindsight then takes fewer than $(1-\rho)/w$ bins
([`match_leaves`](../lean/CountCurve/Avoid.lean)). This holds for the
perfect correction ([`perfect_leaves`](../lean/CountCurve/Avoid.lean), with
$w=(n+1)^{-1/3}/25$ as the example). The proof has two parts.

* **Few bins.** The limiting loss at $kw=1/180$ is at most $0.91$
  ([below](#an-explicit-range)).
* **Many bins.** For every positive nonconstant $C^1$ density, the losses of all fits with $kw$
  close to one are close to $(1+\frac{c^3}{12}\int f'^2)/(nw)$, in probability
  ([`top_loss`](../lean/CountCurve/TopLoss.lean)) and in mean
  ([`top_mean`](../lean/CountCurve/TopMean.lean)). At width
  $1/\lfloor1/w\rfloor$ the largest count forces equal bins, whose loss is
  computed directly ([`even_top`](../lean/CountCurve/Packed.lean)). Since
  the losses settle at one curve for both widths, this gives the value near one.

The rest of this part is not in Lean: the strict local minimum at every
$c$, the exact behaviour as $c\downarrow0$, and the range $1/25<c\le1/12$.

**Paper.** For $f(x)=1/2+x$ the largest count is a **strict local**
minimum of the limiting loss for every fixed $c>0$. But for small
fixed $c$ it loses to counts far below it. An AI agent refereed the
local comparison ([report](../reviews/growing-count-cic-referee.md)). The
[extension through $1/12$](#an-exclusion-through-one-twelfth) has
been refereed by an AI too ([report](../reviews/fixed-count-cic-referee.md)). No human has read these proofs.

With very little spare width, freeing the cuts lets the fit capture
extra noise faster than the number of fitted heights decreases. Far
from the maximum the balance can reverse. If the width floor is very
small, using every available bin spends almost the entire loss on
estimating heights.

Use the assumptions of [the result](#the-result) in section 6. Write
$d_c$ for its loss curve in $nw$ units, $z=kw$ for the fraction of
available bins up to rounding, and $Z_c=\arg\min d_c$. The benchmark
$d_c(1)=1+c^3/12$ is the loss of equal bins at the width floor.
Equal bins with a freely chosen width are a separate benchmark. They
minimise $1/c+c^2/12$ in $n^{2/3}$ units at $c=\sqrt[3]6$.

Only when $1/w$ is an integer does the largest count force all widths
to equal $w$. Even $\hat k w\to1$ would allow a growing number of
missing bins. For a literal finite-sample example take $n=T^3$ and
$w=1/T$ for integer $T\ge2$. With positive probability each unit
of the rescaled grid gets $T^2$ observations. The packed fit then
ties one bin in training score but has strictly positive fixed-cut
optimism, so perfect CIC cannot take it.

#### How far below the largest count?

**Paper.** As $c\downarrow0$, uniformly over $z_c\in Z_c$,
$$
 z_c\sim\frac{c}{(18\log(1/c))^{1/3}},\qquad
 d_c(z_c)\sim\frac{c}{12}(18\log(1/c))^{2/3}.
$$
Thus the optimal fraction and the ratio of the optimal loss to the
packed loss both tend to zero. These are limits of the curves obtained
by first sending $n$ to infinity at fixed $c$.

**Lean** has a weaker form for every positive nonconstant $C^1$ density: $\inf_zd_c(z)/c\to\infty$
([`price_gain`](../lean/NumberPrice/Gain.lean)). The fit at any price is best for its own number of bins, so its loss is at
least that of the best number in the local model ([`best_count`](../lean/BestCount/Main.lean)). Equal bins with $kw\to c$ have a loss
of order $c$, so they win by any factor when $c$ is small ([`even_gain`](../lean/NumberPrice/Gain.lean)).

To see this, take arbitrary $c_j\downarrow0$, $z_j\in Z_{c_j}$.
At each fixed $c_j$ use $w=c_j n^{-1/3}$ and a deterministic feasible
count nearest $z_j/w$. Use fits within one unit of total score,
which suffice in both sections 6 and 7. By (1) and the hindsight
limit, choose $n_j$ increasing so fast that at this count $kw/z_j$,
$nw E L_k/d_{c_j}(z_j)$ and $E L_k/E\min_i L_i$ are all within
$1/j$ of one. Also require $nw/\log n\ge j$.

Along this diagonal [the small-width count curve](fit-then-count.md#statement-and-consequences)
applies with $\Lambda\sim2\log(1/c_j)$ and $v=f$. By the hindsight limit there,
$E L_k/(\Lambda/n)^{2/3}$ tends to the minimum of the small-width loss
curve. The tail bounds (7) therefore keep $k/(n/\Lambda)^{1/3}$ in
a compact subset of $(0,\infty)$.
By (6) there and [uniqueness for the linear density](#explicit-answer-for-the-linear-density),
this rescaled count tends to $(6\max f)^{-1/3}=9^{-1/3}$, and
$E L_k\sim(9\Lambda/n)^{2/3}/12$. Multiplying by $w$ for the count
and $nw$ for the loss gives the two equivalents. The diagonal uses
no uniformity in $c$ of the fixed-width theorem.

#### An explicit range

**Lean** ([`lin_dual`](../lean/CountCurve/LinDual.lean)). For $f(x)=1/2+x$ and
every $0<c\le1/25$,
$$
 d_c(1/180)\le0.91<1\le d_c(1).
$$
In Lean the left side is the number at which the losses of all fits with
$kw$ near $1/180$ settle. No human has read this proof.

The proof uses the block curve directly. On a Brownian path $W$ with
slope $\theta$ give a bin $e=[a,b]$ of length $L\ge1$ the cost
$$
 (1+q)\frac{\theta^2L^3}{12}-(1-q)\frac{(W_b-W_a)^2}{L}+2\theta X_e+p ,
 \qquad X_e=\int_e\Big(\frac{W_a+W_b}2-W_t\Big)\,dt .
$$
The least mean cost of tilings per unit length is concave in $(p,q)$. Its
slope in $q$ at $q=0$ is the loss. So a lower bound at one negative $q$,
here $q=-9/10$, bounds the loss from above
([`Profile.curveAt_chord`](../lean/CountCurve/Chord.lean)). With $K$ such that
every tiling costs at least $-K$ per unit length at $q=-9/10$ and price
$p'/f$, and equal bins of length $L$ as the trial at $q=0$,
$$
 \tfrac9{10}\,d_c(1/L)\le \frac{c^3L^2}{12}-\frac1L+\frac{p'}L+K .
$$
Take $L=180$ and $p'=63$. What is left is $K\le0.279$.

**All cuts at once.** Let $t$ be any point of a bin. The increment over the bin is at
most the largest rises of $W$ on the two sides of $t$ above lines of
slope $d$, plus $dL$. These two suprema are independent with tail
$e^{-2da}$. Charge the cost of the bin to its points, evenly. No mesh of cuts is needed.

* Noise ([`noise_point`](../lean/CountCurve/PointPrice.lean)). For $L\in[h,2h]$ take
  $d=1.927/\sqrt h$. The price $p'/f\ge42$ leaves, per point, an excess with
  mean at most $0.0217/h$. Sum over $h=1,2,4,\dots$ to get $0.0434$.
* Cross term ([`cost_bin`](../lean/CountCurve/PointSum.lean)). With slope $r=1/19$,
  $-2\theta X_e\le|\theta|\int_e A_t\,dt+|\theta|rL^2$, where $A_t$ is the sum of the two
  rises and has mean at most $1/r$. A tenth of the bias pays for
  $|\theta|rL^2$ up to $30r^2L$. This gives $19|\theta|+30/361$ per unit length.

With $\theta=c^{3/2}/\sqrt f$ the average with weight $f$ is at most
$0.0434+19/125+30/361<0.279$.

#### An exclusion through one twelfth

**Computer-assisted.** With the same linear density and assumptions as
[above](#does-perfect-cic-take-the-largest-count),
$$
 0<c\le1/12\quad\Longrightarrow\quad
 d_c(c/6)<0.99<d_c(1).
$$
Thus perfect CIC and hindsight both leave a positive fraction of bins
unused with probability tending to one, for each such fixed $c$.
This compares to equal bins at the **width floor**. Equal bins at
their own best width are a different comparison. An AI
refereed this extension ([report](../reviews/fixed-count-cic-referee.md)). No human has read this proof.

**Proof.** Take $k/T\to z=c/6$. Write $a_n=\sqrt{nw^3}\to a=c^{3/2}$
for the slope in the [path bound](#a-uniform-path-bound). For the
training fit let
$$
 b=\limsup E B/T,\qquad \nu=\limsup E N/T,\qquad
 j=\liminf E\#\{I:|I|\ge16\}/T .
$$
These are finite by (4). By (1), $d_c(z)\le b+\nu$. In $E N/T$ and $E X/T$ we
may replace $U$ by $U^0$ while keeping the selected cuts. Indeed the
uniform coupling error $e$ excluding the bridge is $o_{L^2}(1)$.
Its noise sum divided by $T$ is at most $4e^2 k/T$ and the bridge's
is bounded by $9U^0(T)^2/(4T^2)$. Apply Cauchy–Schwarz and (3) to
the mixed terms. In $X/T$, integration by parts costs at most $2ae$
for the coupling error. The bridge has derivative bounded by
$3|U^0(T)|/(2T)$, so Cauchy–Schwarz against $\sqrt{B/T}$ suffices.
All bounds on the fitted
partition below hold for cuts selected using the entire path.

**Counting large noise increments.** For $h=1,4,16,\ldots$ and
$u>0$ count bins of lengths $\ell\in[h,4h)$ with
$U^0(I)^2/\ell>u$. On a deterministic block where the clock speed is
at most $v$, put $q=\sqrt u/(3\sqrt h)$. Since
$\sqrt{u\ell}\ge q(\ell+2h)$, each counted bin inside the block has
an increment of at least $2hq$ for one of $\pm U^0(t)-qt$.

For each sign start at the block's left end. Mark the first rise of
$2hq$ above the running minimum and restart at that time, continuing
to the end. The number of marks dominates the count for this sign.
Indeed the first mark comes no later than the first qualifying bin's
right endpoint. Repeat using disjoint interiors. Between marks the
height above the running minimum is the process reflected at zero.
Test this height with
$$
 F(y)=\frac{v}{2q^2}\left(e^{2qy/v}-1-2qy/v\right).
$$
Here $F(0)=F'(0)=0$, $F''\ge0$ and $vF''/2-qF'=1$.
Itô's formula therefore bounds the expected number of marks times
$F(2hq)$ by the block length. Reflection costs zero, resetting costs
$F(2hq)$ and the final value is nonnegative. The stochastic integral
has bounded integrand up to the mark. One may first stop after a fixed
number of marks and then use monotone convergence.

For both signs together this gives an expected count per unit length
at most
$$
 \frac1h\,\frac{t}{e^t-1-t},\qquad t=\frac{4u}{9v}.
$$
Divide $[0,T]$ into $M$ equal blocks and use the maximum speed on
each. Fewer than $M$ bins cross block boundaries. First let $T\to\infty$
and then $M\to\infty$ for fixed $h,u$. As $v=f(x)=1/2+x$, the limsup
of the mean count divided by $T$ is bounded by
$$
 \frac1h\int_{1/2}^{3/2}\frac{t}{e^t-1-t}\,dv
 \ \le\ \frac{3}{2h}\frac1{e^s-1-s},\qquad s=8u/27 .
$$
Indeed $1-(1+t)e^{-t}\ge1-(1+s)e^{-s}$ and substitution gives
$\int t e^{-t}\,dv\le(4u/9)e^{-s}/s$ over this range.

Charge 18 per bin below length 16 and 11 per longer bin. Pay the
excess by integrating the last bound from the corresponding charge
to infinity. The single-block estimate with $v=3/2$ dominates the
normalized counts in expectation by an integrable function summed
over all scales, so the limsup passes inside. For $s\ge s_0>0$
use $(e^s-1-s)^{-1}\le e^{-s}/(1-(1+s_0)e^{-s_0})$.
The sum of $1/h$ is $4/3$, with $1/16$ of it on the longer scales.
Consequently
$$
 \nu\le 3c-7j+\frac{15R(18)+R(11)}{16},\qquad
 R(y)=\frac{27/4}{e^{8y/27}-1-8y/27}.
$$
The last fraction is below $0.052$. To see how many cheaper charges
are forced, put $x=c\ell$. Then
$$
 x\le16c+x^3/432+(8-16c)\mathbf1_{\{x\ge16c\}}
$$
by $(x-12)^2(x+24)\ge0$. Sum, divide by $T$ and take a subsequence
realizing $j$. Since $B=a_n^2\sum_I |I|^3/12$, this gives
$$
 c\le 16c^2/6+b/36+(8-16c)j .
$$

**The mixed term.** For $u=5/2$ the
[convex minorant bound (3)](homogeneous-gap.md#the-area-left-after-cancelling-the-noise)
gives
$$
 \limsup E[-2X-(2/u^3)B]/T
 \le 1.329\,u c\int_0^1 f(x)^{2/3}\,dx
 \le 1.329\,u c .
$$
Here is the change to a variable clock. Set
$H(t)=U^0(t)+a_nt^2/(2u^3)$. Integration by parts gives the
expression inside the expectation as $2a_n$ times the integral of
$H$ minus its interpolating chords. Bound this above using the
greatest convex minorant on $[0,T]$ instead of the chords.

At $Tx$, $0<x<1$, subtract the level and deterministic tangent. On
either side represent the noise difference by an independent Brownian
motion with deterministic clock, using the same two motions for
all $n$ at this $x$. The clocks converge locally uniformly to speed
$v=f(x)$. The gap to the minorant at the origin is the supremum of
the downward deviations of chords there. These gaps converge in mean
to the whole-line gap at constant speed $v$. In detail, the absolute
noise on either side at distance $r$ is at most $K(1+r)$, with $K$
having all moments, by the Brownian linear drift bound and the speed
cap. For distances $r\le s$ the downward deviation is at most
$K(1+2r)-a_nrs/(2u^3)$. This gives an integrable envelope independent
of $x,n$ for large $n$. Along any sequence with $s\to\infty$, a
positive deviation requires $r\to0$. Then the near noise vanishes by
continuity and the far noise has weight $r/(r+s)$, giving a vanishing
deviation from above. Compact convergence and dominated convergence
now suffice. Scaling horizontal distance by $u^2 v^{1/3}/c$ multiplies
the unit Brownian gap with parabola $t^2/2$ by $uv^{2/3}/\sqrt c$.
Twice that unit mean is below $1.329$ by the
[Airy integral estimate](homogeneous-gap.md#checking-the-brownian-constant)
and its [rational check](../sim/homogeneous/check-bin-response.py).
The last inequality uses Jensen.

**A trial with low training cost.** Put $L=T/k\to6/c$. In the
Brownian coupling, move each interior cut $iL$ to the minimum of the
standard motion $W$ driving $U^0$ on $[iL-L/4,iL+L/4]$. The new
positions $t_i=iL+\delta_i$ give widths at least $L/2>1$ eventually.
Keep both outer endpoints fixed. Optimality permits this random trial
pathwise. In its training cost discard $-N$ and apply the same coupling
bound to $X$ as before, since the widths stay bounded for fixed $c$.

The interior shifts are independent and symmetric, with variance
$L^2/32$ by the arcsine law. Thus the trial's mean bias per length
tends to $(1+3/16)a^2(6/c)^2/12=57c/16$. Write $v_i=f(iL/T)$.
The Brownian minimum law gives
$E U^0(t_i)=-\sqrt{v_i L/\pi}+o(1)$ uniformly at interior cuts.
Indeed the value at the window's start has mean zero. Freezing
$\sqrt f$ there at $\sqrt{v_i}$ costs $o(1)$ in mean supremum by the
martingale maximal inequality on this bounded window.

In $2X$ the term $-2a_n\int U^0$ has mean zero. An interior cut adds
$$
 a_n E[(2L+\delta_{i+1}-\delta_{i-1})U^0(t_i)] .
$$
The next shift is independent of the value here. For the preceding
shift, only the increment across its window contributes to the
covariance, by independence of disjoint Brownian increments. That
increment has variance $v_{i-1}L/2$. Thus the absolute covariance is
at most $L^{3/2}\sqrt{v_{i-1}}/8$ by Cauchy–Schwarz. The same bound
handles the single terminal covariance, negligible after division by
$T$. Summing gives the following upper bound on the limiting trial
training cost per length, with $V=\int_0^1\sqrt f\ge49/50$.
$$
 c\left(\frac{57}{16}-\sqrt6(2/\sqrt\pi-1/8)V\right)\le6c/5 .
$$
For the bound on $V$ use $\sqrt{1+y}=1+y/2-y^2/(2(1+\sqrt{1+y})^2)$
at $|y|\le1/2$ and integrate.

**Conclusion.** Training optimality for $B-N+2X$ now gives
$$
 b\le6c/5+\nu+(16/125)b+1.329(5/2)c.
$$
For $c\le1/16$ use $j\ge0$. Above $1/16$ use
$7j\ge c-16c^2/6-b/36\ge7c/9-b/36$. In either case
$b+\nu<0.99$.

**Lean, conditional.** [CountRange.count_bound](../lean/HistogramAIC/CountRange.lean)
checks the last implication from the length, noise and training bounds,
including the trial constant and both exponential tails. The same file
checks the pointwise length inequality in `CountRange.long_bin`. The drawup count,
trial construction, Brownian area estimate and sample transfer are
inputs to the argument above.

#### Why removing a small fraction of the bins hurts

**Paper.** For each $c>0$ there is $\eta_c>0$ with
$d_c(z)>d_c(1)$ for $1-\eta_c<z<1$. Here the fraction $z$ is fixed
in the limit in $n$. The result does not compare adjacent integers.

First use the homogeneous curves $\bar s_t,\bar d_t$ of section 6 with slope
$t>0$ and unit noise variance, writing $H_t(P)=H_t(P,0)$.
For $y=1/(1+\epsilon)$ and sufficiently small $\epsilon>0$,
$$
 \bar d_t(y)-\bar d_t(1)\ge A\sqrt\epsilon,\qquad
 \bar s_t(1)-\bar s_t(y)\ge A\sqrt\epsilon
$$
for some $A>0$, uniformly for $t$ in any compact subinterval of
$(0,\infty)$. Indeed take horizon $m(1+\epsilon)$ and $m$ bins.
The [many-cut comparison](knot-tilt.md#many-movable-knots-near-the-largest-count),
equations (1)–(3), bounds both the expected excess $E(N-m)$ of an
exact fit and the expected improvement in training score over equal
bins from below by a constant times $m\sqrt\epsilon$. For the latter,
the maximum of $C$ there dominates the equal-bin trial in expectation,
since replacing $N$ by $m$ preserves its mean on that trial. For loss,
the bias is at least that of equal bins by Jensen. The equal-bin
benchmarks per length differ from their endpoint values by
$O(\epsilon)$. Let $m\to\infty$ and use (1) here.

For uniformity in $t$, the positive margin
$E|t+\sqrt2 Z|-t$ for standard normal $Z$ has positive minimum on the
compact interval. In the linked proof the ramp comparison is independent
of $t$ before multiplication by $2t$. In its remainder bound use the
smallest $t$ in the negative quadratic drift defining $V_j$, bounding
all prefactors by their compact suprema. The strip estimate (6) is
independent of $t$, and the bias and linear errors on the strips have
bounded coefficients there. The trial block sizes in the two cases
of the proof are $n=m$ for bounded $m$ and the $n$ in (3) there otherwise.
Neither they nor the estimates on $h_k$ depend on $t$. Run the
subsequence argument over $(\epsilon_j,m_j,t_j)$. Thus
the same small slack suffices throughout.

For every finite $P$,
$$
 H_t(P)=\min_{0<y\le1}\{\bar s_t(y)+Py\}<\bar s_t(1)+P.
$$
The equality follows from (1) and (5). Indeed (3) and the bias
lower bound $B/T\ge t^2/(12y^2)$ exclude small counts with arbitrarily
high probability by comparison with a nearly packed grid. On the
remaining compact range use (1) and continuity. The strict inequality
follows from the training improvement above. Any minimiser $y$ is
therefore interior, and $P$ supports it since
$H_t(Q)-Qy\le \bar s_t(y)$ for every $Q$, with equality at $P$. In particular
$C_t(P)=\bar d_t(y)$. As $P\to-\infty$ all these minimisers tend to one
uniformly in the compact slope range, since
$|P|(1-y)\le \bar s_t(1)-\bar s_t(y)$ for $P<0$ and (3) bounds $\bar s_t$ below
uniformly. Hence for all sufficiently negative $P$,
$C_t(P)>1+t^2/12$ throughout that range.

Finally integrate with $v=f$, $t=c^{3/2}/\sqrt v$ and $P=p/v$.
The strict training inequality gives $h(p)<s(1)+p$ at every finite
$p$. Thus every supporting $p_z$ tends to $-\infty$ as $z\uparrow1$.
A finite limit point would contradict continuity of $s$ at 1, and
testing $h$ with bins of length two excludes $+\infty$. For $z$ close
enough to one the strict loss inequality now holds at every $x$.
Integrating it against $v$ gives the result.

#### Can the best count approach the endpoint continuously?

**Paper.** In fact
$$
 \frac{d_c(z)-d_c(1)}{1-z}\longrightarrow+\infty\qquad(z\uparrow1)
$$
uniformly for $c$ in compact subintervals of $(0,\infty)$. If the
largest count ever becomes globally optimal at finite $c$, then at
the first such $c$ it ties a **separated interior minimum**.

Write $h_c,s_c$ for the sample curves to display their dependence on
$c$. The functions $s_c(z),d_c(z)$ are jointly continuous for $c>0$,
$0<z\le1$. Indeed, given $(c_j,z_j)\to(c,z)$ choose $n_j\to\infty$
so large that with $w=c_j n_j^{-1/3}$ and the nearest feasible count
to $z_j/w$, the normalised mean scores and losses differ from the
two curves at $(c_j,z_j)$ by less than $1/j$. This is possible by (1)
and continuity at fixed $c_j$. Apply (1) again along that sequence
with limiting parameters $(c,z)$. The same argument with (5) and
the price Lipschitz bound gives joint continuity of $h_c(p)$. Thus
the preceding proof that $p_z\to-\infty$ works along every such
sequence with $z_j\to1$ from below. This gives uniformity on compact
intervals by passing to a converging subsequence of the width constants.

Let $y_t(P)$ be the smallest minimiser of $\bar s_t(y)+Py$ in the
homogeneous model. It is the right derivative of $H_t(P)$.
Indeed the forward secant lies between $y_t(P+u)$ and $y_t(P)$ for
step $u>0$, and any limit point of the former minimisers as $u\downarrow0$
minimises at $P$ by continuity and coercivity at zero. Thus at $p=p_z$
$$
 \int_0^1 y_t(p/v)\,dx=h'_{c,+}(p)\le z .
$$
Here $t=c^{3/2}/\sqrt v$, $v=f(x)$, and the difference quotients
under the integral lie in $[0,1]$. The inequality uses support at $z$.

Given any $K>0$, the homogeneous square-root bound and uniform approach
of $y_t(P)$ to one give
$C_t(P)-1-t^2/12\ge 2K(1-y_t(P))$ for all sufficiently negative $P$
uniformly over the slopes in question. Multiply by $v\ge1/2$ and
integrate at $P=p_z/v$ to obtain $d_c(z)-d_c(1)\ge K(1-z)$.

Finally the set of $c$ with $1\in Z_c$ is relatively closed by
continuity and misses $(0,1/25]$ by [the explicit range](#an-explicit-range). The
computer-assisted bound excludes $(0,1/12]$. If nonempty the set
has a least element.
Approach that point from below and choose any minimisers. They stay
away from one by the uniform bound just proved and away from zero
by Jensen's bound $d_c(z)\ge c^3/(12z^2)$. Any subsequential limit
therefore gives the asserted interior tie. This argument leaves open
whether the set is nonempty or an interval.

#### Slope and mesh check

**Simulation.** At $c=0.4$ substantially fewer bins win. At $c=1$
the maximum beats all 16 prices tried. Near $c=0.5$ refining the
mesh can reverse the comparison. These are Brownian estimates of
the limiting curve at ordinary prices, with the maximum count
included separately. They do not simulate the finite-sample selector.

[Program](../sim/cic/packed.cpp) and [output](../sim/cic/packed.txt).
Keep least width one, slope $a=c^{3/2}$ and price $p$. The rows
labelled `unit` use standard Brownian motion. The `linear` rows below
use noise $\sqrt v W$ with $v=1/2+x$, integrating over $x$ by taking
one uniform draw in each of eight equal subintervals in each of 16
independent batches. This gives the local slope $a/\sqrt v$, price
$p/v$ and loss multiplier $v$ in [the count curve](#the-count-curve).
The same paths serve all prices, slopes and nested meshes.

The table gives mean loss in $nw$ units for horizon 240. The four
mesh columns use step $1/m$ in floor units. The standard error and
mean count per unit length refer to $m=256$. The last column gives
the theoretical packed loss.

| $c$ | $p$ | $m=4$ | $16$ | $64$ | $256$ | SE | Count/length | $1+c^3/12$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0.4 | 9 | 0.777 | 0.812 | 0.839 | 0.855 | 0.008 | 0.1086 | 1.005 |
| 0.45 | 9 | 0.875 | 0.905 | 0.936 | 0.952 | 0.006 | 0.1205 | 1.008 |
| 0.475 | 9 | 0.917 | 0.946 | 0.976 | 0.993 | 0.007 | 0.1267 | 1.009 |
| 0.5 | 9 | 0.963 | 0.990 | 1.024 | 1.042 | 0.007 | 0.1319 | 1.010 |
| 0.5 | 8 | 0.922 | 0.971 | 1.017 | 1.048 | 0.009 | 0.1419 | 1.010 |
| 1 | 5 | 1.531 | 1.576 | 1.645 | 1.691 | 0.010 | 0.3167 | 1.083 |
| 1 | -80 | 1.117 | 1.217 | 1.331 | 1.407 | 0.011 | 0.9966 | 1.083 |

At $c=0.5$, $p=8$, the squared bias changes from 0.775 to 0.761 between
the coarsest and finest meshes, while fitted noise almost doubles
from 0.147 to 0.286. Even the two finest meshes give different
estimates. On the mesh $1/64$, increasing the horizon from 240 to
960 changes the loss at $(c,p)=(0.4,9)$ from 0.839 to 0.829 and
at $(0.5,8)$ from 1.017 to 1.006. The output also gives differences
from the packed fit on the same paths. Standard errors across batches
omit mesh and horizon bias and are pointwise in the price.

The program minimises the training score on each grid by dynamic
programming. It discards long bins only after checking on that path
that splitting them gains more than the largest price. It checks
scores, counts and both loss terms against exhaustive enumeration
on 80 small grids and tests the rescaling of prices. The build and
run commands are at the top of the source.

**Conjecture.** For the linear density the set of $c$ for which the
maximum is globally best is a half-line containing 1. These runs
leave the location of any transition for real cuts open.

### Larger minimum widths

**Paper** for the limits. The ratio is in Lean, see [the result](#the-result). Still assume $f>0$ nonconstant and $C^1$. If $w\to0$
and $n^{1/3}w\to\infty$, the same three losses divided by $w^2$
converge to $\int_0^1 f'(x)^2\,dx/12$ (in $L^1$ for the random
losses). Use the same accuracy requirement or, more generally,
a common deterministic $o(w^2)$ shortfall. Indeed let
$\lambda=\sqrt{nw^3}\to\infty$. Divide total costs by $T\lambda^2$
and use signal $g/\lambda$ and noise $U/\lambda$. The Lipschitz
bound is now uniform and (3)–(4) still give the approximation lower
bound and an affordable benchmark. Both on the equal-bin trials
and on the fitted partitions the absolute gap in these units is
bounded by $C(1+Z)(T/k)/\lambda$ by the same refinement estimate.
After centring it meets the hypotheses of the full-range bound.

For the common loss constant, refine any partition to widths in
$[w,2w]$ in the original coordinates. Its projection error can only
decrease. On each refined interval of length $\ell$ the error is
$f'(x_I)^2\ell^3/12+o(\ell^3)$ uniformly for $x_I\in I$.
Since $\ell^3\ge w^2\ell$, this gives the claimed lower bound.
Equal bins at the maximum count attain the bound asymptotically.
Their noise and training gap vanish in the stated units, as does
the fitted gap at that count. Training optimality transfers the
upper bound to the fit. This proves the claim without locating
the optimal counts.

By subsequences the ratio of expected perfect CIC and hindsight
losses tends to one whenever $w\to0$ and $\liminf n^{1/3}w>0$, with
the original $o(1/(nw))$ tolerance. Every subsequence has a further
one with a positive finite or infinite scaled width limit.

### The flat exception

**Paper.** For uniform data and $n^{1/3}w\to c\in(0,\infty)$,
hindsight has zero loss by taking one bin, so there is no risk ratio.
Perfect CIC still has $nw\,E L_{\hat k}\to0$. This conclusion is at
a coarser scale than the $1/n$ comparison with a fixed positive width
floor in section 2.

Indeed $D=N=-S$. The proof of (1) away from zero still applies, since
it never uses $b_0$ there. For $k\le\delta T$ group the bins by
length in $[h,2h)$, $h=1,2,4,\ldots\le T$. If a bin starts in
$[jh,(j+1)h)$, its contribution to $N$ is at most
$$
 Y_{hj}=h^{-1}\operatorname{osc}_{[jh,(j+3)h]\cap[0,T]}(U)^2 .
$$
These variables have uniformly bounded second moments by the same
coupling and Brownian scaling. The bridge increment divided by
$\sqrt h$ has bounded fourth moment since $h\le T$. At most one
bin in the group starts in each such cell, and at most $\delta T$
cells are used. Hence, simultaneously for these partitions, the
contribution per $T$ is at most
$T^{-1}(\delta T\sum_jY_{hj}^2)^{1/2}$, of expectation
$O(\sqrt{\delta/h})$. Summing the geometric series gives
$E\sup_{k\le\delta T}D_k/T=O(\sqrt\delta)$. Thus the expected
supremum of the centred gap tends to zero over all counts by first
using (1), then sending $\delta$ down to zero. Apply the restricted
family bound above to the entire family.

### A finite-sample check

**Simulation.** [Program](../sim/cic/full_range.cpp) and
[output](../sim/cic/full_range.txt) for $f(x)=1/2+x$, $n=T^3$ and
$w=1/T$. This diagnostic uses cuts on a mesh $w/4$, with **all**
counts $1,\ldots,T$. Each of 12 batches estimates the expected gaps
from 1,024 training experiments and evaluates the resulting penalties
in 512 independent experiments. The penalties therefore include Monte Carlo
error. All losses and gaps in the table are multiplied
by $n^{2/3}$. The mesh matters. In the [local model](../sim/cic/packed.txt)
with unit variance, slope 1, least width 1 and price 0 the loss is
1.55, 1.76, 1.93 and 2.18 on meshes of 1/4, 1/8, 1/16 and 1/64.
See the [mesh check](#slope-and-mesh-check) for the linear density.

| $n$ | $T$ | Calibrated CIC | Hindsight | Mean regret (batch SE) | Same count |
|---:|---:|---:|---:|---:|---:|
| 512 | 8 | 1.124 | 0.743 | 0.381 (0.004) | 15% |
| 4,096 | 16 | 1.155 | 0.902 | 0.252 (0.005) | 24% |
| 32,768 | 32 | 1.135 | 1.004 | 0.131 (0.003) | 48% |
| 262,144 | 64 | 1.099 | 1.054 | 0.046 (0.001) | 78% |
| 884,736 | 96 | 1.091 | 1.067 | 0.024 (0.001) | 88% |

The program draws multinomial cell counts. Dynamic programming fits
each count using only training scores, carrying the loss along the
winning partition. The common score of $f$ is replaced by its
conditional expectation given the cells to reduce calibration noise.
The code checks 100 small instances by enumeration and compares the
mean gap at $k=T$ against the exact $2(1-\sum_j p_j^2)$ in scaled units,
where $p_j$ are the unit-grid probabilities. The standard errors omit
bias from the cut mesh and finite calibration size. Run from the root
with `g++ -O3 -std=c++17 oracle/sim/cic/full_range.cpp -o /tmp/full-cic`
and `/tmp/full-cic`.

### Open problems

* **Conjecture.** When $kw\to0$, can one estimate the leading
  optimism itself? The [weighted bound](one-sample-cic.md#what-is-estimated) controls
  selection but loses precision in that range.
  In particular ask how far the fixed-count factor four survives
  as $k\to\infty$, $k^3/n\to0$. The common factor $1/k$ in the linear
  example cancels from the argmax, but long collective movements can
  be cheap, so a scale comparison alone cannot settle this.

### Next Lean steps

For fixed count, the factor four and the near tie between the fixed midpoint and the fitted cut
are in Lean (section 2). Prescribed masses are on paper. For growing
counts the ratio and the limits of the losses are done ([the count curve](#the-count-curve)).

## 7. Perfect CIC below the cube-root width

**Paper.** For the iid least-squares fits of
[Fit then count, section 5](fit-then-count.md#5-the-least-squares-count-curve-in-mean)
perfect CIC matches hindsight over **all** feasible counts. In particular,
allow continuous positive nonconstant $f$ that is piecewise $C^1$ up to the
ends of finitely many pieces, real cuts, empirical heights, a common
one-unit total fit tolerance, and
$$
 w=o(n^{-1/3}),\qquad \log^+(1/(nw))=o(\log n).
$$
Use the exact expected optimism at each $n,k$ as in section 6.
Then
$$
 \frac{E L_{\hat k}}{E\min_k L_k}\to1,\qquad
 \frac{\min_k E L_k}{E\min_k L_k}\to1 .
 \tag{9}
$$
The width condition alone $w=o(n^{-1/3})$ does **not** imply (9).
The close-pair example below gives a counterexample even for $f(x)=1/2+x$.

More precisely, use the scale $h$, count unit $d$, cost unit $T$
and curve $r$ of the linked proof. Along each subsequence with
$nw/\log(n^{-1/3}/w)$ converging in $[0,\infty]$,
$$
 L_{\hat k}/h^2,\quad \min_k L_k/h^2
 \ \longrightarrow\ r_*=\min_{z>0}r(z)>0\quad\text{in }L^1.
$$
Both selected counts, divided by $d$, approach the minimiser set in
probability. For $nw/\log n\to\infty$ the common leading loss is
$r_*[2\log(n^{-1/3}/w)/n]^{2/3}$. Matching hindsight still costs
the logarithmic factor. At $w=1/n$ the common leading loss is
$$
 \frac{\int_0^1 |f'|^{2/3}}{2\sqrt[3]6}
 \left[\frac1n\left(\frac{(2/3)\log n}{\log\log n}\right)^2\right]^{2/3}.
$$
This closed form is slow to become accurate. With $\psi(t_1)=(2/3)\log n$
the form $\int_0^1|f'|^{2/3}(t_1^2/n)^{2/3}/(2\sqrt[3]6)$ is larger by a factor
of 2.2 at $n=10^3$ and 2.4 at $10^6$.
In this last case both counts divided by $d$ converge to
$6^{-1/3}\int |f'|^{2/3}$. These results concern ordinary least
squares. They leave the separate likelihood question in
[Fit then count, section 4](fit-then-count.md#4-the-rmg-penalty-with-an-imposed-width-of-1n-is-a-separate-question)
open.

**Lean.** [`perfect_dense`](../lean/ScanCount/Main.lean) proves the first limit in (9) for positive nonconstant
$f\in C^1[0,1]$ when $w\to0$ and $nw/\log n\to\infty$. The training scores may be within any $\tau$ of the best with $n^{2/3}\tau\to0$ and
$nw\tau\to0$. This includes $w$ of order $n^{-1/3}$ and above, and sequences that move between the ranges.
[`equal_dense`](../lean/ScanCount/Main.lean) gives the order $[\log(n^{-1/3}/w)/n]^{2/3}$ of the hindsight loss when
$n^{1/3}w\to0$. An [example](../lean/ScanCount/Example.lean) has $f=\frac12+x$ and $w=(n+1)^{-1/2}$.
Not in Lean: the constant $r_*$, the limits of the counts, jumps of $f'$ at these widths, and widths up to a constant times $\log n/n$.

### How the Lean proof differs above logarithmic counts

This is for $n^{1/3}w\to0$ and $nw/\log n\to\infty$. Put $\Lambda=2\log(n^{-1/3}/w)$ and $d=(n/\Lambda)^{1/3}$.

* **One inequality for all partitions.** For every price $p$ from $\frac12\max f$ to any fixed bound and every weight $0\le q\le8$, $q$ times the squared bias, minus the squared error,
  plus $p$ per bin is at least $q^{1/3}$ times a limit curve at $p$ ([`Reg.facts`](../lean/ScanCount/Facts.lean)). Trial partitions reach the curve ([`Reg.trial`](../lean/ScanCount/Trial.lean)).
* **The loss comes from the score.** Using $q=1\pm\theta$ shows that the squared bias is a third of the curve. So score and loss are
  functions of $k/d$ up to small errors, for $k$ between two multiples of $d$ ([`Reg.moderate`](../lean/ScanCount/Moderate.lean)). No limit process is needed.
* **Many bins.** For $k\ge d$ bins, the amount by which the fit improves on its mean score has a fourth moment of order at most $(k\log n/n^2)^2$ ([`Reg.center_fourth`](../lean/ScanCount/Fourth.lean)). Summed over
  all $k$ this is small enough. It replaces (11). For $kw$ near one, where few partitions are left, equal bins bound the mean score ([`Reg.even_low`](../lean/ScanCount/EvenLow.lean)).
* **All widths together.** Every subsequence has one on which $n^{1/3}w$ tends to zero, to a positive number or to infinity. The last two are in
  [section 6](#how-the-lean-proof-of-the-ratio-differs).

### Why expected optimism is enough

Use total costs $S_k=n[R_n(\hat g_k)-R_n(f)]$, $D_k=nL_k$,
and $\rho_k=E D_k/T$. Subtracting the same $R_n(f)$ throughout
does not affect selection. The corrected criterion in $T$ units is
$$
 C_k=\{S_k+E(D_k-S_k)\}/T=\rho_k+(S_k-E S_k)/T.
 \tag{10}
$$
Thus we need concentration of the **optimised training value** on
the full range. The realised loss only needs to concentrate where
$\rho_k$ is bounded. Here is the quantitative selection step.

**Lean.** [SmallWidth.centered, localize and mean_upper](../lean/HistogramAIC/SmallWidth.lean)
give (10) and the following bound for integrable scores and losses
in common units. Write $D'_k=D_k/T$, and take a deterministic
competitor $j$ with $\rho_j\le A$, $A\ge0$. Suppose $0\le\delta\le1/3$,
and on a good event
$$
 |C_k-\rho_k|\le\delta(1+\rho_k)\quad\text{for all } k,\qquad
 D'_k\le\rho_k+U\quad\text{whenever }\rho_k\le 2A+1 .
$$
On its complement take $V\ge D'_{\hat k}$, with $U,V$ nonnegative
integrable random variables. On the good event, comparison to $j$
gives $\rho_{\hat k}\le2A+1$, then
$$
 E D'_{\hat k}\le \rho_j+(3A+3)\delta+E U+E V .
$$
Only the mean-risk localisation is restricted to the good event.

### Concentration over every feasible count

**Paper.** Write $m=nw$, $R_k^0=n/k^2+k$ and
$M=(1+1/m)\log^2 n=n^{o(1)}$. We show that for any fixed large
$A_0$, outside an event of probability $O(n^{-A_0})$,
$$
 |S_k-E S_k|\le C_{A_0}\big(1+M\sqrt{R_k^0\log n}\big)
       \qquad(1\le k\le\lfloor 1/w\rfloor).
 \tag{11}
$$
The large common fluctuation in the uncentred training score is
why (11) uses the reference $R_n(f)$.

For two independent samples, with failure probability $O(n^{-A_0})$
the counts of either sample on every interval of length $L$ obey
$$
 |N_I-nP(I)|\le C_{A_0}(\sqrt{nL\log n}+\log n).
$$
Use Bernstein on a grid of step $n^{-4}$ and sandwich. This bounds
the total noise $N$ from the linked proof by $C M k$, and $Z$ in
its cross-term bound (8) by $C\log n$. Comparing to equal bins and
absorbing half the approximation error as there gives, simultaneously,
$$
 D_k\le C M R_k^0 .
$$
Here $R_k^0\ge n^{1/3}$ and the one-unit tolerance is harmless.
For $g$ fitted to either sample, the sum of $(g-f)^2$ over **both**
samples is at most $C M D_k+C M n w^2\le C M^2 R_k^0$.
Indeed split each bin into lengths in $[w,2w]$. On each piece
the supremum of $(g-f)^2$ is at most twice its spatial average
plus $Cw^2$ by Lipschitz continuity of $f$, and the pooled count
is at most $C M$ times $n$ times its length.

Pair the two samples coordinatewise and randomly exchange the two
entries in each pair using independent uniform signs. Freeze the
pairs. For each sign vector where both resulting samples satisfy the
count bound, keep the fitted histogram $g$ of the first sample at
count $k$. As a function of **variable** signs, the negative training
cost of this fixed $g$ relative to truth is affine,
$$
 -n\|g-f\|_2^2+2\sum_{i=1}^n[(g-f)(X_i)-P(g-f)] .
$$
Its Euclidean Lipschitz constant is at most $C M\sqrt{R_k^0}$, by
the pooled bound on the sum of squared differences within pairs.
Take the maximum of these affine functions, zero if the list is
empty. This is convex and has the same Lipschitz bound. At each good
sign vector its value lies between $-S_k$ and $-S_k+1$. Indeed it
includes the chosen fit, and every other fixed histogram is beaten
by refitting its heights on the current sample, then up to one unit
by optimising its cuts. This argument allows any measurable ties.

Use Talagrand's convex distance inequality on the uniform sign cube
(*Concentration of measure and isoperimetric inequalities in product
spaces*, 1995). A convex $L$-Lipschitz function has probability at
most $4\exp[-t^2/(16L^2)]$ of deviating from a median by more than
$t$. Apply it to the signs and their negatives about the **same**
conditional median, then sum over at most $n^{1+o(1)}$ counts.
Unfreeze the pairs and discard bad samples. The two swapped samples
are independent unconditionally. Their $S_k$ values therefore differ
by at most the right side of (11) with the claimed probability.
To centre, condition on the first sample and use Markov's inequality
on the conditional failure probability, starting with exponent
$2A_0+10$. All costs are bounded by $O(n/w+n)=O(n^3)$ everywhere
since $\sum\hat p_I^2\le1$. Taking conditional expectations over the
second sample proves (11).

It remains to relate this bound to the means. For every $k$,
$E D_k\ge c n/k^2$ on a sloping subinterval by the projection bound.
For the equal-bin trial the expected noise is
$k(1-\sum_I P(I)^2)\ge k-\max f$, and $E X=0$. Thus
$E S_k\le Cn/k^2-k+C$. Since $-S_k\le D_k+C n^{1/3} Z$ by (8) of
the linked proof with $E Z=O(1)$, we have
$$
 R_k^0\le C(T+E D_k).
$$
As $M=n^{o(1)}$ and $R_k^0\ge n^{1/3}$, (11) gives the first good
event bound with deterministic $\delta=o(1)$.

Choose $j/d$ approaching a minimiser of $r$ and take $A>r_*+1$.
The [two count tails and compact convergence](fit-then-count.md#statement-and-consequences)
put every $\rho_k\le2A+1$ in one fixed compact range of $k/d$.
There the maximum of $|D'_k-\rho_k|$ tends to zero in mean. Use
this maximum as $U$ and the crude polynomial loss bound on the bad
event as $V$, zero elsewhere. The Lean inequality proves the desired
upper bound in mean. Hindsight gives the lower bound on every sample.
Consequently the nonnegative regret in these units goes to zero in
mean and the $L^1$ hindsight limit transfers to CIC. Continuity and
compact separation give the count assertion, using (7) of the linked
proof for hindsight. The subsequence principle gives (9) without
assuming convergence of the width ratio.

The limiting optimism on compact positive count ranges follows as
well. In per-observation units it is
$$
 O_n(k,w)=h^2[2p_z z-4H(p_z)/3+o(1)],\qquad z=k/d ,
$$
uniformly there by (6) of the linked proof. Extrapolation to the
largest counts is unnecessary for (9). The proof used the exact
mean at those counts.

### Explicit answer for the linear density

**Paper.** Let $f(x)=1/2+x$. Put $F=3/2$ and use the count
threshold $t_F$ from [the scan scale](fit-then-count.md#5-the-least-squares-count-curve-in-mean).
Over the whole positive range of widths in this section, put
$$
 A_n=t_F^2/(nw),\qquad k_n=(n/(6A_n))^{1/3}.
$$
Then $\hat k/k_n\to1$ and $k^\circ/k_n\to1$ in probability, and
the two expected losses are both asymptotic to $1/(12k_n^2)$.
For $w=n^{-1/2}$ this gives
$$
 k_n\sim(n/(3\log n))^{1/3},\qquad
 E L_{\hat k}\sim\frac1{12}(3\log n/n)^{2/3}.
$$
At any deterministic count asymptotic to $k_n$ the exact optimism
is $o(h^2)$. The correction matters for comparisons with higher
counts even though its leading term at the optimum vanishes.

To prove this, use the notation of the count curve (5) in the
linked proof. Its noise profile satisfies $v(x)/V\ge f(x)/F$.
Indeed $\psi(s)/s^2$ decreases for $s>0$ by the integral remainder
$\int_0^1(1-u)/(1+us)\,du$. Hence $t_y^2/y$ decreases in $y$,
as seen by taking $s=t_y/(my)$, which decreases with $y$.

For an interior supporting price $p$, write $u,y'$ for the long
and short count densities from the proof of (10) in that note.
Substitution into (5) gives
$r(z)=\int(a/u^2+v y')$ since $t_p^* u=2a/u^2$ and
$p(u+y')-v y'=t_p^* u$. Write $\kappa=6^{-1/3}/2$.
At $p=V$ the smallest supported count $z_*=(6V)^{-1/3}$ uses
$y'=0$, so $r(z_*)=s(z_*)=\kappa V^{2/3}$. Larger counts tied at
this price strictly increase loss. At $p>V$ the loss is
$\kappa p^{2/3}$.

For $V/2<p<V$, write $x_0=p/V$. Where $v>p$ the integrand in
units of $\kappa$ is
$$
 (2p-v)^{2/3}+2v(2p-v)^{-1/3}\ge3p^{2/3}.
$$
Elsewhere it is at least $p^{2/3}$. The first region contains
$\{f>Fx_0\}$, of length $3(1-x_0)/2$. Thus
$$
 r(z)/r(z_*)\ge x_0^{2/3}(4-3x_0)
 \ge x_0(4-3x_0)=1+(3x_0-1)(1-x_0)>1 .
$$
The strict margin persists down to $x_0=1/2$. At the endpoint
price use continuity followed by the increasing linear ray in (5)
if there is a finite endpoint count. This proves uniqueness.
Finally $A_n/\Lambda\to V$ on every profile subsequence. Apply
the count and optimism limits and then the subsequence principle.

**Lean.** [SmallWidth.active_lower and SmallWidth.price_gap](../lean/HistogramAIC/SmallWidth.lean)
prove the two scalar inequalities for the region $v>p$ and for
the total risk given the stated lower bound on its length.

### A width where perfect CIC fails

**Paper.** Let $f(x)=1/2+x$ and $w=1/(100 n^2)$. Keep the same
one-unit total fit tolerance at every count. Then for **every** $n\ge200$,
$$
 E[L_{\hat k}-\min_k L_k]\ \ge\ 3/2,\qquad
 \frac{E L_{\hat k}}{E\min_k L_k}\ \ge\ 19 .
 \tag{12}
$$
Here even consistency fails. The counterexample uses all counts,
with just **one** competitor needed to force the mistake.

Work per observation without subtracting the common reference.
Put $F=\max f=3/2$ and
$Q_k=\int\hat g_k^2=\sum_I N_I^2/(n^2|I|)$. Training cost is $-Q_k$,
so
$$
 -2F\le O_n(k,w)=2E[Q_k-P\hat g_k]\le2 E Q_k,\qquad
 L_k\ge Q_k-2F.
$$
One bin always has loss $1/12$. We first show $E Q_3<125$ for this range of $n$.

For an arbitrary middle interval the largest contribution from
exactly one point is at most $100$. For $j\ge2$ the probability
that some interval containing $j$ points contributes more than $x$
is at most
$$
 n\binom{n-1}{j-1}\left(\frac{Fj^2}{n^2 x}\right)^{j-1}.
$$
Choose the leftmost observation, then place the others within
$j^2/(n^2x)$ to its right. For $j=2$ this is at most $4F/x$ and
the contribution never exceeds $400$. For $j\ge3$ the bound is at
most $n(3eFj/(2nx))^{j-1}$. Its integral over $x\ge100$, summed over
$3\le j\le n$, is bounded by
$$
 \frac{100}{n}\sum_{j\ge3}\frac{j^2}{j-2}(1/10)^{j-1}
 \le \frac{300}{n}\sum_{j\ge3}j(1/10)^{j-1}<\frac{11}n .
$$
Here $n(j/n)^{j-1}\le j^2/n$ and $3eF/200<1/10$. Thus the expected
middle maximum is at most $100+4F\log4+11/n$.

For an interval anchored at either endpoint there is no search
over the first point. The corresponding bound for $j\ge1$ is
$(eFj/(nx))^j$. Integrate above $2eF$, stopping at $100$ for
$j=1$. That term contributes at most $eF\log(100/(2eF))/n<13/n$.
The other terms sum to at most
$$
 \frac{2eF}{n^2}\sum_{j\ge2}\frac{j^2}{j-1}2^{-j}
 \le \frac{4eF}{n^2}\sum_{j\ge2}j2^{-j}<\frac{25}{n^2}.
$$
Adding the two endpoint maxima gives, using $e<2.72$ and $\log4<1.4$,
$$
 E Q_3\le100+4F\log4+4eF+11/n+2(13/n+25/n^2)<125 .
$$

Now let $E_n$ be the event that two observations in $[2w,1-2w]$
are less than $w$ apart. Its probability is at least $107/10000$.
Write $\lambda=\int f^2/100=13/1200$. The expected number of such
unordered pairs is at most $\lambda$ and at least
$(1-1/n)(\lambda-14w/100)$. Indeed for the upper bound integrate
the linear density over the whole symmetric window about the first
observation. For the lower bound restrict that observation to
$[3w,1-3w]$, losing at most $6w F^2$ from $\int f^2$.
The sum of two-event intersections over disjoint pairs of pairs
is at most $\lambda^2/2$ by independence. Overlapping pairs contribute
at most $3\binom n3(2wF)^2\le45/(100000n)$ by conditioning on the
shared observation. Bonferroni therefore gives
$$
 \Pr(E_n)\ge(1-1/n)(\lambda-14w/100)-\lambda^2/2
             -45/(100000n)>107/10000 .
$$

On $E_n$ a middle bin of width $w$ can capture both observations
and yield $400$. Hence $Q_3\ge400-1/n\ge399$. Its correction is at
most $250$, while every correction is at least $-3$. Comparing with
three bins forces $Q_{\hat k}\ge399-250-3$ and $L_{\hat k}\ge143$.
Outside this event regret is nonnegative. This proves (12) by
multiplication and the one-bin upper bound on hindsight.

**Lean.** [perfect_fails](../lean/ClosePair/Main.lean) proves the failure for every $n\ge200$, every
$0<w\le1/(1000n^2)$ and any tolerance up to $1/n$: then $EL_{\hat k}\ge5/3$ and $E\min_kL_k\le1/12$.
[exists_perfect](../lean/ClosePair/Main.lean) shows that such fits and such a rule exist. The width
$1/(100n^2)$ in (12) and its constants remain **Paper**. The Lean proof avoids the scan over all
$j$. With $A=1/(n^2w)$ it bounds a middle bin in three cases.

* One observation contributes at most $A$. Two contribute at most $4A$, and more than $A$ only if they are within $4w$.
* A bin of width $\ell\le1/n$ with three or more observations contributes at most $\frac3{2n^2}\sum|X_i-X_j|^{-1/2}|X_i-X_m|^{-1/2}$,
  summed over distinct triples with both distances at most $1/n$. The mean of this is at most 54. End bins are treated in the same way.
* A bin wider than $1/n$ is bounded by the Dvoretzky-Kiefer-Wolfowitz inequality.

This gives $EQ_3\le A+101+\frac67\sqrt A$ ([bound_mean](../lean/ClosePair/Mean.lean)). The pair probability uses the same Bonferroni
bound, with every intersection of two different pairs bounded by $(3w)^2$ ([pair_prob](../lean/ClosePair/Pair.lean)).
For the constants of (12), [SmallWidth.pair_inputs, rare_gain and pair_regret](../lean/HistogramAIC/SmallWidth.lean)
check the arithmetic and the selection step, given the paper bounds on the scan and the pair probability.

## 8. The threshold for perfect CIC

**Paper.** The threshold is **$n^2w\to\infty$**. Take iid observations
from a continuous positive nonconstant density on $[0,1]$, piecewise
$C^1$ up to the ends of finitely many pieces. Let $0<w=o(n^{-1/3})$.
At every $1\le k\le\lfloor1/w\rfloor$ fit ordinary least squares
with empirical heights and arbitrary real cuts at least $w$ apart,
including the two end widths. Allow any measurable choices within
one unit of the optimal total score. Use perfect CIC, adding
$E[R(\hat g_k)-R_n(\hat g_k)]$ to the per-observation training
contrast. Write $L_k=\int(\hat g_k-f)^2$. Then
$$
 \boxed{\quad
 \frac{E L_{\hat k}}{E\min_k L_k}\longrightarrow1
   \quad\Longleftrightarrow\quad n^2 w\longrightarrow\infty .
 \quad}
 \tag{13}
$$
The denominator is positive for each $n$ by projection error on
a sloping interval. The proof uses the sample count curves in
[Fit then count, sections 5–6](fit-then-count.md#5-the-least-squares-count-curve-in-mean).

In particular **every** fixed $1<\beta<2$ works for $w=c n^{-\beta}$,
$c>0$. Failure starts at $\beta=2$, including $w=1/n^2$.
The constant in the loss changes several times before selection
fails. For example for $7/5<\beta<2$, set $d=(n^2 w)^{1/3}$,
$J_0=\int |f'|^{2/3}$. Both selectors satisfy
$$
 \frac{k}{d}\to\frac{J_0}{\sqrt[3]{24}}\quad\text{in probability},
 \qquad
 E L_k\sim\frac{24^{2/3}J_0}{12d^2}.
$$
For $f(x)=1/2+x$ take $J_0=1$. At $\beta=7/5$ the three-point
clusters first contribute on this scale as $\beta$ decreases.
See [which clusters matter](fit-then-count.md#which-clusters-matter)
for all the transitions and [the local optimisation](fit-then-count.md#the-local-optimisation)
for the exceptional constants.

**Lean.** [`perfect_short`](../lean/ShortBins/Main.lean) proves the sufficient half, with the
constant, for positive nonuniform $f\in H^1[0,1]$ when $n^\kappa\le n^2w\le n^{3/5-\kappa}$ for some $\kappa>0$.
This is $7/5<\beta<2$ in the power law above. The tolerance of the training score may be any
$o((n^2w)^{-2/3})$. The number $k/d$ of bins that is chosen is not in the Lean statement.

### How the Lean proof differs at short widths

It uses no scan and no limit process.

* **One short bin or two.** On a calm sample a short bin adds at most about $4/(n^2w)$ to the squared error,
  and so do two neighbours together ([`noise_le`](../lean/ShortBins/Ceiling.lean)). Triples of
  observations are charged separately. Their mean is small because $w\ll n^{-7/5}$.
* **Lower bounds** put narrow bins on close pairs near the points of a good mesh ([`trial`](../lean/ShortBins/Trial.lean)).
* **All $k$ at once.** The Efron–Stein inequality bounds the variance of each best score
  ([`gain_var`](../lean/ShortBins/Spread.lean)). The counts are then grouped by the level of their mean score.
  No eighth moment is needed.
* **More than $1/(2w)$ bins.** A sum over all pairs of observations bounds every score ([`Chain.gain_top`](../lean/ShortBins/Top.lean)).

### Sufficiency even for a slowly growing number of bins

If $n^2w\to\infty$, every subsequence has a further subsequence
on which $\log^+(1/(nw))/\log n$ converges. When its limit is zero
apply section 7. Otherwise use
[the sparse sample theorem](fit-then-count.md#6-sparse-counts-and-exceptional-clusters),
passing to a further subsequence with the indicated cluster limits.
The two expected losses share a positive leading constant on each
such subsequence. That constant can vary, but it cancels in the
ratio. The rest of this argument treats the sparse case.

Use $m=nw$, $d=(nm)^{1/3}$, $\Lambda=1/m$, $T=d/m$.
Use total training cost relative to truth $S_k$ and total loss
$D_k=nL_k$. Denote
$$
 Q_k^0=d^3/k^2+\min(k,n),\qquad
 \rho_k=E D_k/T,\qquad e_k=(S_k-E S_k)/T.
$$
Perfect CIC minimises $\rho_k+e_k$ by (10). The sparse theorem
gives $\rho_k\asymp Q_k^0/d$ uniformly, and
$D_k/T\le C\rho_k$ simultaneously outside an event of probability
$O(n^{-B_0})$ for any fixed large $B_0$. We will use the additional
bound
$$
 E |e_k|^8 \le C (Q_k^0)^4/d^8 .
 \tag{14}
$$
The eighth moment lets us sum errors over the counts even when
$d$ is smaller than $\log n$.

To prove (14) repeat the sign exchange proof of (11), keeping
the dependence on $m$. In both samples the sparse counting bound
gives $N_I\le C|I|/w$ for every allowed bin on the good event.
For a fit $g$ to either sample, with $D_k$ its total loss, summing
over both samples gives
$$
 \sum_{\rm pooled}(g-f)^2
 \le (C/m)(D_k+nw^2)\le C Q_k^0/m^2 .
$$
Indeed subdivide each bin into pieces of length $[w,2w]$ as in
section 7, then use (15) of the linked proof. Thus at each fixed
$k$ the convex maximum of the affine training rewards on the
sign cube has Lipschitz constant at most $C\sqrt{Q_k^0}/m$.
Integrating the two median tails for opposite signs, and using
the one-unit tolerance on good samples, gives
$E|S_k-S'_k|^8\le C(Q_k^0)^4/m^8$ for independent copies.
On bad samples use the polynomial bound $O(n/w+n)=O(n^3)$ for
the costs, taking $B_0>30$. Conditional Jensen and $T=d/m$
give (14). There is no union bound cost in this step.

**Lean.** [Clusters.selective_bound](../lean/HistogramAIC/Clusters.lean)
is a pathwise comparison. Let $a$ minimise $\rho_i+e_i$, and
take a competitor $j$ with $0\le\rho_j\le L$. On $\rho_i\le 2L$
assume $D'_i\le\rho_i+U$ and $|e_i|\le Y$. Elsewhere assume
$D'_i\le C\rho_i+W$, with $C,U,Y,W$ nonnegative. Then
$$
 D'_a\le\rho_j+U+2Y+W+
 C4^8\sum_{\rho_i>2L}\frac{e_i^8+e_j^8}{\rho_i^7}.
 \tag{15}
$$
Indeed if $a$ has high mean risk, one of $|e_a|,|e_j|$ must
be at least $\rho_a/4$.

**Lean.** [Clusters.count_sum, eighth_tail and selected_mean](../lean/HistogramAIC/Clusters.lean)
also integrate this comparison. Assume the selected loss, errors
$U,Y,W$ and the indicated eighth powers are integrable, and the
pathwise hypotheses hold almost surely. Let $I$ be the high-risk
counts, contained in $\{1,\ldots,n^2\}$. If for $i\in I$
$$
 d\rho_i\ge c\min(i,n),\qquad
 4^8 E(e_i^8+e_j^8)\le K\rho_i^4/d^4,\qquad c,d>0,\quad K\ge0,
$$
then
$$
 E D'_a\le \rho_j+E U+2E Y+E W+3CK/(c^3d).
$$
Indeed $\sum_{i\in I}(d\rho_i/c)^{-3}\le3$, by telescoping up
to $n$ and using $n^{-3}$ beyond. This bound suffices for any
$d\to\infty$. For the natural-number indexing in Lean extend the
list outside its feasible counts by copies of the competitor.

**Paper.** Apply (15) with $D'_i=D_i/T$. Take $j/d$ approaching
a minimiser of the limiting loss curve $r$ and $L>\min r+1$.
All indices of mean risk at most $2L$ lie in a fixed compact
positive range of $i/d$. Use the suprema of $|D'_i-\rho_i|$ and
$|e_i|$ there for $U,Y$. Both vanish in mean by the compact count
curve in mean, also after centring. For $W$ use the crude polynomial
loss bound on the exceptional event, zero elsewhere. Since
$Q_j^0=O(d)$ and $Q_i^0\ge d$, (14) and $\rho_i\asymp Q_i^0/d$ supply the
moment and lower bounds just used. In fact the sharper sum is
$$
 E\sum_{\rho_i>2L}\frac{e_i^8+e_j^8}{\rho_i^7}
 \le\frac{C}{d}\sum_{i\le1/w}(Q_i^0)^{-3}
 \le C\left(d^{-3}+\frac{1}{dn}\right)\to0 .
$$
Up to $n$ use $Q_i^0\ge\max(d,i)$. Above $n$ use $Q_i^0\ge n$
and $1/w\le n^2$. This proves the desired upper bound in mean.
Hindsight gives the reverse inequality on every sample, so both
scaled losses converge in $L^1$ to the same strictly positive
minimum. The normalised selected counts approach the minimiser
set in probability by the two tail bounds and compact separation.
This proves sufficiency by subsequences. It applies equally when
the local limit contains a Poisson process of clusters.

### Necessity at and below the pair scale

Suppose $n^2w$ fails to diverge. On a subsequence let
$c_n=n^2 w\to c\in[0,\infty)$. Work per observation as in the
close-pair example of section 7. Put $F=\max f$,
$H=\int f^2-1$ (one-bin loss), $Q_k=\int\hat g_k^2$.
For every fixed competitor $k$, comparing corrected scores gives
$$
 L_{\hat k}-\min_i L_i\ \ge\
 Q_k-2E Q_k-4F-H .
 \tag{16}
$$
Indeed training cost is $-Q_i$, optimism lies between $-2F$ and
$2E Q_i$, and $L_i\ge Q_i-2F$. The regret is always nonnegative.

For any fixed positive integer $J$ we need an upper bound on the
**mean** score reward for $2J+1$ bins. For every fixed $K>1$,
$$
 \limsup c_n E Q_{2J+1}
 \le J+\frac{4(2J+1)}{K}+(8KF+2F^2)c .
 \tag{17}
$$
To see this, the contribution of a bin of length $l$ in these
units is $wN_I^2/l$.

1. For $l>w\log^4 n$ the interval Bernstein bound gives at most
   $2c_n F^2 l+O(nw\log n+\log^2 n\, w/l)$, the latter error
   uniformly $o(1)$. On the exceptional event use
   $c_n Q_i\le n^2$ and take its probability $O(n^{-5})$.
   This still works for arbitrarily small $w$ since the interval
   estimate has an additive $\log n$ term.
2. Among shorter bins the total contribution from counts of three
   or more is bounded by nine times the number of triples of span
   at most $w\log^4 n$. Its expectation is
   $O(n^3 w^2\log^8 n)=o(1)$. For $Kw<l\le w\log^4 n$ and count
   at most two, charge $4/K$ per bin.
3. For $l\le Kw$ and one or two observations, mark that bin.
   Their total contribution is at most the number marked plus
   three times the number of close pairs at distance at most
   $2Kw$. Excluding the two endpoint bins, there are at most $J$
   runs of marked bins among the $2J-1$ interior bins. Every
   additional mark in a run needs an adjacent marked pair of bins
   and hence a distinct close pair of observations. The expected
   number of close pairs is at most $2KFc_n$. Marked endpoint
   bins have expected number $O(nKw)=o(1)$. Summation proves (17).

First suppose $c>0$. Choose $K=32$ and then a sufficiently large
**fixed** $J$ such that four times $J$ exceeds twice the right side
of (17) plus $c(4F+H+1)$. This is possible because the coefficient
of $J$ in twice that bound is $2+16/K<4$.
Choose $J$ disjoint closed subintervals of positive length in
$(0,1)$ with positive gaps. With probability bounded away from zero
each contains two observations less than $w$ apart. Indeed the
pair counts converge jointly to independent Poisson variables of
means $c\int_I f^2$ on the chosen intervals. Order each pair by
position and integrate its left point and gap. Disjoint pairs give
the product factorial moments. A connected component with $l\ge3$
observations contributes $O(n^l w^{l-1})=o(1)$ at any fixed moment
order, giving the claimed limit.

On this event isolate one such pair in each interval with bins of
width $w$ and fill the gaps with $J+1$ ordinary bins. Then
$c_n Q_{2J+1}\ge4J-c_n/n$ by the fit tolerance. Hence (16) exceeds
one eventually on an event of positive limiting probability.
The expected regret stays bounded away from zero, however rare
that event may be for large $c$.

If $c=0$, take $J=1$ in (17) and then send $K\to\infty$, giving
$\limsup c_n E Q_3\le1$. The probability of a pair in $[2w,1-2w]$
at distance less than $w$ is asymptotic to $c_n\int f^2$. The
first moment has that equivalent by uniform continuity, and the
Bonferroni subtraction is $O(c_n^2+n^3w^2)=o(c_n)$. On this event
$c_n Q_3\ge4-c_n/n$, so (16) yields
$$
 \liminf E[L_{\hat k}-\min_i L_i]\ \ge\ 2\int f^2 .
$$
Here the select-and-fit loss need not stay large on typical samples.
The rare event matters to the **mean**. In both cases the hindsight
loss is bounded above by $H$, proving necessity in (13).

### Where the proofs are

This lists the proofs of [Theorem 2 of the entry](../entries/bin-number.md#2-when-does-the-perfect-correction-match-hindsight) by width.

| Width | On paper | In Lean |
|:--|:--|:--|
| $\liminf n^{1/3}w>0$ | [Section 6](#6-perfect-cic-over-all-feasible-counts), [refereed by an AI](../reviews/perfect-cic-referee.md) | [Another way](#how-the-lean-proof-of-the-ratio-differs) |
| Down to about $1/n$ | [Section 7](#7-perfect-cic-below-the-cube-root-width), [refereed by an AI](../reviews/perfect-cic-referee.md) | [Another way](#how-the-lean-proof-differs-above-logarithmic-counts), if $nw/\log n\to\infty$ |
| Few observations per bin | [Sparse counts](fit-then-count.md#6-sparse-counts-and-exceptional-clusters). AI-refereed, but the report was not kept | [Close pairs](#how-the-lean-proof-differs-at-short-widths) |
| The threshold $n^{-2}$ | [This section](#8-the-threshold-for-perfect-cic). AI-refereed, but the report was not kept | One density, [`perfect_fails`](../lean/ClosePair/Main.lean) |

At the other widths Lean has only the last step (Lean, conditional on uniform bounds on the scores:
[`Row.oracle_limit`](../lean/HistogramAIC/FullRange.lean), [`Clusters.selected_mean`](../lean/HistogramAIC/Clusters.lean)).

### Remaining questions

The threshold concerns the exact expected optimism for the whole
list of empirical least-squares fits. [Section 9](#9-conditioning-on-extreme-spacings) handles
$n^2w\le\log n$ with an observable correction. [Section 10](#10-one-feasible-score-for-every-width)
gives one selection rule across all widths. For smoothed likelihood the
[same equivalence fails](likelihood-count.md).

## 9. Conditioning on extreme spacings

**Paper.** The distinction is between short **fitted bins** and close
**observations**. Recording the former removes the lower width restriction
in (13). Even the locations and distances of all very close pairs of
observations can miss a tie between two kinds of fit. An [AI referee](../reviews/growing-count-cic-referee.md#attainment-and-inefficiency-at-0165689d) checked both arguments. No human has read this.

### A correction from short fitted bins

**Paper.** Keep all the hypotheses of section 8, including the fit
tolerance. Write $c_n=n^2w$, $b=\log n$, $h=b^{14}/n^2$. When
$c_n\le b$, record from the fitted partitions $\hat\pi_k$ the vector
$$
 A_k=\sum_{I\in\hat\pi_k:\ |I|\le h}\frac{N_I^2}{n^2|I|}.
$$
Only widths and occupancies of short bins are needed, including
singletons. Let $\mathcal G$ contain this vector. Allow any further
information, for instance the positions of close observations. Use either
of these corrections to the training cost $-Q_k$:
$$
 E[2(Q_k-P\hat g_k)\mid\mathcal G]
 \qquad\text{or}\qquad 2A_k .
$$
When $c_n>b$ use the ordinary unconditional perfect correction of
section 8. Both rules satisfy $E L_{\hat k}/E\min_k L_k\to1$ for
**every** width sequence in section 8. On $c_n\le b$ alone the second
rule is fully observable. Both logarithmic choices are asymptotic devices.
For example one can cap $h$ at $n^{-8/5}$ without changing the eventual
sequence. The record depends on the fits and need not be ancillary.

**Lean.** [`charge_matches`](../lean/ShortBins/ChargeMain.lean) proves a stronger form of the second rule. The cutoff is $h=1/n$, and
the range is $c_n\le n^{1/8}$. The density may be any in $H^1[0,1]$ but the uniform one, and may vanish. The tolerance of the training score may be up to 1, not $1/n$.
The rule is $2A_k$ alone, for $n^2w\le n^{1/8}$. The first correction and the combination with
the perfect correction at larger $c_n$ are not in Lean.

The Lean proof is simpler in two places. Let every interval of length $1/n$ hold at most $M=n^{o(1)}$ observations.

* *Error of the charge.* A bin longer than $1/n$ has height at most $2M$, and the error of its mass is at most $2\sup|F_n-F|$. So it adds
  $O(M n^{-1/2+o(1)})$ to $U_k$, with no Bernstein bound for single intervals ([`charge_err`](../lean/ShortBins/Charge.lean)). This is why the cutoff $1/n$ is enough.
* *Loss at large counts.* Cut $[0,1]$ into cells of width $w$ up to the point where $j$ observations have been met, and merge empty neighbours. This gives
  at most $2j+2$ bins and a reward of at least $(j-2M)/c_n$, for every $w\le1/n$ and with no count of
  occupied cells ([`many_lose`](../lean/ShortBins/Lose.lean)).

**Proof.** It suffices to work along $c_n\le b$, by (13) on the
complementary subsequence. Put $r_k=\min(k,n)$, $F=\max f$,
$D=\int f^2$, and
$$
 U_k=Q_k-A_k-P\hat g_k .
$$
The scores with the common constant $D$ added differ from $L_k$ by
$2(E[U_k\mid\mathcal G]-U_k)$ and $-2U_k$ respectively. Even if $w$
is exponentially small, $|U_k|\le 1/h+F$ deterministically.

Except on an event of probability $O(n^{-12})$, simultaneously for
every interval of length $l$,
$$
 |P_n I-P I|\le C(\sqrt{lb/n}+b/n).
$$
Apply Bernstein on a mesh of step $n^{-3}$ and sandwich arbitrary
intervals between grid intervals. For $l>h$ put $p=P I$, $u=P_n I$.
The contribution to $U_k$ is $u(u-p)/l$. In absolute value it is at most
$F|u-p|+(u-p)^2/l\le C b^{-12}$ for large $n$. For $l\le h$ the
contribution is bounded by $Fu\le Cb/n$. Only occupied intervals
contribute. Thus $|U_k|\le C r_k b^{-12}$.
In particular, with
$Z=\max_k |U_k|/r_k$ we have
$Z\le C b^{-12}+C n^2 1_{\rm bad}$. For either rule the absolute
score errors are bounded by
$$
 C r_k b^{-12}+V,\qquad
 V=Cn^3(1_{\rm bad}+\Pr({\rm bad}\mid\mathcal G)),\qquad EV=O(n^{-9}).
$$

We also need a lower bound on loss at large counts. With probability
$1-O(n^{-12})$, simultaneously for all counts,
$$
 L_k\ge a r_k/b-C_0
$$
for fixed $a>0,C_0<\infty$. Indeed divide the line segment into $n$
equal cells. A positive fraction of their middle thirds are occupied
in expectation by positivity of $f$, and with exponentially high
probability by bounded differences. Pick one point per occupied third.
For $3\le k\le1/(2w)$ centre width-$w$ bins on
$j=\min(\lfloor(k-1)/2\rfloor,\lfloor\eta n\rfloor)$ such points
for small fixed $\eta>0$. The centres are separated by at least
$2/(3n)$ and at least $1/(3n)$ from either endpoint. Additional
observations in these bins only increase the reward. Each gap including the
ends exceeds $w$. Splitting gaps allows every count from $2j+1$ to
at least $1/w-(j+1)$ by rounding down the gap capacities.
Hence $Q_k\ge j/c_n-1/n$. For $k>1/(2w)$ the equal grid gives
$Q_k\ge k/n-1/n$ since $N_I^2\ge N_I$. Use $L_k\ge Q_k-2F$ and
enlarge $C_0$ for the first two counts.

Consequently $r_k\le C b(1+L_k)$ on this event. Off it use $r_k\le n$,
adding $Cn$ times its indicator to $V$, still with $EV=O(n^{-9})$.
Comparison with hindsight $k^\circ$ now gives
$$
 0\le L_{\hat k}-L_{k^\circ}
 \le C b^{-11}(2+L_{\hat k}+L_{k^\circ})+2V.
$$
Absorb the selected loss and use $L_{k^\circ}\le D-1$. The expected
regret is $O(b^{-11})$. On the lower bound event $k^\circ\le Cb$
for large $n$, so $L_{k^\circ}\ge a'/b^2$ by projection on an interval
where $|f'|$ is bounded below (sum the cubes of the piece lengths).
This proves the ratio. In particular the proof never multiplies a
small exceptional probability by $1/w$.

### Raw close pairs can miss a tie

**Paper.** Let $f(x)=1/2+x$. Record the unordered collection of all
pairs of sample locations at distance at most $h$ as above, and all
observations within $h$ of an endpoint. Call this record $\mathcal A$.
It includes the short adjacent gaps with their locations, without
global ranks. Set
$$
 H_j=1/(12j^2),\quad B_j=D-H_j,\quad
 s=H_2-H_3=5/432,\qquad 1/(n^2w)=s+1/\sqrt n .
$$
Under section 8's fitting rules, adding the exact optimism conditional
on $\mathcal A$ to $-Q_k$ gives **a strictly positive lower limit for expected
regret** over all counts. The same conclusion holds if we condition only on
whether the record at radius $500/n^2$ is empty.

**Proof.** Let $E$ mean no pair or endpoint observation within
$500/n^2$. Its probability tends to $\exp(-500D)>0$ by the pair
calculation in section 8. We work on $E$, writing convergence there
for convergence in probability given $E$. With probability tending
to one there are no triples of span $h$ and no points within $h$
of an endpoint, by $O(n^3h^2+nh)=o(1)$. Thus every short bin has
reward at most $s+1/\sqrt n$ on this event. A doubleton earns at
most $4/500<s$.

For any fixed number of bins the broad bins ($l>h$) contribute to
$Q_k$ their population reward $\sum p^2/l$ up to $o_p(1)$ uniformly,
by the interval bound above. With $j$ broad bins this reward is at
most $B_j+o(1)$, since the projection error on length $l$ is $l^3/12$
and the omitted length is $O(h)$. Equality in the limit requires
equal limiting lengths. Short bins contribute $o_p(1)$ to $P\hat g_k$,
and the broad contribution differs from the population reward by
$o_p(1)$.

For two bins $Q_2\to B_2$ and $L_2\to H_2$. For three bins the
contenders are three broad bins and a short middle singleton with
two broad bins. Both have limiting reward $B_3=B_2+s$. All other
patterns lose by a fixed gap, including a short end bin (empty)
and a doubleton. To decide the tie let $g_j$ denote the population
projection on $j$ equal bins and $\mathbb G_n=\sqrt n(P_n-P)$.
The two suprema of training reward are respectively
$$
 B_3+2\mathbb G_n g_3/\sqrt n+o_p(n^{-1/2}),\qquad
 B_2+s+(1+2\mathbb G_n g_2)/\sqrt n+o_p(n^{-1/2}).
$$
Indeed the broad cuts of near maximisers converge to the equal
grid for the corresponding number of broad bins. On lengths bounded
away from zero expand $u^2/l$ about $p$, with uniform remainder
$O_p(1/n)$ by the empirical cdf bound. Stochastic equicontinuity
of the empirical cdf replaces the linear term by its value at the
limiting cuts. For the second lower bound centre a width-$w$ bin on
the observation nearest $1/2$, at distance $O_p(1/n)$, isolated on
$E$. The population reward changes by $O_p(1/n)$. These arguments
hold on $E$ since it has positive limiting probability.

In fact the sign determining the winning fit is asymptotically
independent of the record in the following strong sense. For
$Y_n=2\mathbb G_n(g_3-g_2)$,
$$
 \Pr(Y_n<1\mid\mathcal A)\to p_*=\Pr(N(0,4\,{\rm Var}_f(g_3-g_2))<1)
 \quad\text{in }L^1,\qquad 1/2<p_*<1 .
$$
To see this, draw the multinomial counts on the fixed common
refinement of the two grids. Fill each cell from its own independent
iid stream with the within-cell law. Redraw just the counts independently,
using the same streams from their starts. The new record is independent
of the old $Y_n$, which depends only on the old counts. The records
agree with probability tending to one. Indeed the expected number
of changed points is $O(\sqrt n)$, and given both count vectors
each such point has probability $O(nh)$ of entering either record
by bounded within-cell densities and independence of distinct stream
entries. Testing against arbitrary bounded functions of the record
and applying the ordinary CLT proves the assertion. The same coupling
works for the indicator of $E$.

The tolerance $1/n$ cannot affect the limiting sign decision
since the Gaussian limit has no atom at 1. Thus
on $E$, $Q_3\to B_3$ and
$$
 L_3=H_3+2s\,1_{\{Y_n<1\}}+o_p(1).
$$
The errors here and for two bins vanish also in $L^1$ on $E$.
Indeed with polynomially high probability all short bins contain at
most a fixed constant number of points by the interval union bound
$n\binom{n-1}{m-1}(Fh)^{m-1}$ for $m$ points (take $m=10$).
Together with the broad bound this bounds $Q_2,Q_3$ by a constant,
and on the exceptional set use $1/w=O(n^2)$.

Since $E$ is observed under either conditioning, the corrected
three-bin score plus $D$ tends on $E$ to $H_3+2s p_*>H_2$.
Indeed this score is the conditional mean loss plus the conditional
mean of $Q_3$ minus $Q_3$. The two-bin score plus $D$ tends to $H_2$.
Thus CIC rejects three bins with probability tending to one on $E$.

Finally, when $Y_n>1$ on $E$ the three-bin loss tends to $H_3$,
separated from every other count. For four bins isolate a singleton
near a third and retain three nearly equal broad bins. This gives
$Q_4\ge B_3+s-o_p(1)$ with $B_3+s>B_4$, forcing at most three broad
bins and $L_4\ge H_3+s-o_p(1)$ by the bound on $P\hat g_4$.
For each fixed $k\ge5$ isolate singletons near both thirds and
subdivide the broad bins as needed. Refinement increases or preserves
reward, so $Q_k\ge B_3+2s-o_p(1)$ and
$L_k\ge Q_k-D-o_p(1)\ge 2s-H_3-o_p(1)$ with $2s-H_3>H_3$.
Only finitely many such bounds are needed. The isolation argument
in the previous proof gives $L_k\ge a r_k-C_0$ here since $c_n$
is bounded. One bin has loss $H_1$. The event $E\cap\{Y_n>1\}$
has limiting probability $\exp(-500D)(1-p_*)>0$, proving the claim.

## 10. One feasible score for every width

**Lean** for the ratio of expected losses: [`spline_count`](../lean/BinNumber/Main.lean) for
fits with a given least width, [`list_attains`](../lean/BinNumber/Lists.lean) for any countable list.
Lean uses the mean of the least loss ([`oracle_tendsto`](../lean/SharpRisk/Main.lean)) in place of the event
below. The bound at each sample size, with an error that does not
depend on the list, is [`list_risk`](../lean/BinNumber/Lists.lean). The ratio in probability is **Paper**. The [spline rule for classes of partitions](../entries/attainment.md#2-one-pilot-for-many-partition-classes)
also selects among the histograms already fitted at each count. This
closes the gap between the [split](one-sample-cic.md) and
[short-bin](#a-correction-from-short-fitted-bins) rules for least-squares
**risk attainment**. The correction targets the realised training gap
up to a common term. Estimation of each unconditional mean optimism
is a different question. An [AI referee](../reviews/growing-count-cic-referee.md#attainment-and-inefficiency-at-0165689d) checked this application. No human has read this.

### Rule and guarantee

Take $n\ge2$ iid observations from a fixed density
$f\in H^1[0,1]$ with $f\ne1$ in $L^2$. Use the absolutely continuous
representative. This includes every density in section 8. Use any
$0<w_n\le1$. At each feasible count keep the full-sample fit $\hat g_k$
from section 8. The same rule works for any nonempty finite list of
measurably chosen empirical histograms of the full sample with finite
expected minimum loss. In particular one may include equal grids and
several different minimum widths. Use the usual half-open bins.

Compute **one** pilot $q$ on the whole sample. Project the empirical
measure onto continuous linear splines on $J$ equal intervals, for
$J=1,2,4,\ldots$ up to $n^{1/3}$. Choose the first minimum of
$\int q_J^2-(2/n)\sum_i q_{J,-i}(X_i)$, where the deleted estimate
uses the same $J$ and the other $n-1$ observations. See
[the implementation of the pilot](linear-time-sharp.md#one-pass-for-all-cross-validation-scores).
For $Q_k=\int\hat g_k^2=P_n\hat g_k$ minimise
$$
 -Q_k+\underbrace{2\big(Q_k-\langle q,\hat g_k\rangle\big)}
                  _{\widehat O_k}
 =\|\hat g_k-q\|_2^2-\|q\|_2^2 .
$$
The first term on the left is the training contrast. In the realised
optimism $2(Q_k-\langle f,\hat g_k\rangle)$ we have replaced $f$ by
$q$. The resulting penalty can be signed. It is the **difference**
between two penalties that matters. Its error for candidates $j,k$ is
$2\langle f-q,\hat g_j-\hat g_k\rangle$.

In particular the error in **every** penalty difference is bounded by
$2\|q-f\|_2(\sqrt{L_j}+\sqrt{L_k})$. This verifies
[the comparison condition](#definition-and-a-sufficient-condition-for-cic-attainment)
with $Z_n=2\|q-f\|_2$.

For any measurable minimiser $\hat k$, writing $L_k=\|\hat g_k-f\|_2^2$,
$$
 \boxed{\frac{E L_{\hat k}}{E\min_k L_k}\longrightarrow1},
 \qquad
 \frac{L_{\hat k}}{\min_k L_k}\longrightarrow1
 \quad\text{in probability}.
$$
The bounds are uniform over the candidate lists for fixed $f$. For the
second ratio assign value one on a zero denominator. For $f=1$ retain
only the additive root risk bound below, since one bin fits exactly.

### Why the list may depend on the observations

**Proof.** The [class theorem](../lean/ClassRule/Trees.lean) indexes
fixed partitions. Here the cutpoints in the list can be random real
numbers. Its deterministic argument still works. Put $e=\|q-f\|_2$
and $M=\min_k L_k$. On each sample, simultaneously for every candidate,
$$
 \big|\|\hat g_k-q\|_2-\sqrt{L_k}\big|\le e ,
 \qquad
 \sqrt M\le\sqrt{L_{\hat k}}\le\sqrt M+2e .
$$
Compare the winner and the hindsight minimiser using the first
inequality twice. Thus
$$
 0\le \sqrt{E L_{\hat k}}-\sqrt{E M}\le 2\sqrt{E e^2}
 =o(n^{-1/3})
$$
by Minkowski and the [spline pilot bound](../lean/LinearTime/Choice.lean)
(Lean, `LinearTime.risk`). This step needs neither independence nor a bound on
the number of candidates.

Every listed loss is at least the sample infimum over **all** finite
real partitions with empirical heights. Even if the cut convention
differs, move each interior cut by an arbitrarily small amount to
preserve its allocation. Almost surely there are no tied observations
or observations at 0 or 1. Losses converge as the shifts vanish.
For nonuniform $f$ this infimum
is at least $a_f n^{-2/3}$ with probability $1-O_f(n^{-2})$ for some
$a_f>0$ (Lean, [oracle_floor](../lean/Threshold/Enough.lean)).
Hence $E M\ge (a_f-o(1))n^{-2/3}$, proving the first ratio.
On the same high probability event the relative error in every root
loss is at most $n^{1/3}e/\sqrt{a_f}=o_p(1)$, proving the second.
In particular the rule matches perfect CIC in expected loss wherever
(13) gives efficiency, and still attains hindsight where (13) fails.

### Computing the score

Use [cic_scores](../sim/linear_time/fit.py) on a sample in $[0,1)$ and a list of
edge arrays, one per fitted histogram, including 0 and 1. Choose the
smallest returned squared distance. The code integrates exactly up to
floating-point arithmetic by splitting at the union of the spline knots
and the supplied edges. Only the integration uses this refinement.
The empirical heights stay on the original bins. The scorer assumes
the fits have already been computed. The theorem gives no work bound
for generating the entire list, which can be very large for tiny $w$.

## 11. Perfect correction, attainment and the cost of fitting first

**Paper.** Use exactly the sampling, smoothness, fitting and tolerance
assumptions of [section 8](#8-the-threshold-for-perfect-cic), in
particular $0<w=o(n^{-1/3})$. Keep **only** one ordinary least-squares
fit per count. Let $R_{\rm perf}$ and $S_n$ be the expected squared losses
of perfect CIC and the [spline rule](#10-one-feasible-score-for-every-width).
Write $H_n=E\min_k L_k$ for the count oracle and $B_n$ for the
expected loss of the [unrestricted partition oracle](../entries/oracle-loss.md).
The latter keeps empirical heights but can move every cut using $f$.
[Two AI referees](../reviews/growing-count-cic-referee.md#attainment-and-inefficiency-at-0165689d) checked this synthesis. No human has read this.

* **Perfect correction.** $R_{\rm perf}/H_n\to1$ exactly when $n^2 w\to\infty$.
* **Attainment.** $S_n/H_n\to1$ for every $w=o(n^{-1/3})$. Hence
  $\limsup S_n/R_{\rm perf}\le1$, with $S_n/R_{\rm perf}\to1$ exactly when
  $n^2 w\to\infty$. These are comparisons of expected losses.
* **Cost of fitting first.** $H_n/B_n\to\infty$. Even the equal grid
  with $\lfloor n^{1/3}\rfloor$ bins obeys the width constraint and
  beats every selector on this list by a diverging factor in mean loss.
  Furthermore $H_n\to0$ exactly when $n^2w\to\infty$.

Thus when perfect CIC fails to attain the count oracle, even the best
selection on this list fails to be consistent along some subsequence.
In the [general factorisation](#which-properties-belong-to-the-search)
the selection cost can approach one while the cost of fitting first diverges.
For example take $f(x)=1/2+x$ and $w=n^{-3/2}$. By the
[power law in section 8](#8-the-threshold-for-perfect-cic),
$R_{\rm perf}\sim S_n\sim H_n\sim (24^{2/3}/12)n^{-1/3}$.
The equal grid above has risk asymptotic to $(13/12)n^{-2/3}$,
by adding $1/(12k^2)$ and $(k/n)(1-\sum_I P(I)^2)$.
Thus either CIC risk divided by the equal-grid risk is asymptotic
to $(24^{2/3}/13)n^{1/3}$.

**Lean.** For $f\in C^1[0,1]$, $n^{1/3}w\to0$ and $nw/\log n\to\infty$ the first assertion is [`perfect_dense`](../lean/ScanCount/Main.lean). There [`equal_dense`](../lean/ScanCount/Main.lean) gives
$H_n\to0$ and that $H_n$ divided by the loss of the equal grid tends to infinity.
On the range of [`perfect_short`](../lean/ShortBins/Main.lean) the first assertion, and
$H_n\to0$, are proved. [`equal_beat`](../lean/ShortBins/Equal.lean) proves that $H_n$ divided by the
loss of the equal grid tends to infinity. The leading terms $R_{\rm perf}\sim H_n$ in the example are [`linear_short`](../lean/ShortBins/Example.lean).

**Proof.** The first two assertions follow from (13), section 10 and
$R_{\rm perf}\ge H_n$. For the last one it suffices to prove
$n^{2/3}H_n\to\infty$ and the consistency claim. The density is
Lipschitz, so the displayed grid has squared bias $O(k^{-2})$ and
integrated variance at most $k/n$. Its width exceeds $w$ eventually.
The unrestricted oracle can use this grid too.

If $n^2w$ stays bounded, the [isolation argument](#a-correction-from-short-fitted-bins)
gives $L_k\ge a\min(k,n)-C$ simultaneously with probability tending
to one. Indeed the bound there uses $j/(n^2w)$ for $j$ isolated
points, and $k/n$ for $k>1/(2w)$. For $n^2w\le M$ both give the stated linear bound after adjusting constants.
Hindsight can take one bin, so its count is bounded on this event.
Projection on a sloping interval then bounds its loss away from zero.

Suppose $n^2w\to\infty$. Pass from any subsequence to a further one
where $\log^+(1/m)/\log n$ converges, with $m=nw$.

1. At limit zero use [section 7](#7-perfect-cic-below-the-cube-root-width)
   after taking a limit of $m/\ell$, $\ell=\log(n^{-1/3}/w)$.
   Then $H_n\sim r_*(\Lambda/n)^{2/3}$ with $r_*>0$.
   In the [scale equation](fit-then-count.md#5-the-least-squares-count-curve-in-mean)
   $m\psi(t_1/m)=\ell$, $\Lambda=t_1^2/m$. Since
   $\psi(s)\le s^2/2$ for $s\ge0$, $\Lambda\ge2\ell\to\infty$.
   Also $\Lambda=n^{o(1)}$ by the three scale formulas there,
   since $\ell=O(\log n)$ and $1/m\le n^{o(1)}$.
2. At positive limit use [the sparse count curve](fit-then-count.md#6-sparse-counts-and-exceptional-clusters),
   passing to limits of the cluster scales. Then
   $H_n\sim r_*(n^2w)^{-2/3}$ for a positive subsequence constant,
   so $n^{2/3}H_n\sim r_*m^{-2/3}\to\infty$.

Both cases give $H_n\to0$. Every subsequence has a further subsequence
with $n^2w$ bounded or tending to infinity, which completes the proof.
The restriction to the original list matters. Adding the one equal
grid to the candidates already gives the spline rule risk $O(n^{-2/3})$
by section 10.

## 12. Subsampling with a correction for short fitted bins

**Paper.** One split suffices without a pilot. Use nearly all the
observations for the training block. This keeps the count and width
unchanged, even at a transition where a particular cluster size first
affects risk. At the smallest widths charge short fitted bins directly
on the full sample and estimate only the remaining gap on the split.
An AI agent has refereed this section, see [below](#check-of-this-section). No human has read it.

### Rule

Take the iid density and least-squares fitting assumptions of section 8,
including the one-unit total tolerance at **each** sample size. The
following works for every $0<w=w_n\le1$ if $f$ is positive, nonconstant
and $C^1$ on $[0,1]$. For $w=o(n^{-1/3})$ the piecewise smoothness
in section 8 suffices. Use just the fitted list in section 11.

For $n\ge3$ reserve $v=\lfloor n/\log n\rfloor$ observations for
validation and use $b=n-v$ for training, with indices fixed in advance.
Write $P_V,P_b$ for their empirical laws. Fit on the training block
alone and on the full sample, both at the **same** $k,w$ for every
feasible count. Put
$$
 u=\begin{cases}
 1/n & n^2w\le n^{1/8},\\
 0 & n^2w>n^{1/8}.
 \end{cases}
$$
Write $Q_k=\int\hat g_{n,k}^2$. Let $A_k$ sum $N_I^2/(n^2|I|)$ on full-sample fitted bins
of length at most $u$. Let $g_{b,k}^{>u}$ be the training histogram
set to zero on its own bins of length at most $u$. Select a measurable
minimum of
$$
 \boxed{\quad -Q_k+2A_k+2(P_b-P_V)g_{b,k}^{>u}.\quad}
$$
Return the corresponding **full-sample** fit. For $u=0$ the correction
is unbiased for the mean optimism at size $b$. For $u>0$ the validation
term targets only the contribution from the longer training bins.
There is no claim of conditional unbiasedness given the full fit.
The cutoff and validation size are theoretical choices.

[split_cic_scores](../sim/linear_time/fit.py) takes the unsorted sample,
the width and a function returning fitted partitions in count order.
It reserves the last $v$ observations before sorting, calls the supplied
optimiser twice and returns the full partitions and scores. Take the
partition at the smallest score. The guarantee concerns the entire
list. Generating it may be impractical at tiny widths.

**Attainment.** With $H_n=E\min_k L_k$ the selected expected loss
satisfies $E L_{\hat k}/H_n\to1$. For $w=o(n^{-1/3})$ the cost of restricting
the list in section 11 still applies. The [balanced split](one-sample-cic.md)
at a fixed cube-root constant uses a different transfer of counts.

### A simpler rule: plain hold-out

**Lean**, [`hold_out`](../lean/HoldOut/Main.lean) and [`hold_out_short`](../lean/HoldOut/Short.lean). The hypotheses are in [the entry](../entries/bin-number.md#without-a-smooth-estimate), Theorem 5. No human has read this.

**Rule.** Fit every $k$ at least width $w$ to $b=n-v$ observations. Choose the $k$ with the least validation loss $\int\hat g_k^2-2P_V\hat g_k$ on the other $v$, and return that fit. There is no corrected training score. The rule returns the fit to $b$ observations, not the fit to the whole sample as the rule above does. Lean says nothing about the full-sample fit at the chosen $k$.

**Selection** (Lean, [`selection`](../lean/HoldOut/Choose.lean)). Let $F>0$ bound $f$, let $0<w\le1$ and $\varepsilon>0$, and let $L_b(k)$ be the loss of the training fit. Then
$$(1-\varepsilon)\,\mathbb E L_b(\hat k)\le(1+\varepsilon)\,\mathbb E\min_kL_b(k)+\frac{16\log(1/w)}v\Bigl(\frac F\varepsilon+6F+\frac{3(\log(1/w+1)+1)}{bw}\Bigr).$$
Here is the proof. The validation loss at $k$ minus that at $j$ is $L_b(k)-L_b(j)$ minus twice the error of the mean of $\hat g_k-\hat g_j$ over the validation part. Given the training part this error has an exponential moment. The variance of $\hat g_k-\hat g_j$ is at most $2F(L_b(k)+L_b(j))$, and its size is at most $2H$, where $H$ is the largest height of a histogram with bins of width at least $w$. Sum the exponentials over all pairs $k,j\le1/w$, with a rate that depends on $H$. The mean of $H$ is at most $6F+3(\log(1/w+1)+1)/(bw)$ ([`heights`](../lean/HoldOut/Tall.lean)).

**Hindsight is stable.** At sizes $b$ and $n$ with the same $w$, the means of the least loss have a ratio that tends to one (Lean, [`same_hindsight`](../lean/HoldOut/Main.lean), [`short_sizes`](../lean/HoldOut/Short.lean)). Pass to a subsequence along which all the sizes $b$ and $n$ differ. Then one width sequence covers both ([`merge`](../lean/HoldOut/Merge.lean)), and limits proved for one sequence hold at both sizes. The cases are:

* $n^{1/3}w\to0$ and $nw/\log n\to\infty$ ([`narrow_sizes`](../lean/HoldOut/Narrow.lean)). In units of $1/d^2$ the mean loss at $k$ is read off the price curve at a price that is nearly the best for $k/d$. As $d_b/d_n\to1$, one price serves both sizes. Hindsight is nearly reached at one $k$ that does not depend on the sample.
* $n^{1/3}w\to a>0$ ([`middle_sizes`](../lean/HoldOut/Middle.lean)). The loss times $nw$ settles at a function of $kw$, the same function at both sizes. Hindsight settles at its least value over $k$.
* $n^{1/3}w\to\infty$ ([`wide_sizes`](../lean/HoldOut/Wide.lean)). Hindsight is the least squared bias at width $w$ to first order, and that does not depend on $n$. No merged sequence is needed here.
* $n^\kappa\le n^2w\le n^{3/5-\kappa}$ ([`short_sizes`](../lean/HoldOut/Short.lean)). Here $(n^2w)^{2/3}$ times hindsight has a positive limit, so the ratio is asymptotic to $(n/b)^{4/3}$.

The selection error is $O(\log n/v)$ if $nw/\log n\to\infty$, and $O(\log^2n/(nwv))$ if $1\le n^2w\le n$. Hindsight is at least of order $n^{-2/3}$ in the first case and of order $(n^2w)^{-2/3}$ in the last. This gives the conditions on $v$.

**Example.** For $f=1/2+x$ the theorem applies with $v=\lfloor n^{9/10}\rfloor$, at $w=(n+1)^{-1/2}$ and at $w=(n+1)^{-3/2}$
(Lean, [`linear_hold_out`](../lean/HoldOut/Example.lean), [`linear_hold_out_short`](../lean/HoldOut/Example.lean)).

### Check of this section

An AI agent, not the author, checked the section line by line and found no error. It recomputed (19) and (20), the change of the scales from $n$ to $b$,
the three facts in every regime, and the exponents at the cutoff $n^{1/8}$. It took the count curves and the bounds (8), (11), (14) and (15)
from the linked sections as given. One simplification came out: for $n^2w\le n^{1/8}$
the term from the validation set is not needed. The charge $2A_k$ alone matches hindsight there
(Lean, [`charge_matches`](../lean/ShortBins/ChargeMain.lean)). For $n^2w>n^{1/8}$ the rule of this section is on paper only.
[Plain hold-out](#a-simpler-rule-plain-hold-out) is in Lean on most of that range.

### Very small widths

Write $r_k=\min(k,n)$. Use the interval Bernstein event in section 9
on all three samples. The simultaneous concentration events below can be
taken with failure $O(n^{-12})$ by increasing constants. In particular
for empirical mass $p'$ in any of these samples and interval mass $p$
of length $l$,
$$
 |p'-p|\le C(\sqrt{l\,a}+a),\qquad a=(\log n)^2/n.
$$
For $l>1/n$, the empirical height on either fitting sample is at most
$C(1+a/l)$ and its product with any such mass error is at most
$\epsilon_n=C(\log n)^4/\sqrt n$. For $l\le1/n$ the empirical mass
is $O(a)$. Here $\hat g_k$ denotes the full fit. Thus $|Q_k-A_k-P\hat g_k|\le C r_k\epsilon_n$ and
$|(P_b-P_V)g_{b,k}^{>u}|\le C r_k\epsilon_n$. Only occupied bins
matter and the omitted part of $P\hat g_k$ is bounded by $\max f$
times the omitted mass. The score plus $\int f^2$ therefore differs
from $L_k$ by at most $C r_k\epsilon_n$. Even on failure the error is
$O(n)$ since all long-bin heights are at most $n$ and the short
quadratic terms cancel.

The [isolation bound](#a-correction-from-short-fitted-bins) now gives
$r_k\le C n^{1/8}(1+L_k)$ with the same failure probability. Indeed
$w\le n^{-15/8}$ leaves room for the same construction and each
selected point earns at least $n^{-1/8}$. Off this event use $r_k\le n$.
Comparison with hindsight and absorption as in section 9 give expected
regret $O(n^{1/8}\epsilon_n+n^{-11})$. The one-bin competitor bounds
the hindsight count by $C n^{1/8}$ on the good event. Hence the sloping
interval gives $H_n\ge c n^{-1/4}$, enough for the ratio.

### What a vanishing validation fraction preserves

Henceforth $n^2w>n^{1/8}$. Work in **total** units and use subscripts
$n,b$ for the two fits. For $a=n,b$ put
$S_{a,k}=a[R_a(\hat g_{a,k})-R_a(f)]$,
$D_{a,k}=a\|\hat g_{a,k}-f\|_2^2$. After subtracting terms common to
all candidates the score times $n$ is
$$
 C_k=S_{n,k}-(n/b)S_{b,k}+(n/b)D_{b,k}+V_k,\qquad
 V_k=2n(P-P_V)(\hat g_{b,k}-f).
 \tag{19}
$$
In particular the validation fluctuation acts on the **error** of the
training fit. Another useful inequality is
$$
 E S_{n,k}-(n/b)E S_{b,k}\ge -n/b .
 \tag{20}
$$
Average the training contrast of a fixed full fit over uniform
$b$-subsets of the full data. On each subset, refitting the heights
and optimising the cuts can only improve it up to $1/b$. The same
averaging holds for the reference $f$. Take expectations. Exchangeability
gives the training-block law, even for a rule depending on input order
by taking each subset in original order.

First suppose $w=o(n^{-1/3})$. Write $m=nw$ and pass to subsequences
as in section 11. Use $d,\Lambda,T=d\Lambda=n/d^2$ from the applicable
count theorem there. On every compact positive range of $k/d$,
$$
 E\max_k\frac{|S_{n,k}-(n/b)S_{b,k}|
             +|D_{n,k}-(n/b)D_{b,k}|}{T}\to0 .
 \tag{21}
$$
Indeed the two compact count curves have the same continuous limits.
In the [first regime](fit-then-count.md#statement-and-consequences)
$m_b/m\to1$ and $\ell_b=\ell+o(1)$, so each of the three scale
formulas gives $\Lambda_b/\Lambda\to1$ and the same profile.
In the [polynomially sparse regime](fit-then-count.md#6-sparse-counts-and-exceptional-clusters)
$\Lambda=1/m$, $d=(n^2 w)^{1/3}$, and every fixed cluster scale
$n m^{i-1}/d$ changes by a factor $(b/n)^{i-2/3}\to1$.
Thus the exceptional intensity is preserved too. In both cases
$d_b/d,T_b/T\to1$. Enlarge the compact slightly and use uniform
continuity and the compact convergence in mean. The two samples may
overlap. For $n^{1/3}w\to c\in(0,\infty)$ use instead section 6
with $d=T=1/w$ and compacts $[\delta,1]$ in $kw$, including saturation.
This proves (21) there too.

### Bounds for transferring the selected count

Here are details to justify using (21) at a random minimiser. In
these regimes $T\gtrsim n^{1/3}$ and $1/w\le n^2$. All costs and
losses in (19) are bounded by $O(n^3)$ even on exceptional samples.
In the estimates below either fitting sample can be used, with its
own size and scales, comparable to the full ones. We show, with
failure $O(n^{-12})$, the following three facts.

1. $C_k\ge (n/b)D_{b,k}-o(1)(T+D_{b,k})$ simultaneously.
2. At $j$ nearest to $d$ (rounded down if necessary for feasibility),
   $C_j\le C T$ for a fixed constant.
3. For each fixed $A$, $D_{b,k}\le AT$ forces $k/d$ into a fixed
   compact positive range.

Conditional on the training block, Bernstein and a union bound give
$$
 |V_k|\le C\{\sqrt{D_{b,k}}\log n+
             (1+\|\hat g_{b,k}\|_\infty)\log^2 n\}.
$$
The variance uses $\int(\hat g_{b,k}-f)^2 f\le(\max f)D_{b,k}/b$.
Interval Bernstein bounds the height by $C(1+\log n/m)$.
Thus $|V_k|=o(1)(T+D_{b,k})$ uniformly. Indeed when
$1/m\le n^{o(1)}$ this is immediate, and otherwise
$T=d/m$ with $d>n^{1/24}$.

**Polynomially sparse case.** Put $Q_k^0=d^3/k^2+\min(k,n)$.
By [the simultaneous bounds](fit-then-count.md#bounds-valid-over-the-entire-fitted-list),
$mD_k\asymp Q_k^0$ and $m|S_k|\le C Q_k^0$. Also
$$
 m|S_k-E S_k|\le C(1+\sqrt{Q_k^0\log n})
$$
simultaneously. This is the sign-exchange proof of (14) before
integration. Use its Lipschitz constant $C\sqrt{Q_k^0}/m$ in the
median tail bound of (11), sum over $n^2$ counts and centre using
an independent copy as there, starting with arbitrarily large
failure exponent. Since $Q_k^0\gtrsim d>n^{1/24}$ the fluctuations
are $o(Q_k^0/m)$. Now (20) proves fact 1. At $j$, $Q_j^0=O(d)$,
giving fact 2. And $Q_k^0=O(d)$ forces $k\asymp d$ since $d=o(n)$,
giving fact 3.

**Remaining count curves.** Now $1/m\le n^{o(1)}$. The argument of
(11) applies also at the cube-root scale since $nw^2=O(n^{1/3})$.
Writing $R_k^0=n/k^2+k$, its simultaneous conclusion is
$|S_k-E S_k|=o(R_k^0)$, since $R_k^0\gtrsim n^{1/3}$.

We use [the cross term bound (8)](fit-then-count.md#uniform-control-of-the-cross-term)
with $Z=O(1)$ at the stated high probability. To see this, Poissonise
at the sample size. The cell oscillations $R_i$ there are independent
and have bounded moments of every fixed order by the same cell argument
(Poisson Bernstein for the count). For $p$ a fixed positive integer,
the centred average of their squares has $2p$-th moment $O(n^{-p/3})$,
by expansion since each surviving index occurs at least twice.
Choose $p$ large, then condition on the total at cost $O(\sqrt n)$.
In particular
$$
 -S_k\le D_k+C n^{1/3},\qquad
 D_k\le 2 S_k+3N_k+C n^{1/3},
$$
using $S=B-N+2X$, $D=B+N$ and absorbing the cross term into $B$.
The projection bound gives $n/k^2\le C D_k$. The equal-bin trial
gives $E S_k\le Cn/k^2-k+C$ as in section 7. Consequently
$R_k^0\le C(D_k+T)$ by absorption. This bound on the training block
controls both samples' training fluctuations since their $R_k^0$
are comparable. Together with (20) this proves fact 1.

For fact 2 we need the noise $N$ at count $j$ bounded by $C T$ with
high probability, not just in mean. At the cube-root scale all bin
lengths are at least a fixed multiple of $n^{-1/3}$. Split their
centred counts over the cells defining $Z$. Cauchy–Schwarz costs at
most $C n^{1/3}|I|$ touched cells per bin and only boundedly many
bins touch each cell, so $N\le C n^{1/3}Z$.

Below that scale let $W$ be the supremum of $N$ over partitions
with $j$ bins and widths at least $w/2$, restricting interior cuts
to rationals. This dominates the fitted noise by approximation with
the same allocations. We have $E W=O(T)$ by the [single-bin scan and
long-bin bounds](fit-then-count.md#scanning-a-single-bin-or-two-touching-bins)
at width $w/2$. Indeed $\ell$ changes by $\log 2$, $m$ halves, so
the three scale formulas change $d,\Lambda$ by bounded factors.
The long bins cost $o(T)$ in mean and the short bins cost at most
$Cj\Lambda$ plus a remainder of mean $o(T)$.

For clarity, the sign argument for $W$ uses the representation
$$
 W=\sup_{\pi,u}\{2\textstyle\sum_I u_I(N_I-nP(I))
                       -n\sum_I |I|u_I^2\},
$$
with optimising heights $u_I=(N_I-nP(I))/(n|I|)$ for each partition.
On two good samples from (11) the maximum for each partition is
at most $CMj$, $M=(1+1/m)\log^2 n$, by interval Bernstein. Each
pooled count is at most $CMn|I|$. Freeze the pairs and keep the
optimising heights of **each** partition from every good sign vector.
For any retained step function $u$, the sum of its squared values
on the pool is at most $CMn\sum |I|u_I^2\le CM^2j$.
The supremum of the corresponding affine functions of variable signs
is convex, $CM\sqrt j$-Lipschitz, and agrees with $W$ at every good
sign vector. Use zero if none are good. The rational cuts and finite
sign cube give measurability. The median bound and centring step of
(11) apply verbatim
since $W=O(n/w+n)$ deterministically. Thus
$W\le E W+CM\sqrt{j\log n}=O(T)$ with the required probability,
as $j=O(T)$ and $M=n^{o(1)}$.

At $j$, $R_j^0=O(T)$ and $E S_j=O(T)$ in absolute value by the
compact curves. Hence $|S_j|+D_j=O(T)$ on both samples by the noise
bound and the preceding inequalities. This proves fact 2.

For fact 3 the projection bound excludes $k/d$ near zero. At the
cube-root scale this suffices. Below it, $D_k\le AT$ implies
$S_k\ge-AT-C n^{1/3}$ and $R_k^0=O_A(T)$. Concentration therefore
gives $E S_k\ge-C_A T$ at any such index. But at $\lceil Ld\rceil$
the mean divided by $T$ tends to $s(L)$, tending to minus infinity
as $L$ increases. Every count from there through $1/(2w)$ can refine
this trial, so its mean training cost is at most one unit higher.
Above $1/(2w)$, $k/T\to\infty$ uniformly by
$1/(wT)=e^\ell/\Lambda^{2/3}\to\infty$. This contradicts the bound
on $R_k^0$. Apply this argument on the training block to finish.

### From the bounds to attainment

Facts 1–3 put the selected count in a fixed compact range with failure
$O(n^{-12})$. Enlarge that range to include a deterministic count
approaching a minimum of the limiting loss curve. On this compact,
(19), (21) and the validation bound give
$E\max_k |C_k-D_{n,k}|=o(T)$, using compact convergence in mean for
$D_{b,k}$ and the polynomial bound on exceptional samples. Comparing
to the deterministic competitor costs at most twice this error plus
$O(n^3 n^{-12})$ in expectation. Its expected loss and $H_n$ share
a positive leading constant in $T/n$ units by the count theorems.
This proves the ratio on every extracted subsequence. On these
compacts the split penalty also estimates **differences** in full
mean optimism. For $p_k=2(P_b-P_V)\hat g_{b,k}$,
$$
 E\max_{j,k}|(p_k-p_j)-(O_n(k,w)-O_n(j,w))|=o(T/n).
$$
Indeed $n[p_k-2(P_b-P_V)f]=C_k-S_{n,k}$. The latter has the same
compact limit in mean after scaling as $D_{n,k}-S_{n,k}$, whose
expectation is $nO_n(k,w)$. Subtraction cancels the common term,
which need not itself be negligible.

### Wider bins

If $n^{1/3}w\to\infty$, put $T=nw^2\gg n^{1/3}$. On the same good
events $N\le C n^{1/3}Z$ for every partition as above and
$|X|\le o(1)(T+B)$ by (8). An equal grid at $\lfloor1/w\rfloor$
has $B=O(T)$, while every candidate has $B\ge cT$ by projection.
For either fitted list $D_k=B_k+o(T)$ and $S_k=B_k+o(1)(T+B_k)$
uniformly. In fact for the split correction only $D_{b,k}-S_{b,k}$
is needed. At each $k$, the training fit has $B_{b,k}\le C n/k^2$
by comparing its score with the equal grid at $k$ and absorbing
the cross term. Thus $B_{b,k}\le C B_{n,k}$. By (19) and Bernstein
as above $|C_k-D_{n,k}|\le o(1) D_{n,k}$ simultaneously. Comparing
to hindsight and paying the polynomial bound on the exceptional
event proves the result, including widths bounded away from zero.
Every subsequence admits a further one with a fixed branch of the
cutoff and a limit of $n^{1/3}w$ in $[0,\infty]$, so the arguments
also cover oscillating widths.

## 13. What carries over to variable selection?

A penalty can estimate the full cost of searching within each model
size and attain hindsight over sizes, yet leave a logarithmic risk
gap to another search on the same data. The example below has
known noise variance and no density estimation.

### Connections with model selection

* Arlot's [ideal penalty, equation (3)](https://arxiv.org/pdf/0906.3124#page=9)
  is the realised $\Delta_k$ of [section 1](#definition-and-a-sufficient-condition-for-cic-attainment).
  Perfect CIC uses its expectation. Arlot's [Theorem 1, (8)–(9)](https://arxiv.org/pdf/0906.3124#page=14)
  already compares resampling penalisation to same-sample hindsight
  in histogram regression under regularity assumptions on the model
  collection. Our count index includes the search over cut positions.
  Tibshirani and Rosset's [excess optimism,
  Theorem 1 and Remark 2](https://arxiv.org/pdf/1612.09415#page=7)
  concerns the additional tuning step and compares to the best
  **fixed** tuning parameter. Here hindsight can vary with the sample.
* Scoring by a pilot resembles [predictive projection, section 3.3
  of Piironen, Paasiniemi and Vehtari](https://arxiv.org/pdf/1810.02406#page=12).
  They project reference predictions into submodels. Here we rank
  already fitted predictions and keep their original coefficients.
* The divergence identity used in [the two likelihood perturbations](likelihood-count.md#consistency-of-the-random-correction)
  has the form of [Bellec and Zhang, equation (2.15)](https://arxiv.org/pdf/1811.04121#page=9)
  with $\psi=-\log\rho$. Their formula uses smooth compactly supported
  fields in Euclidean space. Our integration by parts uses tangency
  on the faces of the ordered simplex. We differentiate the motion
  of the observations. A discontinuous best subset fit, for example,
  need not satisfy the Lipschitz assumption in their SURE tuning
  theorem (Theorem 3.7).

### Best subsets can miss a detectable pair

**Paper.** Let $p$ tend to infinity through even integers. Observe
$Y\sim N(\theta,I_p)$ with a known partition into disjoint pairs.
One unknown pair has both means $\sqrt{a\log p}$ for fixed $1<a<2$,
all others zero. Let $g_k$ keep the $k$ largest absolute coordinates
of $Y$ and zero the rest, $0\le k\le p$. These are the ordinary
best subset fits. Let $q$ keep just the pair of largest Euclidean
norm. Use total squared loss, training score
$T(g)=\|g\|^2-2Y^\top g$ and penalties
$$
 C_k=2E[(Y-\theta)^\top g_k],\qquad
 \widehat C_k=2(Y-q)^\top g_k .
$$
With $\hat k$ minimising training score plus the corresponding
penalty and ties resolved measurably, we have
$$
 E\max_{1\le k\le p}|\widehat C_k/C_k-1|\to0,\qquad
 E\|g_{\hat k}-\theta\|^2\sim E\min_{0\le k\le p}\|g_k-\theta\|^2
 \sim 2a\log p,\qquad E\|q-\theta\|^2\to2 .
$$
Both corrections vanish at zero. The pilot uses the pairing but
needs neither $a$ nor the active location. No AI agent has refereed
this argument and no human has read it.

Here $C_k$ is twice the covariance degrees of freedom. [Tibshirani,
Theorem 2](https://arxiv.org/pdf/1402.1920#page=6) calculates this
quantity for a fixed price in orthogonal regression. [Tian, Hurvich
and Simonoff, Theorem 2 and Corollary 2.1](https://arxiv.org/pdf/1911.10191#page=18)
compare heuristic and covariance degrees of freedom at prescribed size
under the null with $k=\lfloor px\rfloor$. Here the signal is
nonzero and the random correction is controlled over the whole
path. The group search is related to the support recovery problem
of [Butucea, Mammen, Ndaoud and Tsybakov, section 4](https://arxiv.org/pdf/2112.15042).

**Proof.** Put $L=\log p$. For $1<b<a$ the largest null pair
squared norm exceeds $2bL$ with probability at most $p^{1-b}$
by the $\chi^2_2$ tail. The signal pair falls below that level
with polynomially small probability by projection onto its mean
direction. Since $E\max_i |Y_i|^4=O(L^2)$ by Gaussian tails,
Cauchy–Schwarz gives $E\|q-\theta\|^2=2+o(1)$.

Conversely take $a<d<2$. With probability tending to one both
signal magnitudes are below $\sqrt{dL}$ and more than $L^2$
noise magnitudes exceed it. Indeed the latter count has mean
of order $p^{1-d/2}/\sqrt L$ and variance at most its mean.
Then including a signal costs at least $dL^3$ in noise alone.
Omitting both costs at least $2aL$, attained at zero. This proves
the hindsight equivalent. Since $T(g_k)+\widehat C_k$ ranks by
distance to $q$, the [root risk bound](#why-the-list-may-depend-on-the-observations)
proves pilot attainment.

Write $S_k=\|g_k\|^2$ and $m_k=E S_k$. For $k\ge1$,
$m_k\gtrsim k+L$ by comparison with a fixed subset and the noise
maximum. Although $g_k$ jumps, $\sqrt{S_k}$ is 1-Lipschitz as a
maximum of projection norms. Gaussian concentration gives
$$
 P\left(\max_{k\ge1}
 \frac{|\sqrt{S_k}-E\sqrt{S_k}|}{\sqrt{m_k}}>t\right)
 \le 2\sum_{k=1}^p e^{-t^2m_k/2}.
$$
For every $t>0$ the sum vanishes, and for $t\ge1$ it is bounded
by $C e^{-c t^2}$ by geometric summation. Thus the maximum tends
to zero in $L^2$. Since $\operatorname{Var}\sqrt{S_k}\le1$ by
Gaussian Poincaré, squaring gives
$E\max_{k\ge1}|S_k/m_k-1|\to0$.

Also $E\max_{k\ge1}|\theta^\top g_k|/m_k\to0$. The numerator is
bounded by $2\sqrt{aL}\max_i|Y_i|$, of second moment $O(L^2)$,
and vanishes for $k\le L^2$ on the preceding noise event. For
$q-\theta$ in place of $\theta$ use Cauchy–Schwarz and
$E\max_{k\ge1} S_k/m_k^2=O(1/L)$. Hence both $C_k/(2m_k)$
and $\widehat C_k/(2m_k)$ converge uniformly to one in mean,
proving the correction claim.

Finally $T(g_k)=-S_k$. A positive perfect-CIC winner must have
$S_k\ge C_k\ge 3m_k/2$ eventually. Gaussian concentration and
tail integration give
$\sum_{k\ge1}E[S_k\,1_{\{S_k\ge3m_k/2\}}]\le
C\sum_{k\ge1}m_k e^{-c m_k}=o(1)$.
Minkowski now proves perfect attainment. Adding just the pair
fit to the list lets the pilot score return $q$ itself, removing
the logarithmic gap without changing its correction formula.

### Is this a sieve problem?

A sieve approximates the parameter space by simpler spaces on which
one can optimise the empirical criterion. See [Chen's survey](https://doi.org/10.1016/S1573-4412(07)06076-X).
For nested sieves, increasing the index allows more fits. It need
not preserve a particular fit as a training winner. A penalty
constant within each sieve can only choose among those winners.

In fact, suppose row $k$ contains fits $g_{ku}$ indexed by
structure $u$, and training retains the smallest $T_{ku}$.
Then even with data-dependent $p_k$,
$$
 \min_k\{\min_u T_{ku}+p_k\}=\min_{k,u}\{T_{ku}+p_k\}.
$$
Computing the two minima in sequence costs nothing. The restriction
is that the correction cannot change the ranking **within** a row.
To preserve a promising runner-up one can keep more candidates,
split a row into finer indices, or change the fitting objective.

There are two possible losses here. In the [pair example](#best-subsets-can-miss-a-detectable-pair)
the sieves $\{g:\|g\|_0\le k\}$ are nested. The pair fit is
already the least-squares fit on one two-coordinate support.
With high probability it disappears when we keep just the training
winner over supports of size two. In a single chain of linear subspaces, retaining one
projection per dimension discards no competing subspace at that
dimension. The chain itself can still be badly ordered.

**Paper.** Even two dense nested linear sieves with the *same union*
can have very different hindsight risks. This argument is unrefereed.
No human has read it. Observe independent
$Y_i=\theta_i+Z_i/\sqrt n$, $i\ge1$, with $Z_i$ standard normal
and $\theta\in\ell^2$. Fix two coordinate orders in advance.

* A uses the natural order.
* B alternates the powers of two starting at 1 with the remaining
  positive integers, each group in increasing order.

At sample size $n$ restrict each order to $\{1,\dots,n\}$ before
taking prefixes of length $1\le k\le n$. Each fit keeps the
observations in the prefix and sets the rest to zero. Both paths
use the same $n$ observations, have the same terminal space, and
contain every fixed prefix of their infinite order eventually.
The union of either infinite chain is the set of finitely supported
sequences.

Use squared error and $T(g)=\|g\|^2-2Y^\top g$. For either order
the perfect correction is the feasible $2k/n$ by direct expectation.
For any fixed signal with $\theta_{2^j}=\pm 2^{-j/2}$ for $j\ge0$
and all other coordinates zero, the expected hindsight losses satisfy
$$
 H_A\asymp n^{-1/2},\qquad H_B\asymp (\log n)/n .
$$
Perfect CIC attains hindsight separately on A, on B and on their
combined list. Thus even hindsight on A loses a factor of order
$\sqrt n/\log n$ to a feasible procedure searching both orders.
The latter uses neither the signs nor an indication of which order
is better.

**Proof.** For a prefix $I$ of length $k$, put
$b_I=\sum_{i\notin I}\theta_i^2$ and $r_I=b_I+k/n$. This is its
mean loss. In A the omitted energy is of order $1/k$. In B it is
$2^{1-\min(\lceil k/2\rceil,1+\lfloor\log_2 n\rfloor)}$ for
large $n$. The restriction only matters after the last available
power of two has entered. For $k<\log_2 n$ this bias is at least
of order $n^{-1/2}$, and at $k=2(1+\lfloor\log_2 n\rfloor)$
it is $O(1/n)$. Minimising $r_I$ gives the displayed
orders for the best fixed fits.

To compare with hindsight let $J=\{1,\ldots,n\}$.
Write $S_I=\sum_{i\in I}(Z_i^2-1)$ and
$U_I=\sum_{i\in J\setminus I}\theta_i Z_i$. The realised loss is
$r_I+S_I/n$. Adding the common term
$\|\theta\|^2+2\sum_{i\in J}\theta_iZ_i/\sqrt n$ to the
corrected score gives $r_I-S_I/n+2U_I/\sqrt n$.

For $0<\delta<1$ both quantities differ from $r_I$ by at most
$\delta r_I+W/n$ simultaneously with $E W\le C/\delta$.
Indeed $\log E e^{t(Z_i^2-1)}\le 2t^2$ for $|t|\le1/4$.
Take $t=\delta/4$ and apply the exponential supermartingale
maximal inequality to the partial sums $\pm S_I-\delta k$.
In reverse order, starting with the empty tail, apply it to $\pm2\sqrt n U_I-\delta n b_I$.
The Gaussian log moment generating function for each added term
before subtracting the drift is $2t^2n\theta_i^2$ and $b_I$
includes all the omitted energy. Each maximum has upper tail at
most $e^{-tx}$ at $x>0$. Sum their positive parts over both signs
and both orders to obtain $W$.

On any of the three lists, with $r_*=\min_I r_I$, hindsight is
at least $(1-\delta)r_*-W/n$ samplewise. Score minimisation gives
$(1-\delta)r_{\hat I}\le(1+\delta)r_*+2W/n$.
Apply the simultaneous loss bound at $\hat I$ and take expectations
with $\delta=(nr_*)^{-1/2}$. Since $nr_*\to\infty$, both expected
losses are asymptotic to $r_*$.

For A alone the larger benchmark here is hindsight over both
orders. It is exactly the same benchmark against which the combined
selector attains. Thus the loss comes from restricting the path
to A. There is no within-dimension search cost on A itself.
As a check, if the benchmark contains only the unique fitted
projection in each space of a single chain, $B_n=H_n$ identically.

The example illustrates why the choice of models matters alongside
the penalty, a theme in [Birgé and Massart](https://ems.press/journals/jems/articles/125).
The within-order comparison belongs to the setting of
[Kneip's ordered linear smoothers](https://doi.org/10.1214/aos/1176325498).
The rate gap concerns this structured signal family. It makes no
minimax claim over all of $\ell^2$.


## Where to resume

* **Lean.** [Two bins](#two-bins-under-iid-sampling)
  covers iid data from $f(x)=1/2+x$ with minimum width $1/10$, including
  the factor four. Build from the root with `lake build HistogramAIC`.
* **Paper.** [The threshold](#8-the-threshold-for-perfect-cic)
  and [exceptional clusters](fit-then-count.md#6-sparse-counts-and-exceptional-clusters)
  received two independent AI reviews. No human has read them.
  For least squares at small widths $w$, the key scale is $n^2w$.
  The expected risk ratio can tend to one even when the leading
  constants vary across subsequences.
* **Lean.** [The spline correction](#10-one-feasible-score-for-every-width)
  covers all widths for risk attainment. How well does it compare
  with the [balanced split](one-sample-cic.md) and
  [the split using short bins](#12-subsampling-with-a-correction-for-short-fitted-bins) at finite sample sizes?
* **Likelihood with observation cuts.** Both [pilot-only attainment](likelihood-count.md#a-lower-bound-for-hindsight)
  and [attainment with reduced RMG](likelihood-count.md#trading-cuts-for-a-long-gap)
  are in **Lean**. The [mean optimism comparison](likelihood-count.md#a-pilot-correction-with-a-smaller-rmg-penalty)
  is also in **Lean**. The [random correction](likelihood-count.md#consistency-of-the-random-correction)
  is uniformly consistent in mean on every fixed growing window
  $[cd,Md]$ with $0<c\le M$ and $d=(n/(\frac23\log n))^{1/3}$
  (**Lean**, [<code>Mean.cic_consistency</code>](../lean/HistogramAIC/LikelihoodCICConsistency.lean)).
  The [referee report](../reviews/growing-count-cic-referee.md#random-correction-at-2a894876)
  covers the paper argument. No human has read the Lean proof.
  The [training comparison](likelihood-count.md#training-comparison-in-lean)
  removes the separate loss scan. The conditional results below
  describe intermediate steps in the proof. The [finite price argument](likelihood-count.md#pricing-finite-block-paths-in-lean)
  and [conditional concentration bound](likelihood-count.md#concentration-on-the-price-mesh-in-lean)
  are in **Lean**, as are the [histogram menus and boundary edits](likelihood-count.md#histogram-block-paths-in-lean).
  The [spacing bound and price endpoint tests](likelihood-count.md#bracketing-histogram-prices-in-lean)
  reduce the bracket to pair scans and a low-price trial (**Lean, conditional**).
  The [fixed sample scan](likelihood-count.md#fixed-sample-spacings-in-lean)
  is **Lean** for disjoint large-deviance pairs, uniformly over blocks.
  Its application to centred gain is **Lean, conditional**. The
  [residual bound](likelihood-count.md#residual-bounds-in-lean) is **Lean**
  with a grid conversion from observed counts. The [two scans and
  simultaneous one-bin bounds](likelihood-count.md#explicit-pair-budgets-in-lean)
  are **Lean** with total failure probability of order $(\log n)^{-4}$.
  The [common grid and prices](likelihood-count.md#a-common-grid-across-counts-in-lean)
  reduce the bracket to one low-price trial (**Lean, conditional**).
  The split and scan costs are negligible (**Lean**). An empty cdf
  interval gives a legal short bin with a gain bound (**Lean**,
  [<code>Rate.empty_trial</code>](../lean/HistogramAIC/LikelihoodGapTrial.lean)).
  Every rank window of length at least $\alpha n/D_n$ contains
  such a gap with high probability (**Lean**,
  [<code>Pair.windows_event</code>](../lean/HistogramAIC/LikelihoodGapWindows.lean)).
  The intervening long bins and the alternating path are proved
  (**Lean**, [<code>Control.gap_path</code>](../lean/HistogramAIC/LikelihoodGapPath.lean)).
  Tuning the rank window and threshold proves the simultaneous bracket
  (**Lean**, [<code>Pair.bracket_event</code>](../lean/HistogramAIC/LikelihoodGapBudget.lean)).
  The [independent block records](likelihood-count.md#concentration-on-the-price-mesh-in-lean)
  give concentration for bounded measurable local scores (**Lean**).
  The clipped baseline has this representation (**Lean**,
  [<code>PoissonGrid.clipped_sum</code>](../lean/HistogramAIC/LikelihoodLocalScore.lean)).
  The [two moved scores and fixed-path test](likelihood-count.md#concentration-on-the-price-mesh-in-lean)
  are **Lean, conditional** on the local maps and their path estimates.
  [<code>Moves.smooth</code>](../lean/HistogramAIC/LikelihoodSecant.lean)
  controls the expected second difference (**Lean, conditional** on
  inverse, increment, law-change and budget bounds).
  [<code>Moves.increment</code>](../lean/HistogramAIC/LikelihoodMovedBound.lean)
  controls both signed increments (**Lean, conditional** on local pair
  and trial bounds, speed, price margin and width preservation). The short-bin
  derivative estimate holds throughout the motion (**Lean, conditional**
  on active dilation and caps,
  [<code>Variation.active_error</code>](../lean/HistogramAIC/LikelihoodDilation.lean)).
  The [width criteria](likelihood-count.md#concentration-on-the-price-mesh-in-lean)
  cover the broad spacing weights and the short cell switches
  (**Lean, conditional** on increasing trajectories following these rules).
  [<code>Width.cells_speed</code>](../lean/HistogramAIC/LikelihoodCellSpeed.lean)
  gives the short speed bound (**Lean, conditional** on the cell
  trajectories, candidate caps and count scan), with its price margin
  **Lean** for fixed log powers. The [short candidate](likelihood-count.md#concentration-on-the-price-mesh-in-lean)
  is measurable and supplies those caps (**Lean**).
  [<code>Rule.Initial.error</code>](../lean/HistogramAIC/LikelihoodCellPersist.lean)
  gives persistence of activation (**Lean, conditional** on initial margins
  and trajectories, with the numerical budget **Lean**).
  [<code>Transport.shift_inverse</code>](../lean/HistogramAIC/LikelihoodFlow.lean)
  gives inverse shifts on arbitrary batches (**Lean** for bounded locally
  Lipschitz velocities fixing the ends and padding). For fixed initial ranks,
  [<code>Rule.motion_stable</code>](../lean/HistogramAIC/LikelihoodCellExtension.lean)
  preserves width feasibility (**Lean** for ordered cells in the block).
  [<code>Rule.path_deriv</code>](../lean/HistogramAIC/LikelihoodCellAgreement.lean)
  identifies this flow with the short selector (**Lean** on blocks
  in $[0,1]$).
  [<code>Rule.move_inverse</code>](../lean/HistogramAIC/LikelihoodCellInverse.lean)
  inverts the sample-dependent short shift (**Lean** on grid blocks).
  [<code>Rule.move_meas</code>](../lean/HistogramAIC/LikelihoodCellMeasurable.lean)
  gives measurability (**Lean**), and
  [<code>Rule.comparison</code>](../lean/HistogramAIC/LikelihoodCellMeasurable.lean)
  gives the short comparison (**Lean, conditional** on the block tests,
  count scan, price and cost bounds and change of law).
  [<code>Broad.motion_stable</code>](../lean/HistogramAIC/LikelihoodBroadFlow.lean)
  preserves widths (**Lean** for fixed groups of consecutive spacings).
  [<code>Broad.selected_stable</code>](../lean/HistogramAIC/LikelihoodBroadRanks.lean)
  gives this for the actual rank groups (**Lean** on decoded grid blocks).
  [<code>Broad.active</code>](../lean/HistogramAIC/LikelihoodBroadSpeed.lean)
  keeps the weights active (**Lean, conditional** on large initial
  spacings, a bound on moving bridge increments and the time budget).
  [<code>Broad.Initial.controlled</code>](../lean/HistogramAIC/LikelihoodBroadPersist.lean)
  bounds moving increments (**Lean, conditional** on initial bridge
  bounds and the time budget).
  [<code>Broad.initial_event</code>](../lean/HistogramAIC/LikelihoodBroadScan.lean)
  gives those initial bridge bounds (**Lean** on the fixed-sample
  scan event under explicit size inequalities).
  [<code>Broad.activation_event</code>](../lean/HistogramAIC/LikelihoodBroadWindows.lean)
  supplies the large spacings and full activation (**Lean** for fixed
  group size under the stated budgets).
  [<code>Broad.scheduled_event</code>](../lean/HistogramAIC/LikelihoodBroadSchedule.lean)
  checks the budgets (**Lean** for all sufficiently large sample sizes).
  [<code>Broad.approximation_event</code>](../lean/HistogramAIC/LikelihoodBroadApprox.lean)
  controls the broad velocity along the motion uniformly by the initial
  bridge with error $D+18B\tau$ (**Lean** on the same event).
  [<code>Broad.Ready.freeze</code>](../lean/HistogramAIC/LikelihoodBroadDerivative.lean)
  bounds the cost of evaluating widths and densities at the initial
  coordinates in the broad reward derivative (**Lean** on that event).
  [<code>Broad.Window.linear_gap</code>](../lean/HistogramAIC/LikelihoodBroadMoment.lean)
  reduces the centered bin gap to a discrete sum of discrepancies and
  an endpoint term (**Lean** under the displayed height condition).
  [<code>Broad.long_event</code>](../lean/HistogramAIC/LikelihoodBroadComparison.lean)
  checks the height condition and compares the moving derivative with
  the centered gap (**Lean** with explicit error for all long bins).
  [<code>Broad.long_uniform</code>](../lean/HistogramAIC/LikelihoodBroadLimit.lean)
  gives vanishing error (**Lean** with rate $O((\log n)^{-40})$).
  [<code>Broad.tiny_uniform</code>](../lean/HistogramAIC/LikelihoodBroadTiny.lean)
  gives a vanishing broad derivative for $y\le n^p$ (**Lean** for
  fixed $0<p<1/3$).
  [<code>Broad.speed_event</code>](../lean/HistogramAIC/LikelihoodBroadBound.lean)
  supplies the logarithmic bound and <code>Speed</code> on every block
  (**Lean** under the path count cap).
  [<code>Short.scheduled</code>](../lean/HistogramAIC/LikelihoodCellSchedule.lean)
  checks the short motion's cell counts, speed and price margin
  (**Lean** on the decoded iid blocks).
  [<code>Rate.Insert.pairs_bound</code>](../lean/HistogramAIC/LikelihoodInsertion.lean)
  bounds the expected number of high pairs starting in any fixed
  measurable region (**Lean**).
  [<code>Short.Scale.tail</code>](../lean/HistogramAIC/LikelihoodCollar.lean)
  bounds the boundary exceptions for the witness endpoints (**Lean**).
  [<code>Short.Scale.edge_tail</code>](../lean/HistogramAIC/LikelihoodEdgeTest.lean)
  covers the edge test for all cell points (**Lean**).
  [<code>Short.Scale.width_tail</code>](../lean/HistogramAIC/LikelihoodWidthTest.lean)
  covers widths near $1/n$ for every pair in the cell (**Lean**).
  [<code>Short.Scale.tie_tail</code>](../lean/HistogramAIC/LikelihoodTieStrip.lean)
  controls near ties with the witness (**Lean**).
  [<code>Short.Scale.activate</code>](../lean/HistogramAIC/LikelihoodReplacement.lean)
  gives the signed gap and <code>Rule.Initial</code> (**Lean, conditional**
  on local optimality, scan and exception tests, legal flanks, cap
  and neighbour error bounds).
  [<code>Short.Flanks.fitted</code>](../lean/HistogramAIC/LikelihoodFlanks.lean)
  verifies the flank and error bounds for long neighbours (**Lean,
  conditional** on the scan and regularity).
  [<code>Short.Flanks.winner</code>](../lean/HistogramAIC/LikelihoodBisection.lean)
  discharges the three-bin cap for priced winners (**Lean, conditional**
  on $W\ge600$ and $8\cdot10^6p\le W^3x$ under the schedule).
  [<code>Short.MergePrice.bracket_event</code>](../lean/HistogramAIC/LikelihoodMergePrice.lean)
  gives a common bracket within the bisection range (**Lean**).
  [<code>Short.Retain.priced_damage</code>](../lean/HistogramAIC/LikelihoodRetained.lean)
  bounds disrupted triples by twelve per join in total and
  [<code>Short.Flanks.retained</code>](../lean/HistogramAIC/LikelihoodRetained.lean)
  transfers activation to retained triples (**Lean, conditional** on
  the pricing, scan and isolated high tiny bin hypotheses).
  [<code>Short.Bisect.window_cap</code>](../lean/HistogramAIC/LikelihoodFitWidth.lean)
  bounds the original fitted bin counts by the splitting cap
  (**Lean, conditional** on validity, the scan and geometry with
  $Vc\ge4$ and $W\ge20000V$).
  [<code>Short.Blocks.event</code>](../lean/HistogramAIC/LikelihoodGoodBlocks.lean)
  verifies validity and all the splitting and joining hypotheses on
  the common bracket event throughout the count window (**Lean**).
  [<code>Short.Slack.count</code>](../lean/HistogramAIC/LikelihoodLocalSlack.lean)
  bounds the number of overlapping triples admitting priced gains
  of $\delta$ by $3\varepsilon/\delta$ for paths within $\varepsilon$
  of optimality (**Lean**).
  [<code>Short.Strip.Small.move</code>](../lean/HistogramAIC/LikelihoodStripCost.lean)
  and [<code>Short.Strip.Small.absorb</code>](../lean/HistogramAIC/LikelihoodStripCost.lean)
  certify gains from moving cuts and absorbing a short pair
  (**Lean, conditional** on the scan, triple cap, strip width and
  deviance tests).
  [<code>Short.Witness.event</code>](../lean/HistogramAIC/LikelihoodSpacingWitness.lean)
  supplies simultaneous high spacings (**Lean**).
  [<code>Short.Witness.total</code>](../lean/HistogramAIC/LikelihoodSpacingWitness.lean)
  bounds the summed deviance deficit on capped triples (**Lean,
  conditional** on the scan, spacing, size and near-optimality tests).
  [<code>Short.LongGrid.event</code>](../lean/HistogramAIC/LikelihoodLongGrid.lean)
  bounds the number of large grid deviances (**Lean**).
  [<code>Short.LongGrid.uniform</code>](../lean/HistogramAIC/LikelihoodLongTransfer.lean)
  transfers the bound to long bins on all capped paths under
  the global scan (**Lean**).
  [<code>Short.Isolated.Control.fitted</code>](../lean/HistogramAIC/LikelihoodIsolated.lean)
  and [<code>Short.Isolated.Control.priced</code>](../lean/HistogramAIC/LikelihoodIsolated.lean)
  bound isolated low-reward shorts (**Lean, conditional** on the
  common event and retention or priced optimality).
  [<code>Short.Sharp.uniform</code>](../lean/HistogramAIC/LikelihoodSharpGrid.lean)
  bounds high-reward bins above the tiny cutoff uniformly over
  paths under the global scan (**Lean**).
  [<code>Short.Adjacent.uniform</code>](../lean/HistogramAIC/LikelihoodAdjacent.lean)
  charges overlapping exceptional pairs (**Lean**).
  [<code>Short.Adjacent.starts</code>](../lean/HistogramAIC/LikelihoodAdjacent.lean)
  controls long–short–short triples (**Lean, conditional** on scans,
  strip and price bounds and a local replacement loss).
  [<code>Short.Run.schedule</code>](../lean/HistogramAIC/LikelihoodRunMerge.lean)
  chooses one even stretch length for the price mesh (**Lean**).
  [<code>Short.Run.pay</code>](../lean/HistogramAIC/LikelihoodRunMerge.lean)
  charges a stretch of that many shorts to pair fees or suffix
  gaps (**Lean, conditional** on scans, scheduled bounds and suffix
  feasibility).
  [<code>Short.Run.uniform</code>](../lean/HistogramAIC/LikelihoodRunCount.lean)
  bounds adjacent short pairs uniformly across near-optimal paths
  on the trimmed mesh under <code>Pair.Ready</code> (**Lean**).
  [<code>Short.Run.reduce</code>](../lean/HistogramAIC/LikelihoodRunCount.lean)
  handles individual bin charges and block ends (**Lean**).
  [<code>Short.Activation.uniform</code>](../lean/HistogramAIC/LikelihoodActivation.lean)
  and [<code>Short.Activation.rate</code>](../lean/HistogramAIC/LikelihoodActivation.lean)
  bound uncertified short bins by $O(d/L)$ for price winners and
  retained paths under the stated scan, damage and score bounds
  (**Lean**).
  [<code>Short.Pulse.leading</code>](../lean/HistogramAIC/LikelihoodTaperBound.lean)
  controls the discrepancy times the short velocity difference
  quotient on every legal bin (**Lean, conditional** on the interval
  scan, layout and displacement budget).
  [<code>Short.Pulse.uniform</code>](../lean/HistogramAIC/LikelihoodPulseSlope.lean)
  gives the full short-motion derivative bound under the block scan,
  including a vanishing bound on long bins (**Lean**).
  [<code>Short.LocalData.fitted</code>](../lean/HistogramAIC/LikelihoodDecodedMotion.lean)
  combines the two derivatives on decoded blocks within
  $o(n^{1/3})$ of the unsplit gap (**Lean, conditional** on
  <code>Pair.Ready</code>, validity and the split path, gap, damage
  and score assumptions).
  [<code>Short.ScorePair.test</code>](../lean/HistogramAIC/LikelihoodScorePair.lean)
  tests the measurable paired scores (**Lean, conditional** on the chains,
  upper clipping and combined derivative comparison).
  [<code>Short.ScorePair.local_event</code>](../lean/HistogramAIC/LikelihoodScoreBudget.lean)
  supplies clipping and the fitted local comparison (**Lean, conditional**
  on two deterministic overhead inequalities). [<code>Short.ScorePair.fitted</code>](../lean/HistogramAIC/LikelihoodScoreRates.lean)
  discharges both inequalities (**Lean**).
  [<code>Short.ScorePair.joint</code>](../lean/HistogramAIC/LikelihoodScoreTail.lean)
  adds simultaneous concentration on the price mesh (**Lean**). The
  [exceptional sample bounds](../lean/HistogramAIC/LikelihoodScoreExceptions.lean)
  now give <code>Short.ScorePair.Tuning.consistency</code> (**Lean, conditional**
  on <code>Tuning.Population</code>).
  [<code>Short.ScorePair.Tuning.population</code>](../lean/HistogramAIC/LikelihoodScoreSecants.lean)
  supplies it (**Lean, conditional** on <code>Tuning.Rare</code> and
  <code>Tuning.Changes</code>).
  [<code>Short.ScorePair.iid_jumps</code>](../lean/HistogramAIC/LikelihoodScoreTests.lean)
  bounds the signed increments simultaneously on the iid sample (**Lean**).
  [<code>Short.ScorePair.record_transfer</code>](../lean/HistogramAIC/LikelihoodRecordTransfer.lean)
  transfers the bound to a single Poisson block (**Lean**).
  [<code>Choices.identity</code>](../lean/HistogramAIC/LikelihoodLocalChoices.lean)
  gives the first integration by parts for both scheduled motions
  (**Lean**, with fixed-count integrability proved in
  [<code>Choices.integrable</code>](../lean/HistogramAIC/LikelihoodDivergenceMoment.lean)).
  [<code>Tuning.of_moment</code>](../lean/HistogramAIC/LikelihoodDivergenceMoment.lean)
  gives consistency in mean (**Lean, conditional** on
  <code>Tuning.MomentBudget</code>).
  [<code>Choices.Trace.moment_le</code>](../lean/HistogramAIC/LikelihoodTrace.lean)
  bounds that moment by the Jacobian and density terms in (34)
  (**Lean**).
  [<code>Choices.Sparse.support</code>](../lean/HistogramAIC/LikelihoodSparse.lean)
  charges moving short coordinates to observed high-score pairs
  when the block fits in the decoder (**Lean**).
  [<code>Choices.Sparse.weighted_energy</code>](../lean/HistogramAIC/LikelihoodSparse.lean)
  sums the pair and overflow bounds (**Lean, conditional** on a common
  derivative bound and block probability at most $1/8$).
  [<code>Choices.Sparse.eventual</code>](../lean/HistogramAIC/LikelihoodSparseRate.lean)
  closes the probability and rate estimates (**Lean**). The last two estimates enter through
  [<code>Tuning.of_split</code>](../lean/HistogramAIC/LikelihoodSparseRate.lean)
  (**Lean, conditional** on <code>Tuning.ShortDerivative</code> and
  <code>Tuning.BroadTrace</code>).
  [<code>Rule.Change.Close.gated</code>](../lean/HistogramAIC/LikelihoodTentBound.lean)
  controls one short pulse given a bound on the gate change
  (**Lean**).
  [<code>Rule.Change.Close.velocity</code>](../lean/HistogramAIC/LikelihoodGateBound.lean)
  controls the entire clipped short motion with fixed labels (**Lean**).
  [<code>Tuning.short_derivative</code>](../lean/HistogramAIC/LikelihoodShortDerivative.lean)
  proves the scheduled derivative bound (**Lean**).
  [<code>Tuning.of_broad_trace</code>](../lean/HistogramAIC/LikelihoodShortDerivative.lean)
  gives consistency in mean (**Lean, conditional** on
  <code>Tuning.BroadTrace</code>).
  [<code>Choices.Spacing.energy_bound</code>](../lean/HistogramAIC/LikelihoodSpacingTrace.lean)
  gives a deterministic trace bound in spacing coordinates (**Lean**).
  [<code>Choices.Spacing.Moves.ordinary</code>](../lean/HistogramAIC/LikelihoodSpacingShift.lean)
  and [<code>Moves.rough</code>](../lean/HistogramAIC/LikelihoodSpacingShift.lean)
  control broad velocity differences under one spacing shift (**Lean**).
  [<code>Choices.Spacing.scheduled_energy</code>](../lean/HistogramAIC/LikelihoodSpacingLabels.lean)
  bounds the actual broad energy on ordinary and exceptional draws
  (**Lean**).
  [<code>Choices.Spacing.poisson_energy</code>](../lean/HistogramAIC/LikelihoodSpacingTail.lean)
  averages the estimates with an exceptional probability of order
  $n^{-5/2}$ (**Lean**). [<code>Mean.broad_trace</code>](../lean/HistogramAIC/LikelihoodCICConsistency.lean)
  puts the resulting sum below $n^{9/100}/4$ eventually (**Lean**).
  This discharges the last hypothesis of the one-sample theorem.
* **Smoothed likelihood with real cuts.** The [comparison with hindsight](likelihood-count.md) is open for
  $w$ between $n^{-K}$ and $n^{-2}$, with $K$ large, and at $w=1/n$.
* **Next Lean step.** Prove the joint factorial moment limit for
  [two sample blocks](fit-then-count.md#the-sample-on-a-fixed-block).
  Count raw tuples there and keep one reward per location in the
  optimisation. Then connect the conditional bias derivative to the
  random stretches and the full count comparison. See the
  [simulation code and saved outputs](../sim/cic/).

## Earlier work

The [MSc source](https://github.com/JonasMoss/cuberoot) credits Nils Lid
Hjort, *Model selection for cube root asymptotics* (2007), for the CIC
name and the fixed-mass likelihood version. See its
[bibliography](https://github.com/JonasMoss/cuberoot/blob/f58eb26569fa9c6d16ab049a6206d4ae55002de9/bib.bib#L394-L402).
Other starting points are Akaike's information criterion, Kim and Pollard's
*Cube Root Asymptotics* (1990), and Banerjee and McKeague's *Confidence
sets for split points in decision trees* (2007) for regression stumps.
The [search degrees of freedom note](search-df.md) gives a deletion
comparison for a different, piecewise affine estimator.
