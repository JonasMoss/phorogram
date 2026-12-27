# From Brownian blocks to histogram risk

This stage covers penalised least squares ($\alpha=1$) at
$n^{1/3} w_n\to c>0$ with fixed price $p\ge0$. The
[rate theorem](entries/width-and-price.md) and [Brownian derivative](PENALISED-CUT-LEAN.md)
are unconditional. The [sharp global MISE theorem](PENALISED-EDGE-LEAN.md) proceeds directly via fixed patches. The alternative tilted-cost route below is conditional. The [audit](lean/PenalisedTransferCheck.lean)
prints the hypothesis and the signatures of both transfer theorems.

## What Lean proves about the candidate constant

Put $\theta(x)=c^{3/2}f'(x)/\sqrt{f(x)}$ where $f>0$, and use zero
where $f=0$. Write $H$ for the limiting Brownian cost per unit length and
$C(\theta,p)=\partial_q H(\theta,p,0)$ for its loss constant. For every
$H^1[0,1]$ density the following differentiation is proved in
[H1Profile](lean/Penalised/H1Profile.lean) as `profile_deriv`.

$$
P(q)=\int_0^1 f(x)H(\theta(x),p,q)\,dx,\qquad
P'(0)=\int_0^1 f(x) C(\theta(x),p)\,dx.
$$

Joint measurability and a bound on the difference quotient by a constant
times $1+p+\theta^2$ allow dominated convergence. In particular,
$f\theta^2\le c^3 |f'|^2$ even at zeros. The signed slope is retained throughout.
Replacing $H$ by the length-$J$ expected optimum divided by $J$ defines
$P_J$. The theorem `finiteProfile_limit` proves $P_J(q)\to P(q)$
for each $|q|\le 1/2$.

## Two conditional routes to the risk

Let $S_n(B)$ be the score in [Basic](lean/Penalised/Basic.lean),
$L_n(B)$ the integrated squared error and
$A_n=2\sum_i f(X_i)-n\int f^2$. Define

$$
Z_n(q)=w_n\left[A_n+\inf_{B\,\mathrm{valid}}
    \{-S_n(B)+qn L_n(B)\}\right].
$$

The infimum ranges over all real cuts with minimum width $w_n$.
`empValue_measurable` and `empValue_int` justify expectations.
`empMean_cells` expresses $\mathbb E Z_n(q)$ via additive cell costs,
including the finite-sample weight $\hat f_I(1-\hat P_I)$ in the penalty.

* **Expected risk.** [BlockApprox](lean/Penalised/ExpectedTransfer.lean)
  asks that for every fixed $|q|\le1/2$ and every $\varepsilon>0$,
  arbitrarily large integers $J$ satisfy
  $|\mathbb E Z_n(q)-P_J(q)|\le\varepsilon$ for all sufficiently large
  $n$ (depending on $J$). Given the proved finite-profile limit, this is
  equivalent to pointwise convergence of the expected tilted costs.
  Under that hypothesis `mise_of_block_approx` gives

  $$
  n^{2/3}\mathbb E L_n(\widehat B_n)\longrightarrow P'(0)/c.
  $$

  This works for near-maximisers with measurable loss and eventual
  nonnegative total score error $\delta_n$ satisfying $w_n\delta_n\to0$.
  [estimator_mise_of_block_approx](lean/Penalised/EstimatorTransfer.lean)
  instantiates the library estimator at any fixed positive tolerance.
  Secants at opposite tilts bound $n w_n L_n$ up to the tolerance term.
  The factor $1/c$ comes from $n^{2/3}/(n w_n)$.
* **Realised loss.** [h1_loss_of_tilt_prob](lean/Penalised/TiltConcentration.lean)
  assumes $Z_n(q)\to P(q)$ in probability for each $|q|\le1/4$.
  It gives convergence of scaled loss in probability and in $L^1$
  using the existing second-moment bound. This hypothesis is also open.

## Proved pieces of the comparison

1. [EmpiricalKMT](lean/Penalised/EmpiricalKMT.lean) couples the strict-left
   empirical CDF to a Brownian bridge at the population CDF. The count-scale
   error exceeds $C_0\log n+u$ with outer probability at most
   $K e^{-\ell u}$ for $u\ge0$. Rightmost quantiles handle flat pieces.
2. [UniformBridge](lean/Penalised/UniformBridge.lean) controls all blocks
   simultaneously for every fixed lower bound $F\ge a>0$ on the reference
   height. The error after rescaling is at most
   $2(C_0\log n+u)/\sqrt{nw_n a}$ on the good event. The comparison path
   is the normalised bridge increment at the population clock plus the
   integral of the rescaled true signal.
3. [DriftAverage](lean/Penalised/DriftAverage.lean) proves convergence of
   the summed squared drift error on disjoint blocks with vanishing mesh
   and bounded $nw_n^3J/F$. It uses block averages of the derivative.
4. [empiricalBlock_transfer](lean/Penalised/BlockTransfer.lean) combines
   count error $D$, a supplied clock approximation error $R$ and signal
   error $S$ on a block of rescaled length $J$. The combined path tolerance
   is $2D/\sqrt{nwF}+R+(J+1)S$. The comparison retains the Brownian baseline
   and the random penalty error. Its bound is uniform before minimising,
   so no attainment of an empirical minimum is required.

5. [Clock freezing](PENALISED-CLOCK-LEAN.md) removes the bridge correction and proves equation (15) on ordered blocks with positive reference heights.

6. [Deterministic insertion](PENALISED-BOUNDARY-LEAN.md) proves equation (13) for the untilted score. At nonzero tilt the current bound includes a quadratic remainder.

7. [Brownian block sums](PENALISED-SUM-LEAN.md) converge to the integrated profile in mean square. The random baselines cancel in the two-tilt comparison.

8. [Empirical block risk](PENALISED-ERROR-LEAN.md) gives the sharp loss limit in probability for all constrained near-maximisers on positive patches.

9. [Gluing](PENALISED-GLUE-LEAN.md) transfers the loss limit to the unrestricted estimator on fixed positive interior patches, including convergence in expectation.

10. [Local risk bounds](PENALISED-EDGE-LEAN.md) control zeros and endpoints, completing the global expected risk theorem for the measurable estimator at fixed positive tolerance.

Run `lake build Penalised` and
`lake env lean oracle/lean/PenalisedTransferCheck.lean` from the project root.
