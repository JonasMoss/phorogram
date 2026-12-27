# Penalised least squares with a minimum bin width

The [Lean library](lean/Penalised.lean) proves a two-sided mean risk rate on every
nonconstant $H^1[0,1]$ density, an upper bound including the uniform density,
and an independent DKW–Massart inequality for empirical bins. The
[sharp global MISE theorem](PENALISED-EDGE-LEAN.md) identifies the exact limiting constant. For faster shrinking widths and density-power loss see
[global first-order optimal prices](PENALISED-ATTAINED-LEAN.md) and
[expected short-bin risk](PENALISED-MARKED-LEAN.md).
For the proposed second-order price see [Gaussian grid rigidity and
conditional phase prediction](PENALISED-RIGIDITY-LEAN.md).
See [Brownian limits and critical prices](PENALISED-LOCAL-LEAN.md) for the local results.
See [empirical transfer](PENALISED-TRANSFER-LEAN.md) for the conditional sharp constant.
See [gluing and fixed-patch risk](PENALISED-GLUE-LEAN.md) for the original global estimator.
See [empirical block risk](PENALISED-ERROR-LEAN.md) for constrained near-maximisers.
See [Brownian block sums](PENALISED-SUM-LEAN.md) for the mean-square limits.
See [boundary insertion](PENALISED-BOUNDARY-LEAN.md) for the deterministic score and squared-distance bound.
See [clock freezing](PENALISED-CLOCK-LEAN.md) for the positive-patch coupling.

## Model

Use $n$ iid observations from $f$ on $[0,1]$. The density is absolutely
continuous with square-integrable derivative. It may vanish on any closed
set compatible with those conditions. For every finite partition into real
bins of length at least $w$, let $p_I=N_I/n$ and $g_I=p_I/|I|$.
Bins are left-closed and right-open. The sample law gives zero probability
to the endpoint 1. Counts use the same convention even for data-dependent cuts.

The [total score](lean/Penalised/Basic.lean) to maximise is
$$
 S(B)=n\sum_{I\in B}|I|g_I^2-\lambda\sum_{I\in B}g_I(1-p_I).
$$
A near-fit satisfies $S(C)\le S(B)+\delta$ for **all** valid $C$.
This is the power-one score up to a constant. The weight is the empirical
variance penalty. A plain price per bin defines a different rule.

## Verified statements

Let $L_n=\int_0^1(\hat f_n-f)^2$ and $J=\int_0^1 |f'|^2$.

* [h1_mise_bound](lean/Penalised/Rate.lean) gives constants $A\ge0$ and
  $\epsilon>0$ depending only on $f$. For $n\ge2$, $0<w\le\epsilon$,
  $nw\ge1$, $\lambda\ge0$ and any almost surely valid near-fit with
  measurable realised loss, $L_n$ is integrable and
  $$
  E L_n\le 8w^2J + \frac{2(A+\lambda)}{nw}+\frac{2\delta}{n}.
  $$
  In Lean the energy uses the derivative restricted to $(0,1]$, which
  agrees almost everywhere with the derivative on the integration interval.
* [h1_expected_rate](lean/Penalised/Rate.lean) assumes $n^{1/3}w_n\to c>0$.
  For any fixed $T\ge0$, eventually both moments of orders one and two of
  $n^{2/3}L_n$ are bounded by a common constant, simultaneously over
  nonnegative prices and deficits with $\lambda+w_n\delta\le T$, and all
  such near-fits. [RiskBounds.tail](lean/Penalised/Estimator.lean) bounds
  the absolute tail expectation above $t>0$ by the second-moment bound
  divided by $t$. These are rate bounds, so even a deficit of order $1/w_n$
  is allowed. Preserving a leading constant is a stronger requirement.
* [h1_mise_order](lean/Penalised/Order.lean) adds nonconstancy on $[0,1]$
  and proves $0<m\le n^{2/3}E L_n\le M$ eventually with the same budget.
  The [stronger oracle](lean/SharpRisk/Main.lean) sees both the sample and
  the truth. Its limiting scaled mean is a positive constant times
  $\int(f|f'|)^{2/3}$. [factor_pos](lean/Penalised/Positive.lean) proves
  positivity by showing that vanishing of this integral would force
  $(f^2)'=0$ almost everywhere, hence $f$ constant.
* [estimator_order](lean/Penalised/Order.lean) gives the two-sided result
  directly for a sample-only estimator at any fixed nonnegative price and
  fixed positive tolerance. [estimator_rate](lean/Penalised/Estimator.lean)
  also applies to uniform densities. The selection is noncomputable.
  Neither assumes an optimiser exists.

## Proof structure

1. [Refine](lean/Penalised/Refine.lean) subdivides each bin to lengths in
   $[w,2w]$ and proves conservation of masses and integrals.
   [Comparison](lean/Penalised/Comparison.lean) identifies the energy
   gain with the integrated squared change in the empirical histogram.
   Near-optimality and $0\le W_1\le 1/w$ bound this change.
2. [Bias](lean/Penalised/Bias.lean) uses the Sobolev bound on each child
   and sums the derivative energy once. [Noise](lean/Penalised/Noise.lean)
   assigns each child to a distinct deterministic cell by its left endpoint.
   A window of length at most $3w$ covers it. The existing
   [window_pairs](lean/SharpRisk/Window.lean) theorem controls fourth moments
   on all subintervals of each window. This local estimate is why the risk
   bound has no logarithmic loss. [Moment](lean/Penalised/Moment.lean)
   integrates the resulting common envelope.
3. [Countable](lean/Penalised/Countable.lean) rounds interior cuts down to
   multiples of $w/G$ and fixes the endpoints. This preserves even saturated
   spacings and eventually preserves the bin of every observation.
   [Select](lean/Penalised/Select.lean) chooses the first acceptable member
   of a countable family. The index is measurable.
4. [DKW](lean/Penalised/DKW.lean) independently imports the
   [pinned proof](../vendor/kmt/README.md). For any iid real law, including
   atoms, the CDF discrepancy satisfies $P(D_n>\eta)\le 2e^{-2n\eta^2}$
   and $E D_n^2\le1/n$. All half-open interval discrepancies are bounded
   by $2D_n$ simultaneously. The global DKW bound alone would lose a power
   of $w$ in the risk estimate.

## Reproduction

Use Lean and mathlib v4.37.1. From the repository root with the pinned
dependencies available run

    lake build Penalised
    lake env lean oracle/lean/PenalisedCheck.lean

The [audit](lean/PenalisedCheck.lean) prints the main statements and axioms,
checks the law $f(x)=2x$ at $w_n=n^{-1/3}$, price 2 and tolerance 1,
and checks the convention for an observation on a split. The default
Lake target and dependency pins are unchanged.
