# Lean status of the minimum-residual histogram

The [working proof](notes/intrinsic-histogram.md) concerns a concrete histogram
on the interval or line. Lean verifies parts of the argument, culminating in
a **conditional** transfer of the sharp risk. It does not yet prove the
end-to-end statistical result. Run from the repository root with its pinned
Lean and mathlib v4.37.1 setup.

~~~sh
lake build Intrinsic
lake env lean oracle/lean/IntrinsicCheck.lean
~~~

The second command audits 13 theorems in namespace
OracleCount.Intrinsic. They use only propext, Classical.choice and Quot.sound.

## What is checked

- [Selection](lean/Intrinsic/Selection.lean) verifies the ordered-pair score
  computed from counts and two moments, the comparison with another resolution,
  and the equivalence of minimizing the residual and jointly optimizing a slope
  on a normalized block.
- [Blocks](lean/Intrinsic/Blocks.lean) integrates squared affine error on a real
  interval. It bounds the summed squared error from averaging a line on $s$
  equal pieces by $1/s^2$ times its squared norm.
- [Geometry](lean/Intrinsic/Geometry.lean) proves the missing-component bound
  by duality for arbitrary orthogonally complemented real Hilbert subspaces.
  If $P$ projects onto trends, $Q$ onto mandatory subblock constants and
  $\|(I-Q)y\|\le a\|y\|$ on trends, the residual minimizer $H$ satisfies
  $$(1-a)\|H-f\|\le\|C-f\|+2\|(I-P)f\|+\|Q(H-f)\|.$$
  Here $C$ denotes a comparison histogram, distinct from the Brownian constant.
- [Risk](lean/Intrinsic.lean) proves selection_limit from a score fluctuation
  bound and comparator rates. It proves leakage_limit from a vanishing second
  moment of $a$ and a bounded second moment of scaled oracle loss.
  Theorem sharp_risk uses [risk_transfer](lean/TailCounts/Attain.lean).
  It allows random $P,Q,a$ and assumes $0\le a\le1/2$, the geometric condition,
  the two optimality comparisons, integrability, a scaled oracle limit $\ell$
  and vanishing scaled expectations of
  $$a^2\|C-f\|^2,\qquad\|(I-P)f\|^2,\qquad\|Q(H-f)\|^2.$$
  It concludes that the scaled expected loss of $H$ tends to $\ell$.

## What remains

The [manuscript](note/histograms.tex) gives the oracle normalization
$r_n=n^{2/3}$ and $\ell=C_{\rm Br}\int |ff'|^{2/3}$, with simulation
estimate $C_{\rm Br}\approx0.219$. The limit concerns empirical-mass
histograms allowed to choose arbitrary intervals after sampling.

Applying the formal results requires instantiating the concrete sample
and selected spaces in $L^2$, including the blockwise-to-global angle
bound, measurable choices, the mass identity and the optimality inequalities.
It also requires the pair statistic moment estimates, Sobolev approximation,
the selected-scale and nested-grid noise estimates, and the constrained
oracle limit with moment control. The Brownian localization behind that
last input remains a separate formalization task. No Lean statement here
certifies the floating-point solver or the simulation estimate.
