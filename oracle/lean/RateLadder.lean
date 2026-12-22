module

public import RateLadder.Sublinear
public import RateLadder.Ladder
public import RateLadder.Regular

/-! # Lower bounds on occupied counts close to the sample size

Applications of the family bound `TailGen.counts`.

* `Sobolev`: smoothness, monotonicity and square integrable derivative for the family.
* `Mixture`, `Sublinear`: for every positive r n = o(n) one density with m⁻/r n → ∞, `no_sublinear_rate`.
* `Ladder`: order n/log_k n for every k ≥ 1, `ladder_counts`.
* `Regular`: the densities of `TailCounts.Examples` are smooth and in H¹(ℝ).

No upper bound on the counts is proved here. -/
