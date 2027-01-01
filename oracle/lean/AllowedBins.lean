module
public import AllowedBins.Example
public import AllowedBins.SparseMain

/-! # A constant price per bin

* `price_rate`: allowed sets of bins may depend on the sample. If their widths are at least
  a log n / n, their log variation is bounded per unit of cost, and one of them is a good
  approximation, then a high enough price gives mean loss O(n^(-2/3)) and O(n^(1/3)) bins on
  average. This holds for least squares when f is in H¹, and for likelihood when also f ≥ m > 0.
* `balanced_rate`: trees of cuts that leave a fixed share of the width on both sides.
* `finite_menu_rate`: finitely many fractions. Both the best tree and the best pruning of a fully
  grown tree.
* `linear_example`: the density 1/2 + x meets all hypotheses, and a measurable best tree exists.
* `sparse_fails` and `sparse_mean`: least squares fails at every fixed price when the least width is
  far below log n / n. `halving_fails` is the example with the density 1/2 + x. -/
