module

public import Tolerance.Needed
public import Tolerance.Small
public import Tolerance.Order

/-! # The number of bins within a tolerance

f is a density in H¹[0,1] that is not uniform, O = C ∫ (f|f'|)^{2/3} is the limit of n^{2/3} times
the oracle loss, and G(l) is the limit of n^{2/3} times the least loss with at most l n^{1/3} bins.

* `needed_sure` (Needed): the least number of bins within δ n^{-2/3} of the oracle loss, divided by
  n^{1/3}, tends to `needL f δ`, the unique solution l of G(l) = O + δ.
* `needL_order` (Needed): this number has order Q^{6/5} δ^{-1/5} for small δ, with
  Q = ∫ |f'|^{2/3} f^{-1/6}, if Q is finite. `needL_slow`: if Q = ∞ it grows faster.
* `budget_strict` (Budget): G is strictly decreasing and above its limit O.
* `bins_place_all` (Budget): for every l, histograms with l n^{1/3} bins and nearly the least loss
  have a deterministic density of bins.
* `needed_small` (Small): for a tolerance τ far below n^{-2/3} the number of bins needed is at least
  of order min((n/τ)^{1/5}, n^{2/3}), and of order n^{2/3} for τ ≤ M n^{-7/3}. `few_bins_small`:
  the same for every histogram within τ of the oracle.
* `needed_small_order` (Order): if also f > 0 on [0,1], the order min((n/τ)^{1/5}, n^{2/3}) is right
  from both sides. The constant in the upper bound depends on the probability. -/
