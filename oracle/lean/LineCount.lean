module

public import LineCount.Main
public import LineCount.Examples

/-! # The sharp number of bins and the Borel law on the line and on [0,∞)

Let f be a density in H¹(ℝ) with monotone tails and a finite moment of some positive order. With
probability tending to one there is a tolerance τ > 0 such that all fits within τ of the least loss
have m = (`countC` ∫(f|f'|)^{1/3} + o(1)) n^{2/3} occupied bins, and the shares of the bins with k
observations are close to the Borel masses in total variation (`line_count_law`). The least and the
greatest count are covered (`line_extreme_counts`). `half_count_law` is the result for [0,∞), where
f(0) > 0 is allowed. Events are measured by outer probability.

## Files

* `Basic`: definitions. The interval J is the line or [0,∞).
* `Contacts`, `Deficit`, `UnitLaw`: the law on [0,1] for partitions that are near optimal only
  between two knots close to 0 and 1.
* `Fits`, `Events`, `Cut`: one more knot at a fixed point costs o(n^{-2/3}).
* `Scale`, `Ends`, `Image`, `Window`: the law in a window [u,u+w].
* `Modulus`, `Mesh`, `PieceCount`, `FlatPiece`: at most C (nq)^{2/3} bins in mean in an interval of
  mass q where f is monotone and changes by a factor of at most two.
* `Levels`, `Exhaust`: the tails are cut where f is halved, and few bins meet them.
* `Main`: the theorems. -/
