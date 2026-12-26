module

public import RegularSecond.LineValues.Main

/-! # What the limit point worker offers on ℝ and [0,∞)

* `LineValues.exists_values`: one density on Ω with compact support and f(0) > 0 for which the limit
  points of $\Phi_n$ fill $[0,2/\sqrt3]$, for every family in `lineFamilies Ω`. No hypothesis.
* `LineValues.value_slow`: $\Phi_{n+1}-\Phi_n\to0$ for every density with `LineH1 Ω f f'`.
* `LineValues.limit_points_mem`: the limit points of the gain lie in $[0,2/\sqrt3]$, from `GainValue`.
* `limit_points_line_of_gain`, `limit_points_line_of_formula`: `LimitPointsLine` from `GainValue`
  or from `FormulaLine`. -/
