module

public import LineThreshold.Main

/-! # The n^{1/3} threshold for the number of bins on ℝ and [0,∞)

All bins count, also empty ones. `Likely μ P`: the event P n has probability tending to one for
samples of size n from μ. `MonoTails D f`: f is monotone for large |x| in D.

`line_not_enough`, `half_not_enough` (Main): for every density in H¹ and every l there is η > 0 such
that every histogram with at most l n^{1/3} bins has loss at least (1+η) times the least loss.
`line_enough`, `half_enough` (Main): for monotone tails and K_n/n^{1/3} → ∞, some histogram with at
most K_n bins has loss at most (1+δ) times the least loss.
`line_threshold_iff`, `half_threshold_iff` (Main): the equivalence. No moment has to be finite.

* `Basic`: the definitions, and `Setting`, which holds what both cases need.
* `Unit`, `Clip`, `Window`, `Few`: the lower bound, moved from the unit interval.
* `TailKnots`, `Ends`: about n^{1/3} fixed bins for a monotone tail and near 0.
* `Enough`: chains on a grid in the middle, the count of the bins, and the equivalence. -/
