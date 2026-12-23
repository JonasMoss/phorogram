module

public import EqualSpacing.Main

/-! # Equally spaced times are best for the maximum of Brownian motion

F(g_1, ..., g_m) = `meanMax g` is the expected maximum of Brownian motion at the times
0, g_1, ..., g_1 + ... + g_m. The proof follows sections 1 and 2 of `oracle/notes/equal-spacing.md`.

* `equal_spacing` (Main): for periodic gaps and a geometric number of steps, the mean of F over
  the starting points is at most the value for equal gaps with the same mean.
* `summable_meanMax` (Main): the sums in it converge.
* `swept_le` (Swept): the same for the mean length of (B - S_0) ∪ ... ∪ (B - S_m), for every
  measurable set B of finite length. -/
