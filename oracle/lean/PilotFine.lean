module

public import PilotFine.Slope
public import PilotFine.LevelPilot
public import PilotFine.Visited
public import PilotFine.Upper
public import PilotFine.Main
public import PilotFine.Kernel

/-! # The number of bins of a pilot on finer grids: the upper bound

Theorem 2(b) of `oracle/notes/grid-pilots.md`, for n^(1/3) ≤ G ≤ E n^(3/4) and a density in H¹[0,1]
that is positive on [0,1]. The largest number of bins of a best fit to a pilot has order at most
n^(4/15) G^(1/5). Only the size of the slope of the pilot matters. It need not be close to f'.

* `pilot_upper_all`, `pilot_upper` (Main): one variable bounds the counts of all pilots with
  |(p-f)'| ≤ r + a, a constant on dyadic blocks of length about n^(-1/3), and its mean has that order.
* `pilot_upper_probability`: pilots that depend on the sample.
* `pilot_vs_oracle`: at most a constant times the least count of the oracle.
* `condS_upper`, `kernel_upper` (Kernel): condition (S), and kernel pilots with b → 0, n b³ ≥ a > 0. -/
