module

public import PilotLower.Gain
public import PilotLower.Force
public import PilotLower.Block
public import PilotLower.Few
public import PilotLower.Windows
public import PilotLower.Sample
public import PilotLower.Charge
public import PilotLower.Active
public import PilotLower.Path
public import PilotLower.Levels
public import PilotLower.Deduce
public import PilotLower.Core
public import PilotLower.Main
public import PilotLower.Cv

/-! # The number of bins of a pilot on finer grids: the lower bound

Theorem 2(a) of `oracle/notes/grid-pilots.md`, for G ≤ E n^(3/4) and a density in H¹[0,1] that is
positive on [0,1] and not uniform. The least number of bins of a best fit to a pilot has order at
least n^(4/15) G^(1/5), if the slope of the pilot is close to f' in mean square and its random part is
described by one number for each block of length about n^(-1/3). For each δ > 0 the constant depends
on δ, and the bound fails with probability at most δ for large n.

* `pilot_lower_all`: one event for all pilots with |(p-f)'| ≤ r + a, both small in mean square.
* `pilot_lower_probability`: pilots that depend on the sample.
* `condS_lower`: condition (S), uniformly for n^(1/3) ≤ G ≤ E n^(3/4).
* `condS_order`, `condS_vs_oracle`: with Theorem 2(b), the counts of the pilot and of f have the same
  order.
* `kernel_order`, `kernel_vs_oracle`, `kernel_lower_all`: kernel pilots with b → 0 and n b³ → ∞.
* `cv_order`, `cv_both` (Cv): the same with a cross-validated bandwidth. -/
