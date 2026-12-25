module

public import GridPilot.Slope

/-! # A pilot with a consistent slope finds the cuts of the oracle

Theorem 1 of `oracle/notes/grid-pilots.md`. The best histogram on a grid of G cells for a target g,
with heights from the sample, is compared with the one for the density f itself. If the total
variation of g - f tends to zero in probability, then for all best fits at once:

* `pilot_critical` (Main): G ~ λ n^(1/3). The two sets of cuts differ in o(m) places, m the number of
  bins of the oracle, and the ratio of the counts tends to one.
* `pilot_critical_limit`: both counts divided by G tend to ∫ψ(f'²/(λ³f)).
* `pilot_coarse`: G → ∞, G/n^(1/3) → 0 and f' ≠ 0 almost everywhere. Almost all grid points are cuts.
* `pilot_uniform`: the first statement is uniform over n^(1/3)/Λ ≤ G ≤ Λ n^(1/3) for some Λ → ∞.
* `slopeConsistent_of_integral` (Slope): ∫|g' - f'| → 0 in probability is enough.

The pilot may depend on the sample in any way, and need not be measurable in it.

* `Shift`: costs for the target f + e.
* `Tame`: most sites are tame. The bins of a fit are disjoint, so the bins on which g - f varies by
  more than 1/k times their length have total length at most k times the variation. This replaces the
  maximal inequality.
* `Robust`, `Window`: strict inequalities between costs on a window hold for f and for g together.
* `Long`: no long bins at points with f' ≠ 0.
* `Sites`: with probability close to one a site is a cut of all fits for which it is tame, or of none.
* `Coarse`: the same on coarser grids.
* `Share`: from one site to all sites, and from cuts to bins. -/
