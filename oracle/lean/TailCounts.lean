module

public import TailCounts.Cover
public import TailCounts.Examples
public import TailCounts.Attain

/-! # Sparse tails force more than n^{2/3} occupied bins

Lower bounds from section 2 of heavy-tail-counts.md, and the step from pilot error to oracle risk.

* `Line`, `Cover`: histograms on the whole line, the limiting counts, the exact split identity.
* `Force`, `Centres`: accurate centres forbid long bins, and k of them force k occupied bins.
* `Variance`, `Hits`, `Good`: at least half of the centres are accurate with high probability.
* `Chains`, `Finite`, `Main`: the bound at fixed n and its limit, `tail_counts`.
* `Family`, `Examples`: orders n^{1/p} for every p > 1, and n/log n.
* `Attain`: the attainment inequality and the transfer of an assumed oracle limit.

No upper bound on the counts is proved here. -/
