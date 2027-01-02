module

public import SharpRisk.FewBins
public import SharpRisk.KnotPilot
public import SharpRisk.Shares

/-! # The sharp risk of oracle histograms on [0,1]

`sharp_oracle_risk` (Main): n^{2/3} E min ‖H - f‖² → C ∫ (f |f'|)^{2/3} for every density f in
H¹[0,1], with one constant C > 0. `pilot_sharp_risk` and `data_driven_sharp` (Pilot): the same limit
for histograms fitted to an accurate estimate, and for one rule computed from the sample.

* `Basic`, `Model`, `Constant`: chains, the Gaussian grid problem, the constant and its scaling.
* `Squares`, `Interior`, `Ends`, `Compare`: every partition against partitions with knots on a mesh.
* `Window`, `Errors`: the count errors in that comparison are small on average.
* `Weak`, `Scales`, `BlockBias`, `BlockCounts`, `BlockLimit`, `Average`: the limit for a fixed mesh.
* `Joining`, `UpperBound`, `LowerParts`, `LowerBound`: the two bounds.
* `GridStep`, `GridRisk`: every grid with G/n^{1/3} → ∞ has the same sharp risk (`grid_sharp_risk`).
* `FewBins`: one rule from the sample with at most ω n^{1/3} bins and the sharp risk
  (`few_bins_sharp`), and the number of bins needed for a tolerance (`binsNeeded_small`).
* `KnotStep`, `KnotRisk`, `KnotPilot`: one error bound for all sets of allowed knots without a gap
  longer than o(n^{-1/3}), and for all fits to an accurate pilot (`knots_uniform`, `any_knots`).
* `MassVar`, `LinearBlock`, `Positive`: the constant is positive.
* `Shares`: one third of the constant is bias and two thirds are noise (`cost_shares`).

The proof is written out in `oracle/notes/sharp-risk-lean.md`. -/
