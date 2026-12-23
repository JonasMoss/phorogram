module

public import GridGeneral.Average
public import GridGeneral.Risk
public import GridGeneral.Count
public import GridGeneral.PlacedDual
public import GridGeneral.PlacedSample
public import GridGeneral.PlacedWeight
public import GridGeneral.BestMain

/-! # Oracle histograms on grids with G ~ λ n^{1/3}

`grid_critical_risk` (Risk): n^{2/3} E min ‖H - f‖² → ∫ c(|f'|, f, 1/λ) for every density f in
H¹[0,1]. `grid_pilot_risk`: the same limit for histograms fitted to an accurate estimate.
`grid_critical_count` (Count): the least and the largest number of occupied bins, over n^{1/3}, tend
in mean to λ ∫ ψ(f'²/(λ³ f)) over {f' ≠ 0}, if {f = 0} has measure zero.

Nonuniform grids: `placed_critical_risk` (PlacedLimit). If the grid points have density ρ ≥ c > 0,
the limit of the risk is ∫ c(|f'|, f, 1/(λρ)). `placed_optimal` (PlacedDual): a certificate that a
placement is the best one. `placed_risk_indep` (PlacedSample): the same limit for a density ρ
estimated from an independent sample. `score_placement` (PlacedWeight): ρ from f^{1/3}|f'|^{2/3}.

The best placement: `best_placement` (BestMain). The density ρ that minimizes the limit for a given λ
exists, is unique almost everywhere, and has the form θ(x) R(f(x)/μ)/λ with θ = (f'²/f)^{1/3}.
`sharpC_lt_phi` (BestStrict): a mesh always costs more than free knots.

* `Basic`: the constant c, the lattice model and ψ.
* `Family`, `CellCost`, `CellLimit`, `Average`, `GridConstant`: the limit for blocks of m cells.
* `GridChain`, `BlockLower`, `EndErr`, `Risk`: every grid partition against the blocks.
* `Lattice`, `Ties`, `Psi`, `Model`: the lattice model, and ψ is in (0,1].
* `Fits`, `LongBins`, `LongProb`, `Windows`, `Sites`, `Flat`: the chance that a site is a knot.
* `KnotCount`, `Covered`, `FullSites`, `Count`: the sum over the sites.
* `Placed*`: grids with a density of points.
* `Best*`: the best density of points. -/
