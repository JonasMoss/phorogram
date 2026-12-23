module

public import GridGeneral.Average
public import GridGeneral.Risk
public import GridGeneral.Count

/-! # Oracle histograms on grids with G ~ λ n^{1/3}

`grid_critical_risk` (Risk): n^{2/3} E min ‖H - f‖² → ∫ c(|f'|, f, 1/λ) for every density f in
H¹[0,1]. `grid_pilot_risk`: the same limit for histograms fitted to an accurate estimate.
`grid_critical_count` (Count): the least and the largest number of occupied bins, over n^{1/3}, tend
in mean to λ ∫ ψ(f'²/(λ³ f)) over {f' ≠ 0}, if {f = 0} has measure zero.

* `Basic`: the constant c, the lattice model and ψ.
* `Family`, `CellCost`, `CellLimit`, `Average`, `GridConstant`: the limit for blocks of m cells.
* `GridChain`, `BlockLower`, `EndErr`, `Risk`: every grid partition against the blocks.
* `Lattice`, `Ties`, `Psi`, `Model`: the lattice model, and ψ is in (0,1].
* `Fits`, `LongBins`, `LongProb`, `Windows`, `Sites`, `Flat`: the chance that a site is a knot.
* `KnotCount`, `Covered`, `FullSites`, `Count`: the sum over the sites. -/
