module
public import GridCounts.PriceBins
public import GridCounts.PriceUnitLaw
import Mathlib.Tactic

/-! # Gaussian count in a translated block

For oracle/notes/ratio-one-general.md §1, hypothesis (J). Shift
the height by its value at the first lattice site of the block.
-/

open Real Set MeasureTheory ProbabilityTheory Filter OracleCount.Penalised.Local
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone


def jumpBlock (k i : ℕ) (u β : ℝ) (p : Path × Path) : ℝ :=
  (leastBins (latticeSites 0 u)
    (fee (priceTrace (u*((i:ℝ)*k)) p) id (linePrice u β)) 0 (u*k) : ℝ)

end OracleCount.GridCone
