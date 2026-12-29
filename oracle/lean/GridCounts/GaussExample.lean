module
public import GridCounts.GaussGridExample
public import GridCounts.GaussReflected
public import GridCounts.OscExample
import Mathlib.Tactic

/-! # Quadratic density on integer grids

For oracle/notes/ratio-one-general.md §5, (5.2). The window and law
from quadratic_gauss_grid have center 1/2, true slope 1 and natural
radius at most 1. Both total variation comparisons apply there.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

theorem quadratic_grid_tv {d : ℝ} (hd : 1/3 < d) (hu : d ≤ 2/3) :
    ReflectedGridTV quadraticDensity fifthBandwidth (floorPowerGrid d) (1/4) 1 1 :=
  reflected_grid_tv quadratic_smooth quadratic_positive quadratic_slope_lipschitz
    fifth_range (power_sample_regime hd hu) hu
    (.of_forall fun n => (floorPowerGrid_le d n).2) (by norm_num) zero_le_one one_pos

theorem quadratic_grid_tv_both :
    ReflectedGridTV quadraticDensity fifthBandwidth (floorPowerGrid (5/12)) (1/4) 1 1 ∧
    ReflectedGridTV quadraticDensity fifthBandwidth (floorPowerGrid (3/5)) (1/4) 1 1 :=
  ⟨quadratic_grid_tv (by norm_num) (by norm_num), quadratic_grid_tv (by norm_num) (by norm_num)⟩

end OracleCount.GridCone
