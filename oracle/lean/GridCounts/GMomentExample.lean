module
public import GridCounts.GMomentReflected
public import GridCounts.GaussExample
import Mathlib.Tactic

/-! # Mean counts for the quadratic density

For oracle/notes/ratio-one-general.md §5, Step 2, (5.3). At the
nonempty grids of quadratic_gauss_grid, the true slope equals the
threshold one. The price multiplier ranges from zero through 1/2.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

theorem quadratic_means {d : ℝ} (hd : 1/3 < d) (hu : d < 7/11) :
    ReflectedMeans quadraticDensity fifthBandwidth (floorPowerGrid d) (1/4) 1 1 1 :=
  reflected_means quadratic_smooth quadratic_positive quadratic_slope_lipschitz
    (power_sample_regime hd (by linarith)) hu (.of_forall fun n => (floorPowerGrid_le d n).2)
    fifth_range (by norm_num) zero_le_one one_pos zero_le_one

theorem quadratic_means_both :
    ReflectedMeans quadraticDensity fifthBandwidth (floorPowerGrid (5/12)) (1/4) 1 1 1 ∧
    ReflectedMeans quadraticDensity fifthBandwidth (floorPowerGrid (3/5)) (1/4) 1 1 1 :=
  ⟨quadratic_means (by norm_num) (by norm_num),quadratic_means (by norm_num) (by norm_num)⟩

end OracleCount.GridCone
