module
public import GridCounts.CostRanges
public import GridCounts.OscExample
import Mathlib.Tactic

/-! # Two grids for the quadratic density

For oracle/notes/ratio-one-general.md, §5, Step 1, (5.1).
Take the reflected pilot with bandwidth n^(-1/5). On each grid
one can take a nondegenerate window about 1/2 and actual minimizers.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

theorem quadratic_cost_one :
    ScaledCost quadraticDensity fifthBandwidth (floorPowerGrid (5/12)) (1/4) 1 0 (17/5) :=
  reflected_cost_one quadratic_smooth quadratic_positive quadratic_slope_lipschitz fifth_range
    (power_sample_regime (by norm_num) (by norm_num)) (by norm_num : (5:ℝ)/12 < 22/51)
    (.of_forall fun n => (floorPowerGrid_le _ n).2) (by norm_num) one_pos

theorem quadratic_cost_two :
    ScaledCost quadraticDensity fifthBandwidth (floorPowerGrid (3/5)) (1/4) 1 1 1 :=
  reflected_cost_two quadratic_smooth quadratic_positive quadratic_slope_lipschitz fifth_range
    (power_sample_regime (by norm_num) (by norm_num)) (by norm_num : (3:ℝ)/5 < 7/11)
    (.of_forall fun n => (floorPowerGrid_le _ n).2) (by norm_num) one_pos zero_le_one

theorem cost_example_window {d : ℝ} (hd : 1/3 < d) (hu : d ≤ 2/3) :
    ∀ᶠ n in atTop, let G := floorPowerGrid d n
    ∃ w : ℝ, 0 < w ∧ w ≤ 1/cubeTime n ∧ w ≤ 1/4 ∧
      ∀ F : ℝ → ℝ → ℝ, ∃ y k, y 0 = 1/2-w ∧ y k = 1/2+w ∧
        BestPath (latticeSites (1/2) (1/G)) F y k := by
  have hg := power_sample_regime hd hu
  have ht : Tendsto cubeTime atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hg.root,hg.size,hg.fine.eventually_ge_atTop 1,ht.eventually_ge_atTop 4]
    with n ht' hG hL h4
  intro G
  let m := ⌊G/cubeTime n⌋₊
  have hm : 0 < m := Nat.floor_pos.mpr hL
  have hg' : 0 < G := hG
  have hw : 1/G*(m:ℝ) ≤ 1/cubeTime n := by
    refine (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ G/cubeTime n))
      (by positivity : 0 ≤ 1/G)).trans_eq ?_
    field_simp
  have hp : 0 < 1/G*(m:ℝ) := by positivity
  refine ⟨_,hp,hw,hw.trans (one_div_le_one_div_of_le (by norm_num) h4),fun F => ?_⟩
  refine lattice_best_path F (by positivity) ⟨-(m:ℤ),?_⟩ ⟨m,?_⟩ (by linarith)
  · simp [sub_eq_add_neg]
  · simp

end OracleCount.GridCone
