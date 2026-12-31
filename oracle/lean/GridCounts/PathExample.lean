module
public import GridCounts.PathPilot
public import GridCounts.MixDensity
public import KernelSlope.UniformFifth
import Mathlib.Tactic

/-! # The strong approximation for the quadratic density

For oracle/notes/ratio-one-general.md, §4, (4.1). The shrinking interval
is centred at one third and the bandwidth is n^(-1/5).
-/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open GeneralPilot
open KernelSlope
open scoped ContDiff

theorem quadratic_path_window (R : ℝ) (hR : 0 < R) :
    ∃ χ, LocalCutoff (1/4) (1/3) χ ∧ ContDiff ℝ ∞ χ ∧
      ∃ C > (0:ℝ), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        PilotWindow quadraticDensity n (1/3-R/cubeTime n) (1/3+R/cubeTime n)
          C ε (1/4) (fifthBandwidth n) (1/3) := by
  have hz : (0:ℝ) < 1/4 := by norm_num
  obtain ⟨χ,hχ,hχ'⟩ := smooth_local_cutoff hz (1/3)
  obtain ⟨C,hC,h⟩ := pilot_path_uniform quadratic_smooth quadratic_positive
    fifth_bandwidth.1 (local_bandwidth fifth_bandwidth.2)
  have ht : Tendsto cubeTime atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  refine ⟨χ,hχ,hχ',C,hC,fun ε he => ?_⟩
  filter_upwards [h hz hR.le he,ht.eventually_gt_atTop 0,
    (ht.const_div_atTop R).eventually (gt_mem_nhds hz)] with n hn ht' hsmall
  have hw : 0 < R/cubeTime n := by positivity
  exact hn (by norm_num) (by linarith) (by linarith) (by linarith) le_rfl le_rfl

end OracleCount.GridCone
