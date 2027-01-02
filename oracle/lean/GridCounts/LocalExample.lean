module
public import GridCounts.LocalLimit
public import GridCounts.MixDensity
public import KernelSlope.UniformFifth
import Mathlib.Tactic

/-! # Two shrinking windows for the quadratic density

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Use smooth
cutoffs at one third and two thirds and bandwidth n^(-1/5).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope
open scoped ContDiff

theorem quadratic_local_windows (R : ℝ) (hR : 0 < R) :
    ∃ χ ψ, LocalCutoff (1/4) (1/3) χ ∧ LocalCutoff (1/4) (2/3) ψ ∧
      ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ψ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      idealGap (densLaw quadraticDensity) n
        (Icc (1/3-R/cubeTime n) (1/3+R/cubeTime n))
        (Icc (2/3-R/cubeTime n) (2/3+R/cubeTime n))
        (cutSlopes χ ψ (fifthBandwidth n) (1/3) (2/3)) ε := by
  have hz : (0:ℝ) < 1/4 := by norm_num
  obtain ⟨χ,hχ,hχ'⟩ := smooth_local_cutoff hz (1/3)
  obtain ⟨ψ,hψ,hψ'⟩ := smooth_local_cutoff hz (2/3)
  refine ⟨χ,ψ,hχ,hψ,hχ',hψ',fun ε he => ?_⟩
  filter_upwards [gaussian_local_windows quadratic_smooth.continuousOn quadratic_positive
    fifth_bandwidth.1 (local_bandwidth fifth_bandwidth.2) hz hR.le he] with n hn
  apply hn _ hχ hψ
  refine ⟨by norm_num,by norm_num,by norm_num,measurableSet_Icc,measurableSet_Icc,?_,?_⟩
  all_goals
    intro t ht
    exact abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩

end OracleCount.GridCone
