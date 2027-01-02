module

public import PseudoRegular.ThinVisit
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Real TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
variable {a d t N : ℝ}

theorem thinCost_levelBlock_integrable (h : IsBrownianReal W P) (r : Bool)
    (ha : 0 ≤ a) (hd : 0 < d) :
    Integrable (fun v => thinCost r 1 (levelBlock W v a d)) (volume.prod P) := by
  have hm := (levelCost_meas r hd).comp (brownianBlock_meas h a d)
  refine ((thinVisit_levelBlock_integrable h ha hd).const_mul (d^3/12+1)).mono'
    (hm.aestronglyMeasurable.congr (thinCost_levelBlock_ae h r a hd).symm) ?_
  filter_upwards [levelBlock_compact h a hd] with v hv
  rw [Real.norm_eq_abs, abs_of_nonneg (thinCost_nonneg zero_le_one hv)]
  exact thinCost_le_visit r zero_le_one hv (t := a) (fun _ ht => ht.1)

theorem thinCost_levelSet_integrable (h : IsBrownianReal W P) (r : Bool) (hd : 0 < d) :
    Integrable (fun v => thinCost r 1 (levelSet W v d)) (volume.prod P) := by
  simpa only [levelBlock_zero] using thinCost_levelBlock_integrable h r le_rfl hd

theorem thinCost_levelBlock_integral (h : IsBrownianReal W P) (r : Bool)
    (ha : 0 ≤ a) (hd : 0 < d) :
    (∫ v, thinCost r 1 (levelBlock W v a d) ∂volume.prod P) =
      ∫ v, levelCost r d v ∂volume.prod (P.map (windowMk h 0 d)) := by
  have hm := brownianBlock_law h ha hd
  rw [integral_congr_ae (thinCost_levelBlock_ae h r a hd), ← hm.map_eq,
    integral_map hm.measurable.aemeasurable (levelCost_meas r hd).aestronglyMeasurable]
  rfl

theorem thinCost_levelSet_integral (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (r : Bool) (hd : 0 < d) :
    (∫ v, thinCost r 1 (levelSet W v d) ∂volume.prod P) = d * thinRate W P r d := by
  rw [thinRate,mul_div_cancel₀ _ hd.ne']

/-- Lebesgue initial measure makes the integrated cost independent of the location. -/
theorem thinCost_levelBlock_shift (h : IsBrownianReal W P) (r : Bool)
    (ha : 0 ≤ a) (hd : 0 < d) :
    (∫ v, thinCost r 1 (levelBlock W v a d) ∂volume.prod P) = d * thinRate W P r d := by
  rw [thinCost_levelBlock_integral h r ha hd, ← thinCost_levelBlock_integral h r le_rfl hd]
  simpa only [levelBlock_zero] using thinCost_levelSet_integral W P r hd

theorem thinRate_nonneg (h : IsBrownianReal W P) (r : Bool) (hd : 0 < d) :
    0 ≤ thinRate W P r d := by
  refine div_nonneg (integral_nonneg_of_ae ?_) hd.le
  filter_upwards [levelSet_compact h hd] with v hv using thinCost_nonneg zero_le_one hv

theorem thinCost_levelBlock_bound (h : IsBrownianReal W P) (r : Bool)
    (ha : 0 ≤ a) (hd : 0 < d) :
    (∫ v, thinCost r 1 (levelBlock W v a d) ∂volume.prod P) ≤
      (d^3/12+1)*(visitBound W P*√d) := by
  have hm := (thinVisit_levelBlock_integrable h ha hd).const_mul (d^3/12+1)
  refine (integral_mono_ae (thinCost_levelBlock_integrable h r ha hd) hm ?_).trans ?_
  · filter_upwards [levelBlock_compact h a hd] with v hv
    exact thinCost_le_visit r zero_le_one hv (t := a) (fun _ ht => ht.1)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (thinVisit_levelBlock_integral h ha hd) (by positivity)

end OracleCount.PseudoRegular
