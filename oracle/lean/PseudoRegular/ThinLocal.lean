module

public import PseudoRegular.ThinIntegral
public import PseudoRegular.DyadicPath
public import PriceLimit.MeanContactD
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Real TopologicalSpace
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
variable {a d N : ℝ}

/-- The law of a standard Brownian path on the unit interval. -/
def unitBrownianLaw : Measure Path := preLaw.map (windowMk canonical_brownian 0 1)

instance : IsProbabilityMeasure unitBrownianLaw := by
  have := (canonical_brownian.hasLaw_eval 0).isProbabilityMeasure
  unfold unitBrownianLaw
  infer_instance

theorem unitBrownianLaw_eq (h : IsBrownianReal W P) :
    P.map (brownianWindow W 0 1) = unitBrownianLaw := by
  rw [unitBrownianLaw,windowMk_unitLaw]
  exact window_unit_law h.toIsPreBrownianReal canonical_brownian.toIsPreBrownianReal
    (brownianWindow_meas h 0 1) (brownianWindow_meas canonical_brownian 0 1)
    (brownianWindow_unit h) (brownianWindow_unit canonical_brownian)

theorem unitBrownianLaw_mk (h : IsBrownianReal W P) :
    P.map (windowMk h 0 1) = unitBrownianLaw :=
  (windowMk_unitLaw h).trans (unitBrownianLaw_eq h)

/-- Time-normalized thinning cost of a continuous path. -/
def thinLocal (r : Bool) (N : ℝ) (X : Path) : ℝ :=
  (√N)⁻¹ * (N^3 * thinCost r (1/N^3) (pathZeros X))

/-- Mean local thinning cost from a prescribed starting height. -/
def thinMean (r : Bool) (N x : ℝ) : ℝ :=
  ∫ X, thinLocal r N (ContinuousMap.const I x + X) ∂unitBrownianLaw

theorem thinLocal_meas (r : Bool) (hN : 0 < N) : Measurable (thinLocal r N) :=
  measurable_const.mul (measurable_const.mul
    ((thinCost_meas r (by positivity : 0 ≤ 1/N^3)).comp pathZerosK_meas))

theorem thinMean_meas (r : Bool) (hN : 0 < N) : Measurable (thinMean r N) := by
  have hm : Measurable (fun p : ℝ × Path => ContinuousMap.const I p.1 + p.2) :=
    ContinuousMap.measurable_iff_eval.mpr fun u =>
      measurable_fst.add ((ContinuousMap.measurable_iff_eval.mp measurable_snd u))
  exact (((thinLocal_meas r hN).comp hm).stronglyMeasurable.integral_prod_right'
    (ν := unitBrownianLaw)).measurable

theorem thinLocal_nonneg (r : Bool) (hN : 0 < N) (X : Path) : 0 ≤ thinLocal r N X :=
  mul_nonneg (by positivity) (mul_nonneg (by positivity)
    (thinCost_nonneg (by positivity) (pathZeros_isCompact X)))

theorem thinMean_nonneg (r : Bool) (hN : 0 < N) (x : ℝ) : 0 ≤ thinMean r N x :=
  integral_nonneg fun _ => thinLocal_nonneg r hN _

theorem thinLocal_le (r : Bool) (hN : 0 < N) (X : Path) :
    thinLocal r N X ≤ (√N)⁻¹ * (N^3 * (1/12 + 1/N^3)) := by
  have he := thinCost_le_visit r (by positivity : 0 ≤ 1/N^3) (t := 0) (d := 1)
    (pathZeros_isCompact X) (by rw [zero_add]; exact pathZeros_subset X)
  unfold thinLocal
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he.trans ?_)
    (by positivity)) (by positivity)
  rw [one_pow]
  exact mul_le_of_le_one_right (by positivity) (thinVisit_le_one _)

theorem thinLocal_integrable (r : Bool) (hN : 0 < N) {Ψ : Type*} [MeasurableSpace Ψ]
    {μ : Measure Ψ} [IsFiniteMeasure μ] {F : Ψ → Path} (hm : Measurable F) :
    Integrable (fun v => thinLocal r N (F v)) μ :=
  (integrable_const _).mono' ((thinLocal_meas r hN).comp hm).aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (thinLocal_nonneg r hN _)]
      exact thinLocal_le r hN _)

theorem windowMk_scaled (h : IsBrownianReal W P) (ha : 0 ≤ a) (hd : 0 < d) :
    P.map (windowMk h a d) = unitBrownianLaw.map (fun X => √d • X) := by
  rw [windowMk_law h ha hd,unitBrownianLaw_eq h]

theorem levelK_scale (hs : 0 < d) (y : ℝ) (X : Path) :
    levelK (d*y,d • X) = levelK (y,X) := by
  ext t
  change (∃ u : I, d*y + d*X u = 0 ∧ u.val = t) ↔ ∃ u : I, y + X u = 0 ∧ u.val = t
  simp only [← mul_add, mul_eq_zero,hs.ne',false_or]

theorem levelCost_scale (r : Bool) (hN : 0 < N) (y : ℝ) (X : Path) :
    levelCost r N (√N*y,√N • X) = √N * thinLocal r N (ContinuousMap.const I y + X) := by
  have hs := sqrt_pos.mpr hN
  rw [levelCost,levelK_scale hs,thinLocal,mul_inv_cancel_left₀ hs.ne']
  rfl

theorem levelCost_integral_scale (r : Bool) (hN : 0 < N) (y : ℝ) :
    (∫ X, levelCost r N (√N*y,√N • X) ∂unitBrownianLaw) = √N * thinMean r N y := by
  simp_rw [levelCost_scale r hN]
  rw [integral_const_mul,thinMean]

/-- Integrating the normalized mean over starting heights gives exactly
the integrated cost per unit time. -/
theorem thinMean_integral (h : IsBrownianReal W P) (r : Bool) (hN : 0 < N) :
    ∫ x, thinMean r N x = thinRate W P r N := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have hm := brownianBlock_law h le_rfl hN
  have hi := (hm.integrable_comp (levelCost_meas r hN).aestronglyMeasurable).mp
    ((thinCost_levelBlock_integrable h r le_rfl hN).congr (thinCost_levelBlock_ae h r 0 hN))
  let f (y : ℝ) := ∫ X, levelCost r N (y,X) ∂P.map (windowMk h 0 N)
  have he : ∫ y, f y = N * thinRate W P r N := by
    rw [← thinCost_levelBlock_shift h r le_rfl hN,thinCost_levelBlock_integral h r le_rfl hN,
      integral_prod _ hi]
  have hf (y : ℝ) : f (√N*y) = √N * thinMean r N y := by
    have hfy : Measurable (fun X : Path => levelCost r N (√N*y,X)) :=
      (levelCost_meas r hN).comp (measurable_const.prodMk measurable_id)
    unfold f
    rw [windowMk_scaled h le_rfl hN, integral_map (by fun_prop) hfy.aestronglyMeasurable]
    exact levelCost_integral_scale r hN y
  have hs := sqrt_pos.mpr hN
  have ht := Measure.integral_comp_mul_left f √N
  simp_rw [hf] at ht
  rw [integral_const_mul,he,abs_of_pos (inv_pos.mpr hs),smul_eq_mul] at ht
  apply mul_left_cancel₀ hs.ne'
  rw [ht,← mul_assoc,← Real.sq_sqrt hN.le]
  rw [Real.sqrt_sq hs.le]
  field_simp

end OracleCount.PseudoRegular
