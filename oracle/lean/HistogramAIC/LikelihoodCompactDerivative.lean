module
public import HistogramAIC.LikelihoodFixedBranch
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Tactic

/-! The integral of a spatial derivative for compactly supported Lipschitz tests.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Metric Set Filter MeasureTheory
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation

theorem compact_derivative {m : ℕ} {f : Sample m → ℝ} {K : ℝ≥0} {R : ℝ}
    (hf : LipschitzWith K f) (hs : ∀ X, R < ‖X‖ → f X = 0) (v : Sample m) :
    Integrable (fun X => fderiv ℝ f X v) volume ∧ (∫ X, fderiv ℝ f X v) = 0 := by
  let S := closedBall (0 : Sample m) (R+‖v‖)
  let b := S.indicator (fun _ => (K:ℝ)*‖v‖)
  have hi : Integrable b volume :=
    (integrableOn_const (measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
  have hc : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall 0 R)
    (fun X hx => hs X (by simpa [mem_closedBall] using hx))
  have hm : Measurable (fun X => fderiv ℝ f X v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_fderiv ℝ f)
  have h : Integrable (fun X => fderiv ℝ f X v) volume ∧
      HasDerivAt (fun t : ℝ => ∫ X, f (X+t • v)) (∫ X, fderiv ℝ f X v) 0 := by
    refine hasDerivAt_integral_of_dominated_loc_of_lip (F:=fun t : ℝ => fun X => f (X+t • v))
      (closedBall_mem_nhds (0:ℝ) zero_lt_one)
      (Eventually.of_forall fun t => (hf.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
      (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
      hm.aestronglyMeasurable (ae_of_all _ fun X => ?_) hi ?_
    · apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro t ht u hu
      by_cases hx : X ∈ S
      · simp only [b,indicator_of_mem hx,Real.coe_nnabs,abs_of_nonneg (by positivity : 0 ≤ (K:ℝ)*‖v‖)]
        apply (hf.dist_le_mul _ _).trans
        rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,dist_eq_norm]
        exact le_of_eq (by ring)
      · have hz (s : ℝ) (h : s ∈ closedBall (0:ℝ) 1) : f (X+s • v) = 0 := by
          apply hs
          simp only [S,mem_closedBall,dist_zero_right,not_le] at hx
          rw [mem_closedBall,dist_zero_right] at h
          have h' := norm_sub_le (X+s • v) (s • v)
          rw [add_sub_cancel_right,norm_smul] at h'
          nlinarith [norm_nonneg v]
        rw [hz t ht,hz u hu,dist_self]
        positivity
    · filter_upwards [hf.ae_differentiableAt (μ:=volume)] with X hx
      have hd := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add X
      simpa [Function.comp_def] using! (show DifferentiableAt ℝ f (X+(0:ℝ) • v) by simpa using hx).hasFDerivAt.comp_hasDerivAt 0 hd
  simp only [integral_add_right_eq_self] at h
  exact ⟨h.1,h.2.unique (hasDerivAt_const _ _)⟩

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation
