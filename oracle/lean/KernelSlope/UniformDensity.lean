module
public import H1Counts.Public
import Mathlib.Tactic

/-! # Smooth probability densities have finite slope energy

For oracle/notes/ratio-one-general.md, §1. This gives the hypotheses
of the kernel series lemmas from the density assumptions on [0,1].
No smoothness of the extension outside [0,1] is required.
-/

open MeasureTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope

theorem smooth_h1_density {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) :
    H1Density f := by
  refine ⟨?_,?_,hp,?_⟩
  · apply ContDiffOn.absolutelyContinuousOnInterval
    rwa [uIcc_of_le zero_le_one]
  · have hc := hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    refine ((hc.pow 2).intervalIntegrable_of_Icc zero_le_one).congr_ae ?_
    rw [EventuallyEq,ae_restrict_iff' measurableSet_uIoc,uIoc_of_le zero_le_one]
    filter_upwards [Measure.ae_ne volume (1:ℝ)] with x hx ht
    rw [Pi.pow_apply,derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (ht.2.lt_of_ne hx))]
  · have h0 : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] f :=
      (ae_restrict_mem measurableSet_Ioc).mono (fun x hx => hp x (Ioc_subset_Icc_self hx))
    have hm := probReal_univ (μ := densLaw f)
    rw [measureReal_def,densLaw,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at hm
    rw [intervalIntegral.integral_of_le zero_le_one,integral_eq_lintegral_of_nonneg_ae h0
      ((hf.continuousOn.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)]
    exact hm

end OracleCount.KernelSlope
