/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/Probability/Cdf/Density.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import TauCeti.Probability.Cdf
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

public section

open Filter MeasureTheory ProbabilityTheory Set

namespace TauCeti.Probability

variable {μ : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure μ]

/-- **The cdf increment of a law with a density.** For a law with nonnegative density `f`, the
increment of the cdf over `a..b` is the integral of the density over `a..b`. -/
theorem cdf_sub_cdf_eq_integral_of_eq_withDensity
    (hμ : μ = volume.withDensity fun t => ENNReal.ofReal (f t)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (a b : ℝ) :
    cdf μ b - cdf μ a = ∫ t in a..b, f t := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, ← this b a (le_of_not_ge hab), neg_sub]
  rw [← Measure.measureReal_Ioc_eq_cdf_sub μ hab, intervalIntegral.integral_of_le hab, hμ]
  exact MeasureTheory.measureReal_withDensity_ofReal
    (ae_restrict_of_ae hnn) nullMeasurableSet_Ioc hfm.restrict

/-- A real probability law with an everywhere positive density has a strictly increasing cdf. -/
theorem strictMono_cdf_of_eq_withDensity
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) (hfm : AEMeasurable f)
    (hpos : ∀ t, 0 < f t) : StrictMono (cdf μ) := by
  intro x y hxy
  have hnn := ae_of_all volume fun t ↦ (hpos t).le
  have hsupport : Function.support f = univ :=
    eq_univ_iff_forall.mpr fun t ↦ (hpos t).ne'
  rw [← sub_pos, cdf_sub_cdf_eq_integral_of_eq_withDensity hμ hfm hnn,
    intervalIntegral.integral_of_le hxy.le,
    setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_ae hnn)
      (MeasureTheory.integrable_of_eq_withDensity hμ hfm hnn).integrableOn,
    hsupport, univ_inter, Real.volume_Ioc, ENNReal.ofReal_pos]
  exact sub_pos.mpr hxy

private theorem cdf_eq_add_integral_of_eq_withDensity
    (hμ : μ = volume.withDensity fun t => ENNReal.ofReal (f t)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (c : ℝ) :
    ⇑(cdf μ) = fun s => cdf μ c + ∫ t in c..s, f t := by
  ext s
  rw [← cdf_sub_cdf_eq_integral_of_eq_withDensity hμ hfm hnn c s]
  ring

/-- The cdf of a law with a nonnegative density `f` has derivative `f t` at every point `t` where
the density is continuous. -/
theorem hasDerivAt_cdf_of_eq_withDensity
    (hμ : μ = volume.withDensity fun t => ENNReal.ofReal (f t)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) {t : ℝ} (hft : ContinuousAt f t) :
    HasDerivAt (cdf μ) (f t) t := by
  have hfi := MeasureTheory.integrable_of_eq_withDensity hμ hfm hnn
  rw [cdf_eq_add_integral_of_eq_withDensity hμ hfm hnn 0]
  exact (intervalIntegral.integral_hasDerivAt_right hfi.intervalIntegrable
    hfi.aestronglyMeasurable.stronglyMeasurableAtFilter hft).const_add _

end TauCeti.Probability
