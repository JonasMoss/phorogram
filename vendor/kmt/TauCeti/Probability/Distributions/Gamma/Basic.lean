/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/Probability/Distributions/Gamma/Basic.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Order.Filter.CountableSeparatingOn
import Mathlib.Probability.CDF
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.HasLaw
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.UniformOn
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

public section

open MeasureTheory ProbabilityTheory Real Set

open scoped MeasureTheory Topology

namespace TauCeti.Probability

variable {a r : ℝ}

/-- A gamma measure is almost everywhere strictly positive, for all parameter values. -/
theorem ae_pos_gammaMeasure (a r : ℝ) :
    ∀ᵐ x ∂gammaMeasure a r, 0 < x := by
  rw [gammaMeasure, ae_withDensity_iff (Probability.measurable_gammaPDF a r)]
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx hpdf
  by_contra hxpos
  exact hpdf (gammaPDF_of_neg (lt_of_le_of_ne (le_of_not_gt hxpos) hx))

/-- The gamma law is its density against Lebesgue measure on the open positive half-line: the
density vanishes below the origin, and the origin itself is null. -/
theorem gammaMeasure_eq_withDensity_restrict_Ioi (a r : ℝ) :
    gammaMeasure a r = (volume.restrict (Ioi (0 : ℝ))).withDensity (gammaPDF a r) := by
  have hae : ∀ᵐ x ∂gammaMeasure a r, x ∈ Ioi (0 : ℝ) := ae_pos_gammaMeasure a r
  rw [← restrict_withDensity measurableSet_Ioi, ← gammaMeasure,
    Measure.restrict_eq_self_of_ae_mem hae]

/-- Scaling a gamma density by `c > 0` divides its rate by `c`: the two densities differ by the
Jacobian factor `c`. -/
private lemma ofReal_mul_gammaPDF_const_mul {c : ℝ} (hc : 0 < c) (x : ℝ) :
    ENNReal.ofReal c * gammaPDF a (r / c) (c * x) = gammaPDF a r x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg (by positivity : (0 : ℝ) ≤ c * x),
      ← ENNReal.ofReal_mul hc.le]
    congr 1
    by_cases hGa : Real.Gamma a = 0
    · simp [hGa]
    have hca := (Real.rpow_pos_of_pos hc a).ne'
    have hrate : r / c * (c * x) = r * x := by field_simp
    rw [Real.mul_rpow hc.le hx, Real.div_rpow_of_pos_right hc r a,
      hrate, Real.rpow_sub hc a 1, Real.rpow_one]
    field_simp
  · rw [gammaPDF_of_neg hx, gammaPDF_of_neg (mul_neg_of_pos_of_neg hc hx), mul_zero]

/-- Scaling a gamma variable by `c > 0` divides its rate by `c`. -/
@[simp]
theorem gammaMeasure_map_const_mul {c : ℝ} (hc : 0 < c) :
    (gammaMeasure a r).map (c * ·) = gammaMeasure a (r / c) := by
  have hT : Measurable fun x : ℝ ↦ c * x := measurable_const_mul c
  ext s hs
  rw [Measure.map_apply hT hs, gammaMeasure, gammaMeasure, withDensity_apply _ (hT hs),
    withDensity_apply _ hs]
  calc ∫⁻ x in (c * ·) ⁻¹' s, gammaPDF a r x
      = ∫⁻ x in (c * ·) ⁻¹' s, ENNReal.ofReal c * gammaPDF a (r / c) (c * x) := by
        simp_rw [ofReal_mul_gammaPDF_const_mul hc]
    _ = ENNReal.ofReal c * ∫⁻ x in (c * ·) ⁻¹' s, gammaPDF a (r / c) (c * x) :=
        lintegral_const_mul _ ((Probability.measurable_gammaPDF a (r / c)).comp hT)
    _ = ENNReal.ofReal c * ∫⁻ y in s, gammaPDF a (r / c) y ∂(volume.map (c * ·)) := by
        rw [setLIntegral_map hs (Probability.measurable_gammaPDF a (r / c)) hT]
    _ = ∫⁻ y in s, gammaPDF a (r / c) y := by
        rw [Real.map_volume_mul_left hc.ne', setLIntegral_smul_measure, smul_eq_mul, ← mul_assoc,
          ← ENNReal.ofReal_mul hc.le, abs_of_pos (inv_pos.mpr hc), mul_inv_cancel₀ hc.ne',
          ENNReal.ofReal_one, one_mul]

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

open MeasureTheory TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {a r : ℝ}

end ProbabilityTheory.HasLaw

namespace TauCeti.Probability

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
  {a r : ℝ}

end TauCeti.Probability
