/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/Probability/Distributions/Affine.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Order.Monotone.Monovary
public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.Measure.WithDensity
public import TauCeti.Probability.Quantile
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Interval
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Probability.Independence.InfinitePi

public section

open MeasureTheory ProbabilityTheory Real Set

open scoped ENNReal

namespace TauCeti.Probability

variable {μ : Measure ℝ} {a b : ℝ}

/-- The affine map `x ↦ a + b * x` is measurable. -/
private theorem measurable_affine (a b : ℝ) : Measurable fun x : ℝ => a + b * x := by fun_prop

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- At a positive slope, the cdf of the affine image is the cdf of `μ` at the pulled-back point
`(x - a) / b`. -/
theorem cdf_map_affine_of_pos [IsProbabilityMeasure μ] (hb : 0 < b) (x : ℝ) :
    cdf (μ.map fun y => a + b * y) x = cdf μ ((x - a) / b) := by
  have hpre : (fun y => a + b * y) ⁻¹' Iic x = Iic ((x - a) / b) := by
    ext y
    simp only [mem_preimage, mem_Iic, le_div_iff₀ hb]
    constructor <;> intro h <;> linarith
  rw [Measure.cdf_map _ _ (measurable_affine a b).aemeasurable, hpre, cdf_eq_real]

/-- **Moment-generating function of an affine image.** `M_{a + bX}(t) = exp (a t) M_X(b t)`. -/
theorem mgf_id_map_affine (t : ℝ) :
    mgf id (μ.map fun x => a + b * x) t = exp (a * t) * mgf id μ (b * t) := by
  rw [mgf_map (measurable_affine a b).aemeasurable (by fun_prop), Function.id_comp,
    mgf_const_add, mgf_const_mul, mul_comm t a]
  rw [Function.id_def]

end TauCeti.Probability

namespace MeasureTheory.Measure

open scoped MeasureTheory

end MeasureTheory.Measure

namespace ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
  {X : ι → Ω → ℝ}

end ProbabilityTheory
