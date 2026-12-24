/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/MeasureTheory/Measure/WithDensity.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.Measure.Real
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.ContinuousAffineMap

public section

open MeasureTheory

open scoped ENNReal NNReal

namespace MeasurableEmbedding

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **A pulled-back weight is pushed forward along a measurable embedding.** Unlike
`MeasureTheory.Measure.map_withDensity_comp`, no measurability of the weight `g` is needed. -/
theorem map_withDensity_comp {μ : Measure α} {f : α → β}
    (hf : MeasurableEmbedding f) (g : β → ℝ≥0∞) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf.measurable hs, withDensity_apply _ (hf.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (hf.measurable hs), ← lintegral_indicator hs,
    hf.lintegral_map]
  exact lintegral_congr fun x ↦ Set.indicator_comp_right f

end MeasurableEmbedding

namespace MeasurableEquiv

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **A weight travels with the measure it weights.** Pushing `μ.withDensity f` forward along a
measurable equivalence `e` gives the pushforward of `μ` weighted by `f ∘ e.symm`. The weight `f`
is arbitrary; no measurability of it is required. -/
theorem map_withDensity (e : α ≃ᵐ β) (μ : Measure α) (f : α → ℝ≥0∞) :
    (μ.withDensity f).map e = (μ.map e).withDensity fun y => f (e.symm y) := by
  simpa [Function.comp_def] using e.measurableEmbedding.map_withDensity_comp (μ := μ) (f ∘ e.symm)

end MeasurableEquiv

namespace TauCeti.Probability

open Set

end TauCeti.Probability

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **Translating a weighted invariant measure translates its weight.** If `μ` is invariant under
right translation, then pushing `μ.withDensity f` forward along `x ↦ x + y` gives `μ` weighted by
`x ↦ f (x - y)`. This is how the location parameter of a location family on the line moves under
translation. -/
@[simp]
theorem map_add_right_withDensity {G : Type*} [MeasurableSpace G] [AddGroup G] [MeasurableAdd G]
    (μ : Measure G) [μ.IsAddRightInvariant] (f : G → ℝ≥0∞) (y : G) :
    (μ.withDensity f).map (· + y) = μ.withDensity fun x => f (x - y) := by
  rw [← MeasurableEquiv.coe_addRight y, MeasurableEquiv.map_withDensity]
  simp only [MeasurableEquiv.coe_addRight, MeasurableEquiv.symm_addRight, map_add_right_eq_self,
    sub_eq_add_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E]

end MeasureTheory.Measure

namespace MeasureTheory

end MeasureTheory

namespace TauCeti.MeasureTheory

open Set

variable {s : Set ℝ} {φ φ' : ℝ → ℝ} {f : ℝ → ℝ≥0∞}

/-- **Change of variables for a weighted Lebesgue measure on the real line.** If `φ` is injective
and differentiable on a measurable set `s`, then weighting Lebesgue measure on `s` by
`|φ' t| * f (φ t)` and pushing forward along `φ` gives Lebesgue measure on the image `φ '' s`
weighted by `f`.

This is the measure-level form of Mathlib's
`MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul`, and it carries a weight where
`MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar` has none: its one-dimensional instance
is the case `f = 1`. Unlike
`MeasurableEquiv.withDensity_ofReal_map_symm_apply_eq_integral_abs_deriv_mul`, it does not ask
`φ` to be injective off `s`, which is what a substitution on a half-line needs. The weight `f` is
arbitrary; no measurability of it is required. -/
theorem map_withDensity_abs_deriv_mul (hs : MeasurableSet s)
    (hφ' : ∀ x ∈ s, HasDerivWithinAt φ (φ' x) s x) (hinj : InjOn φ s) :
    ((volume.restrict s).withDensity fun t ↦ ENNReal.ofReal |φ' t| * f (φ t)).map φ =
      (volume.restrict (φ '' s)).withDensity f := by
  have hφ : AEMeasurable φ (volume.restrict s) :=
    ContinuousOn.aemeasurable (fun x hx ↦ (hφ' x hx).continuousWithinAt) hs
  ext A hA
  rw [Measure.map_apply_of_aemeasurable (hφ.mono_ac (withDensity_absolutelyContinuous _ _)) hA,
    withDensity_apply' _ _, withDensity_apply _ hA,
    ← lintegral_indicator₀ (hφ.nullMeasurableSet_preimage hA), ← lintegral_indicator hA,
    lintegral_image_eq_lintegral_abs_deriv_mul hs hφ' hinj]
  congr 1
  funext t
  by_cases ht : φ t ∈ A <;> simp [ht]

end TauCeti.MeasureTheory
