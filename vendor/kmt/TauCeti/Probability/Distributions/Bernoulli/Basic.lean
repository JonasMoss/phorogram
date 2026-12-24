/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/Probability/Distributions/Bernoulli/Basic.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.FormalMultilinearSeries
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul

public section

noncomputable section

open MeasureTheory ProbabilityTheory

open scoped ProbabilityTheory unitInterval

namespace TauCeti

namespace Probability

/-- The real cast of a native Bernoulli variable has the corresponding real Bernoulli law. -/
theorem hasLaw_natCast_bernoulliMeasure (p : unitInterval) :
    HasLaw (Nat.cast : ℕ → ℝ) Ber((1 : ℝ), 0, p) Ber((1 : ℕ), 0, p) :=
  ⟨Measurable.of_discrete.aemeasurable, by simp [map_bernoulliMeasure]⟩

/-- A real-cast coordinate under a product of native Bernoulli laws has the corresponding real
Bernoulli law. -/
theorem hasLaw_cast_eval_bernoulliMeasure {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) (i : ι) :
    HasLaw (fun x : ι → ℕ ↦ (x i : ℝ)) Ber((1 : ℝ), 0, p i)
      (Measure.pi fun i : ι ↦ Ber((1 : ℕ), 0, p i)) := by
  simpa [Function.comp_def] using
    (hasLaw_natCast_bernoulliMeasure (p i)).comp
      (measurePreserving_eval (fun i : ι ↦ Ber((1 : ℕ), 0, p i)) i).hasLaw

/-- The mean of the real-valued Bernoulli law with success probability `p` is `p`. -/
@[simp]
theorem integral_id_bernoulliMeasure (p : I) :
    ∫ x, x ∂Ber((1 : ℝ), 0, p) = (p : ℝ) := by
  rw [integral_bernoulliMeasure]
  simp

/-- A real-valued Bernoulli random variable with success probability `p` has mean `p`. -/
-- This cannot be a simp lemma because `p` does not occur on the left-hand side.
theorem integral_of_hasLaw_bernoulliMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {p : I} (hX : HasLaw X Ber((1 : ℝ), 0, p) P) : P[X] = (p : ℝ) := by
  rw [hX.integral_eq, integral_id_bernoulliMeasure]

end Probability

end TauCeti

namespace ProbabilityTheory.HasLaw

open TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

end ProbabilityTheory.HasLaw
