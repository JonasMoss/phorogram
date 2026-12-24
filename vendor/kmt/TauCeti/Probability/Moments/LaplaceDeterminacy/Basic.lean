/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/Probability/Moments/LaplaceDeterminacy/Basic.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import TauCeti.Probability.Moments.Determinacy
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Moments.IntegrableExpMul

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

open scoped NNReal

namespace TauCeti

/-- The substitution `x ↦ e^{-x}`, which turns Laplace transforms into moments. -/
private def expNeg (x : ℝ≥0) : ℝ := Real.exp (-(x : ℝ))

@[simp]
private theorem expNeg_apply (x : ℝ≥0) : expNeg x = Real.exp (-(x : ℝ)) := rfl

private theorem measurable_expNeg : Measurable expNeg :=
  Real.continuous_exp.comp (NNReal.continuous_coe.neg) |>.measurable

private theorem injective_expNeg : Function.Injective expNeg := by
  intro x y hxy
  exact NNReal.coe_injective (neg_injective (Real.exp_injective hxy))

private theorem measurableEmbedding_expNeg : MeasurableEmbedding expNeg :=
  measurable_expNeg.measurableEmbedding injective_expNeg

private theorem abs_expNeg_le_one (x : ℝ≥0) : |expNeg x| ≤ 1 := by
  rw [expNeg_apply, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  simp

/-- The pushforward under `x ↦ e^{-x}` has a finite exponential moment: it is carried by `(0, 1]`,
so `e^{|y|}` is bounded on it. This is the hypothesis
`Measure.ext_of_forall_integral_pow_eq_of_exists_integrable_exp` consumes. -/
private theorem exists_integrable_exp_map_expNeg (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun y => Real.exp (a * |y|)) (μ.map expNeg) := by
  refine ⟨1, one_pos, ?_⟩
  have hmeas : AEStronglyMeasurable (fun y : ℝ => Real.exp (1 * |y|)) (μ.map expNeg) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
  rw [integrable_map_measure hmeas measurable_expNeg.aemeasurable]
  refine Integrable.mono' (integrable_const (Real.exp 1))
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_abs.comp
        (Real.continuous_exp.comp NNReal.continuous_coe.neg)))).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
  exact Real.exp_le_exp.mpr (abs_expNeg_le_one x)

/-- **A finite measure on `ℝ≥0` is determined by its Laplace transform at the natural numbers.**

Substituting `y = e^{-x}` turns the value at `n` into the `n`-th moment of the pushforward, which is
carried by `(0, 1]` and so is moment-determinate. -/
theorem Measure.ext_of_forall_integral_exp_neg_natCast_mul_eq {μ ν : Measure ℝ≥0}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ∀ n : ℕ, ∫ x, Real.exp (-(n : ℝ) * (x : ℝ)) ∂μ
      = ∫ x, Real.exp (-(n : ℝ) * (x : ℝ)) ∂ν) :
    μ = ν := by
  refine measurableEmbedding_expNeg.map_injective ?_
  refine Measure.ext_of_forall_integral_pow_eq_of_exists_integrable_exp
    (exists_integrable_exp_map_expNeg μ) (exists_integrable_exp_map_expNeg ν) fun n => ?_
  have hpow : ∀ (ρ : Measure ℝ≥0), ∫ y, y ^ n ∂(ρ.map expNeg)
      = ∫ x, Real.exp (-(n : ℝ) * (x : ℝ)) ∂ρ := by
    intro ρ
    have hpowmeas : AEStronglyMeasurable (fun y : ℝ => y ^ n) (ρ.map expNeg) :=
      (continuous_pow n).aestronglyMeasurable
    rw [integral_map measurable_expNeg.aemeasurable hpowmeas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [expNeg_apply, ← Real.exp_natCast_mul]
    ring_nf
  rw [hpow, hpow]
  exact h n

/-- **A finite measure on `ℝ≥0` is determined by its Laplace transform.** The convenience form
taking the hypothesis at every nonnegative real; the proof needs only the natural numbers, so
`Measure.ext_of_forall_integral_exp_neg_natCast_mul_eq` is the sharper statement. -/
theorem Measure.ext_of_forall_integral_exp_neg_mul_eq {μ ν : Measure ℝ≥0}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ∀ t : ℝ, 0 ≤ t →
      ∫ x, Real.exp (-t * (x : ℝ)) ∂μ = ∫ x, Real.exp (-t * (x : ℝ)) ∂ν) :
    μ = ν :=
  Measure.ext_of_forall_integral_exp_neg_natCast_mul_eq fun n => h n (Nat.cast_nonneg n)

end TauCeti
