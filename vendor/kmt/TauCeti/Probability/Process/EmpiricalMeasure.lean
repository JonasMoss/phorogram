/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/Probability/Process/EmpiricalMeasure.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.UniformOn
import all Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Portmanteau

public section

noncomputable section

open MeasureTheory

open scoped ENNReal Function NNReal

namespace TauCeti

namespace Probability

variable {α Ω E : Type*} [MeasurableSpace α] [MeasurableSpace Ω]

section FiniteFamily

variable {κ κ' : Type*} [Fintype κ] [Fintype κ']

/-- The empirical finite measure `(card κ)⁻¹ ∑ᵢ δ_{x i}` of a finite family `x : κ → α`.

Values are counted with multiplicity. For a nonempty index type this is a probability measure, the
one underlying `empiricalMeasureOfFintype`; for an empty family it is the zero measure. -/
def empiricalFiniteMeasure (x : κ → α) : FiniteMeasure α :=
  ⟨∑ i, ((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (x i), by
    refine ⟨?_⟩
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · simp
    · simp [ENNReal.mul_lt_top_iff, Fintype.card_pos]⟩

/-- The measure underlying an empirical finite measure is the normalized sum of its Dirac
masses. -/
@[simp]
theorem empiricalFiniteMeasure_toMeasure (x : κ → α) :
    (empiricalFiniteMeasure x : Measure α) =
      ∑ i, ((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (x i) :=
  (rfl)

/-- Evaluation of an empirical finite measure on a measurable set is its empirical frequency. -/
theorem empiricalFiniteMeasure_apply {x : κ → α} {s : Set α} (hs : MeasurableSet s) :
    (empiricalFiniteMeasure x : Measure α) s = ((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ *
      ∑ i, s.indicator (1 : α → ℝ≥0∞) (x i) := by
  rw [empiricalFiniteMeasure_toMeasure]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ hs, Finset.mul_sum]

/-- A nonempty family has an empirical probability measure. -/
instance isProbabilityMeasure_empiricalFiniteMeasure [Nonempty κ] (x : κ → α) :
    IsProbabilityMeasure (empiricalFiniteMeasure x : Measure α) := by
  refine ⟨?_⟩
  rw [empiricalFiniteMeasure_apply MeasurableSet.univ]
  have hκ0 : ((Fintype.card κ : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have hκtop : ((Fintype.card κ : ℕ) : ℝ≥0∞) ≠ ∞ := by simp
  simpa [mul_comm] using ENNReal.mul_inv_cancel hκ0 hκtop

end FiniteFamily

section FinitePopulation

variable {κ : Type*} [Fintype κ] [Nonempty κ]

/-- The empirical probability measure of a nonempty finite population `x : κ → α`.

Its underlying finite measure is `empiricalFiniteMeasure x`. Unlike `empiricalMeasure`, its
population can have an arbitrary nonempty finite index type rather than a natural-number
prefix. -/
def empiricalMeasureOfFintype (x : κ → α) : ProbabilityMeasure α :=
  ⟨empiricalFiniteMeasure x, inferInstance⟩

/-- The finite measure underlying a finite empirical population is its empirical finite
measure. -/
@[simp]
theorem toFiniteMeasure_empiricalMeasureOfFintype (x : κ → α) :
    (empiricalMeasureOfFintype x).toFiniteMeasure = empiricalFiniteMeasure x :=
  (rfl)

/-- Evaluation of a finite empirical population on a measurable set is its empirical
frequency. -/
theorem empiricalMeasureOfFintype_apply {x : κ → α} {s : Set α} (hs : MeasurableSet s) :
    (empiricalMeasureOfFintype x : Measure α) s = ((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ *
      ∑ i, s.indicator (1 : α → ℝ≥0∞) (x i) := by
  rw [← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    toFiniteMeasure_empiricalMeasureOfFintype, empiricalFiniteMeasure_apply hs]

end FinitePopulation

end Probability

end TauCeti
