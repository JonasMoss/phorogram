/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/Probability/Moments/Basic.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.HausdorffDistance

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

/-- A measure admits an exponential moment at rate `0` if and only if it is finite: at rate `0` the
integrand is the constant `1`, whose integrability is finiteness of the measure. -/
theorem zero_mem_integrableExpSet_iff : (0 : ℝ) ∈ integrableExpSet X μ ↔ IsFiniteMeasure μ := by
  simp [integrableExpSet, integrable_const_iff_isFiniteMeasure]

end TauCeti

namespace ProbabilityTheory

end ProbabilityTheory

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

end TauCeti

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ι : Type*} {X : ι → Ω → ℝ}
  {t : ℝ}

/-- The moment-generating function of a finite sum of independent variables is the product of
their moment-generating functions, where only the members indexed by the sum need be a.e.
measurable. This weakens the measurability hypothesis of `ProbabilityTheory.iIndepFun.mgf_sum₀`. -/
theorem mgf_sum_of_aemeasurable (h_indep : iIndepFun X μ) {s : Finset ι}
    (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ) :
    mgf (fun ω => ∑ i ∈ s, X i ω) μ t = ∏ i ∈ s, mgf (X i) μ t := by
  have h := (h_indep.precomp Subtype.val_injective).mgf_sum₀ (t := t)
    (fun i : s => h_meas i i.property) Finset.univ
  rw [Finset.prod_coe_sort s (fun i => mgf (X i) μ t)] at h
  rw [← h]
  congr 1
  ext ω
  simp only [Finset.sum_apply]
  exact (Finset.sum_coe_sort s (fun i => X i ω)).symm

/-- A finite sum of independent variables with integrable exponentials has an integrable
exponential. This drops the measurability hypothesis of
`ProbabilityTheory.iIndepFun.integrable_exp_mul_sum`: for `t ≠ 0`, integrability of
`exp (t * X i)` already makes `X i` almost everywhere measurable. -/
theorem integrable_exp_mul_fun_sum (h_indep : iIndepFun X μ) {s : Finset ι}
    (h_int : ∀ i ∈ s, Integrable (fun ω => Real.exp (t * X i ω)) μ) :
    Integrable (fun ω => Real.exp (t * (∑ i ∈ s, X i ω))) μ := by
  have := h_indep.isProbabilityMeasure
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rw [← mgf_pos_iff, h_indep.mgf_sum_of_aemeasurable fun i hi ↦
    Real.aemeasurable_of_aemeasurable_exp_mul ht (h_int i hi).1.aemeasurable]
  exact Finset.prod_pos fun i hi => mgf_pos (h_int i hi)

end ProbabilityTheory.iIndepFun

namespace ProbabilityTheory

open Real

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

end ProbabilityTheory
