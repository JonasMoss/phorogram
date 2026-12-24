/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/Probability/Distributions/Binomial/Basic.lean, reduced to the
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
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Bernoulli.Basic

public section

noncomputable section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

namespace TauCeti

namespace Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem charFun_map_cast_binomial_aux (n : ℕ) (p : unitInterval) (t : ℝ) :
    charFun Bin(ℝ, n, p) t =
      ∑ k ∈ Finset.Iic n, (n.choose k : ℂ) * (p : ℂ) ^ k * (1 - p : ℂ) ^ (n - k) *
        Complex.exp (((k : ℝ) * t) * Complex.I) := by
  rw [charFun_apply, integral_map_cast_binomial]
  simp only [Real.inner_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.real_smul]
  push_cast
  ring

/-- The characteristic function of the real-valued binomial law. -/
theorem charFun_map_cast_binomial (n : ℕ) (p : unitInterval) (t : ℝ) :
    charFun Bin(ℝ, n, p) t =
      (1 - (p : ℂ) + (p : ℂ) * Complex.exp (Complex.I * t)) ^ n := by
  rw [charFun_map_cast_binomial_aux, ← n.range_succ_eq_Iic]
  calc
    _ = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) *
        ((p : ℂ) * Complex.exp (Complex.I * t)) ^ k * (1 - p : ℂ) ^ (n - k) := by
      apply Finset.sum_congr rfl
      intro k _
      have hexp : Complex.exp (((k : ℝ) * t) * Complex.I) =
          Complex.exp (Complex.I * t) ^ k := by
        rw [← Complex.exp_natCast_mul]
        congr 1
        push_cast
        ring
      rw [hexp, mul_pow]
      ring
    _ = ((p : ℂ) * Complex.exp (Complex.I * t) + (1 - p : ℂ)) ^ n := by
      simpa only [Nat.cast_choose, nsmul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using
        (add_pow ((p : ℂ) * Complex.exp (Complex.I * t)) (1 - p : ℂ) n).symm
    _ = (1 - (p : ℂ) + (p : ℂ) * Complex.exp (Complex.I * t)) ^ n := by ring

/-- A finite sum of independent Bernoulli variables with common success probability `p` has the
native binomial law, with as many trials as the index type has elements. -/
theorem iIndepFun.hasLaw_sum_bernoulli {ι : Type*} [Fintype ι] {p : unitInterval} {X : ι → Ω → ℕ}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) Ber((1 : ℕ), 0, p) P) :
    HasLaw (fun ω ↦ ∑ i, X i ω) Bin(Fintype.card ι, p) P := by
  -- `Bin(ℝ, n, p)` is *notation* for `Bin(n, p).map (Nat.cast : ℕ → ℝ)`, not a wrapper
  -- definition, so the `map_eq` field of `hnatCast` is a syntactic identity rather than an
  -- unfolding; stating it as a standalone lemma is a syntactic tautology.
  have hcast (i : ι) :
      HasLaw (fun ω ↦ (X i ω : ℝ)) Bin(ℝ, 1, p) P := by
    have hnatCast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, 1, p) Bin(1, p) :=
      ⟨Measurable.of_discrete.aemeasurable, rfl⟩
    have hi := hX i
    rw [← binomial_one_eq_bernoulliMeasure] at hi
    simpa [Function.comp_def] using hnatCast.comp hi
  have hindepCast : iIndepFun (fun i ω ↦ (X i ω : ℝ)) P := by
    simpa [Function.comp_def] using
      hindep.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsumCast :
      P.map (fun ω ↦ ∑ i, (X i ω : ℝ)) = Bin(ℝ, Fintype.card ι, p) := by
    apply Measure.ext_of_charFun
    ext t
    calc
      charFun (P.map (fun ω ↦ ∑ i, (X i ω : ℝ))) t =
          (∏ i, charFun (P.map (fun ω ↦ (X i ω : ℝ)))) t := by
        exact congrFun (hindepCast.charFun_map_fun_sum_eq_prod fun i ↦ (hcast i).aemeasurable) t
      _ = ∏ _i : ι,
          (1 - (p : ℂ) + (p : ℂ) * Complex.exp (Complex.I * t)) := by
        rw [Fintype.prod_apply]
        apply Finset.prod_congr rfl
        intro i _
        rw [(hcast i).map_eq, charFun_map_cast_binomial]
        simp
      _ = (1 - (p : ℂ) + (p : ℂ) * Complex.exp (Complex.I * t)) ^ Fintype.card ι := by simp
      _ = charFun Bin(ℝ, Fintype.card ι, p) t :=
        (charFun_map_cast_binomial (Fintype.card ι) p t).symm
  refine ⟨Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (hX i).aemeasurable, ?_⟩
  apply (MeasurableEmbedding.natCast (α := ℝ)).map_injective
  rw [AEMeasurable.map_map_of_aemeasurable Measurable.of_discrete.aemeasurable
    (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (hX i).aemeasurable)]
  have hcomp : (Nat.cast : ℕ → ℝ) ∘ (fun ω ↦ ∑ i, X i ω) =
      fun ω ↦ ∑ i, (X i ω : ℝ) := by
    funext ω
    simp
  rw [hcomp]
  exact hsumCast

end Probability

end TauCeti

namespace ProbabilityTheory.HasLaw

open TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

end ProbabilityTheory.HasLaw
