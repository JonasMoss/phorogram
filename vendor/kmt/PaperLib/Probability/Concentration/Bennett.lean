/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Modified: excerpt of google-deepmind/formal-papers, PaperLib/Probability/Concentration/Bennett.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FormalMultilinearSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.HasLaw
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Quantile

public section

open MeasureTheory Real Set

open scoped NNReal ENNReal

namespace ProbabilityTheory

section Definitions

/-- Bennett–Poisson rate function `bennettRate u = (1 + u) * log (1 + u) - u`, giving the
Legendre–Fenchel dual of `bennettPhi` on `(-1, ∞)` and taking the continuous boundary value `1` at
`u = -1`. -/
noncomputable def bennettRate (u : ℝ) : ℝ :=
  (1 + u) * Real.log (1 + u) - u

/-- Definitional unfolding of `bennettRate`. -/
theorem bennettRate_def (u : ℝ) : bennettRate u = (1 + u) * Real.log (1 + u) - u := by
  rfl

/-- `bennettRate` vanishes at `0`. -/
@[simp, grind =]
theorem bennettRate_zero : bennettRate 0 = 0 := by
  simp [bennettRate_def]

end Definitions

section AnalyticLemmas

private lemma hasDerivAt_bennettRate {u : ℝ} (hu : -1 < u) :
    HasDerivAt bennettRate (Real.log (1 + u)) u := by
  have h1u : 0 < 1 + u := by linarith
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := by
    simpa using (hasDerivAt_id u).const_add 1
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + u)) u :=
    h1.log h1u.ne'
  have hprod : HasDerivAt (fun x : ℝ ↦ (1 + x) * Real.log (1 + x))
      (1 * Real.log (1 + u) + (1 + u) * (1 / (1 + u))) u :=
    h1.mul hlog
  have hsub : HasDerivAt (fun x : ℝ ↦ (1 + x) * Real.log (1 + x) - x)
      (1 * Real.log (1 + u) + (1 + u) * (1 / (1 + u)) - 1) u :=
    HasDerivAt.sub hprod (hasDerivAt_id u)
  have hfn : bennettRate = fun x : ℝ ↦ (1 + x) * Real.log (1 + x) - x := by
    ext x
    exact bennettRate_def x
  have hval : 1 * Real.log (1 + u) + (1 + u) * (1 / (1 + u)) - 1 = Real.log (1 + u) := by
    field_simp [h1u.ne']
    ring
  rw [hfn, ← hval]
  exact hsub

/-- **Strict domination of `bennettRate` over Bernstein's rate function**: for every `u > 0`,
`u ^ 2 / (2 * (1 + u / 3)) < bennettRate u`. -/
theorem bernstein_rate_lt_bennettRate {u : ℝ} (hu : 0 < u) :
    u ^ 2 / (2 * (1 + u / 3)) < bennettRate u := by
  let B : ℝ → ℝ := fun x ↦ (3 / 2 : ℝ) * (x - 3 + 9 / (3 + x))
  let D : ℝ → ℝ := fun x ↦ bennettRate x - B x
  let D1 : ℝ → ℝ := fun x ↦ Real.log (1 + x) - (3 / 2 : ℝ) * (1 - 9 / (3 + x) ^ 2)
  have hB_eq : B u = u ^ 2 / (2 * (1 + u / 3)) := by
    have h3u : 3 + u ≠ 0 := by linarith
    have hden : 2 * (1 + u / 3) ≠ 0 := by linarith
    dsimp only [B]
    field_simp [h3u, hden]
    ring
  have hD_deriv : ∀ x : ℝ, 0 ≤ x → HasDerivAt D (D1 x) x := by
    intro x hx
    have h3x : (3 + x : ℝ) ≠ 0 := by linarith
    have h1 : HasDerivAt (fun y : ℝ ↦ 3 + y) 1 x := by
      simpa using (hasDerivAt_id x).const_add 3
    have hinv : HasDerivAt (fun y : ℝ ↦ (3 + y)⁻¹) (-1 / (3 + x) ^ 2) x :=
      h1.inv h3x
    have h9 : HasDerivAt (fun y : ℝ ↦ 9 / (3 + y)) (-9 / (3 + x) ^ 2) x := by
      have hmul : HasDerivAt (fun y : ℝ ↦ 9 * (3 + y)⁻¹) (9 * (-1 / (3 + x) ^ 2)) x :=
        hinv.const_mul 9
      have hfn : (fun y : ℝ ↦ 9 * (3 + y)⁻¹) = fun y : ℝ ↦ 9 / (3 + y) := by
        ext y
        rw [div_eq_mul_inv]
      have hval : 9 * (-1 / (3 + x) ^ 2) = -9 / (3 + x) ^ 2 := by ring
      rwa [hfn, hval] at hmul
    have hB_d : HasDerivAt B ((3 / 2 : ℝ) * (1 - 9 / (3 + x) ^ 2)) x := by
      have hinner : HasDerivAt (fun y : ℝ ↦ y - 3 + 9 / (3 + y)) (1 - 9 / (3 + x) ^ 2) x := by
        have hadd := HasDerivAt.add ((hasDerivAt_id x).sub_const 3) h9
        have hval : 1 + -9 / (3 + x) ^ 2 = 1 - 9 / (3 + x) ^ 2 := by ring
        rwa [hval] at hadd
      exact hinner.const_mul (3 / 2)
    exact HasDerivAt.sub (hasDerivAt_bennettRate (by linarith)) hB_d
  have hD1_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt D1 (x ^ 2 * (x + 9) / ((1 + x) * (3 + x) ^ 3)) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith
    have h3x : 0 < 3 + x := by linarith
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x :=
      ((hasDerivAt_id x).const_add 1).log h1x.ne'
    have hsq : HasDerivAt (fun y : ℝ ↦ (3 + y) ^ 2) (2 * (3 + x)) x := by
      have h3 : HasDerivAt (fun y : ℝ ↦ 3 + y) 1 x := (hasDerivAt_id x).const_add 3
      have hval : 1 * (3 + x) + (3 + x) * 1 = 2 * (3 + x) := by ring
      have hmul := HasDerivAt.mul h3 h3
      rw [hval] at hmul
      exact hmul.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by dsimp only [Pi.mul_apply]; ring)
    have hinv2 : HasDerivAt (fun y : ℝ ↦ ((3 + y) ^ 2)⁻¹)
        (-(2 * (3 + x)) / ((3 + x) ^ 2) ^ 2) x :=
      hsq.inv (pow_ne_zero 2 h3x.ne')
    have hrat : HasDerivAt (fun y : ℝ ↦ (3 / 2 : ℝ) * (1 - 9 / (3 + y) ^ 2))
        (27 / (3 + x) ^ 3) x := by
      have h9 : HasDerivAt (fun y : ℝ ↦ 9 * ((3 + y) ^ 2)⁻¹)
          (9 * (-(2 * (3 + x)) / ((3 + x) ^ 2) ^ 2)) x := hinv2.const_mul 9
      have hsub := HasDerivAt.sub (hasDerivAt_const x (1 : ℝ)) h9
      have hval : (3 / 2 : ℝ) * (0 - 9 * (-(2 * (3 + x)) / ((3 + x) ^ 2) ^ 2)) =
          27 / (3 + x) ^ 3 := by
        field_simp [h3x.ne']
        ring
      have hmul := hsub.const_mul (3 / 2 : ℝ)
      rw [hval] at hmul
      exact hmul.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by dsimp only [Pi.sub_apply]; ring)
    have hsub := HasDerivAt.sub hlog hrat
    have hval : 1 / (1 + x) - 27 / (3 + x) ^ 3 =
        x ^ 2 * (x + 9) / ((1 + x) * (3 + x) ^ 3) := by
      field_simp [h1x.ne', h3x.ne']
      ring
    rwa [hval] at hsub
  have hD1_cont : ContinuousOn D1 (Ici 0) := by
    refine ContinuousOn.sub ?_ ?_
    · exact ContinuousOn.log (by fun_prop) fun x (hx : 0 ≤ x) ↦ by linarith
    · refine continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.div
        (by fun_prop) fun x (hx : 0 ≤ x) ↦ pow_ne_zero 2 (by linarith)))
  have hD1_mono : StrictMonoOn D1 (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hD1_cont ?_
    rw [interior_Ici]
    intro x (hx : 0 < x)
    rw [(hD1_deriv x hx).deriv]
    positivity
  have hD1_zero : D1 0 = 0 := by
    dsimp only [D1]
    norm_num
  have hD_cont : ContinuousOn D (Ici 0) :=
    fun x (hx : 0 ≤ x) ↦ (hD_deriv x hx).continuousAt.continuousWithinAt
  have hD_mono : StrictMonoOn D (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hD_cont ?_
    rw [interior_Ici]
    intro x (hx : 0 < x)
    rw [(hD_deriv x hx.le).deriv]
    have hgt := hD1_mono (le_rfl : (0 : ℝ) ∈ Ici 0) (le_of_lt hx) hx
    rwa [hD1_zero] at hgt
  have hD_zero : D 0 = 0 := by
    dsimp only [D, B]
    rw [bennettRate_zero]
    norm_num
  have hpos : 0 < D u := by
    have hgt := hD_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hu.le hu
    rwa [hD_zero] at hgt
  dsimp only [D] at hpos
  linarith [hB_eq]

/-- **Bernstein rate comparison**: for every `u ≥ 0`,
`u ^ 2 / (2 * (1 + u / 3)) ≤ bennettRate u`. -/
theorem bernstein_rate_le_bennettRate {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / (2 * (1 + u / 3)) ≤ bennettRate u := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp
  · exact (bernstein_rate_lt_bennettRate hu_pos).le

end AnalyticLemmas

namespace iIndepFun

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ}

end iIndepFun

end ProbabilityTheory
