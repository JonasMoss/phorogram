/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/Probability/BrownianMotion/RunningMaximum.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.BrownianMotion.ExponentialMartingale
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Martingale.MaximalInequality.Basic
public import TauCeti.Probability.Quantile
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Supremum

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

open scoped NNReal ENNReal

namespace TauCeti.Probability.IsFilteredPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- **The running maximum of an exponential martingale is integrable.** If the paths of `W` are
almost surely right-continuous before `T`, then `E[sup_{t ≤ T} exp (θ W_t - θ² t / 2)] < ∞`. -/
theorem lintegral_iSup_exponentialMartingale_lt_top (hW : IsFilteredPreBrownianReal ℱ W P)
    {T : ℝ≥0} (hcont : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ W u ω) (Ioi t) t)
    (θ : ℝ) :
    ∫⁻ ω, ⨆ t ≤ T, ENNReal.ofReal (exponentialMartingale θ W t ω) ∂P < ∞ := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  -- `Z^θ_t = exp (θ² t / 2) √(Z^{2θ}_t)`, and `Z^{2θ}` is a nonnegative martingale.
  refine lintegral_iSup_ofReal_lt_top_of_le_mul (exp_pos (θ ^ 2 * T / 2)).le
    (Y := fun t ω ↦ √(exponentialMartingale (2 * θ) W t ω)) (fun ω t ht ↦ ?_) ?_
  · rw [exponentialMartingale_def, exponentialMartingale_def, ← exp_half, ← exp_add]
    gcongr
    have : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 ht
    nlinarith [sq_nonneg θ]
  · have hcont' : ∀ᵐ ω ∂P, ∀ t < T,
        ContinuousWithinAt (fun u ↦ exponentialMartingale (2 * θ) W u ω) (Ioi t) t := by
      filter_upwards [hcont] with ω hω t ht
      simp_rw [exponentialMartingale_def]
      exact (((hω t ht).const_mul _).sub (((NNReal.continuous_coe.const_mul _).div_const
        _).continuousWithinAt)).rexp
    refine lt_of_le_of_lt ((hW.martingale_exponentialMartingale (2 * θ)).submartingale
      |>.lintegral_iSup_sqrt_le (fun t ω ↦ (exponentialMartingale_pos _ W t ω).le) hcont') ?_
    simp [hW.integral_exponentialMartingale]

end TauCeti.Probability.IsFilteredPreBrownianReal
