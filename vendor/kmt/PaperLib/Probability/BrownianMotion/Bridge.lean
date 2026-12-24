/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Modified: excerpt of google-deepmind/formal-papers, PaperLib/Probability/BrownianMotion/Bridge.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Probability.Process.Kolmogorov
import PaperLib.Probability.FunctionalLimit.Donsker
import TauCeti.Probability.BrownianMotion.Filtered

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section BridgeDefs

variable {Ω : Type*}

/-- **Standard (zero-pinned) Brownian bridge** of horizon `T : ℝ≥0` driven by `W : ℝ≥0 → Ω → ℝ`,
subtracting the secant chord `(t / T) * W T ω` on `[0, T)` and clamped to `0` for `t ≥ T`. -/
def brownianBridge (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if t < T then W t ω - (t : ℝ) / (T : ℝ) * W T ω else 0

/-- Definitional unfolding of `brownianBridge`. -/
theorem brownianBridge_def (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    brownianBridge T W t ω = if t < T then W t ω - (t : ℝ) / (T : ℝ) * W T ω else 0 := by
  rfl

/-- For `t < T`, `brownianBridge T W t ω` equals `W t ω - (t / T) * W T ω`. -/
theorem brownianBridge_of_lt {T t : ℝ≥0} (ht : t < T) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    brownianBridge T W t ω = W t ω - (t : ℝ) / (T : ℝ) * W T ω := by
  rw [brownianBridge_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- For `t ≥ T`, `brownianBridge T W t ω` vanishes identically. -/
@[simp, grind =]
theorem brownianBridge_of_ge {T t : ℝ≥0} (ht : T ≤ t) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    brownianBridge T W t ω = 0 := by
  rw [brownianBridge_def, ite_eq_right_iff.mpr fun h ↦ absurd ht (not_le.mpr h)]

/-- At the horizon `t = T`, `brownianBridge T W T` vanishes identically. -/
theorem brownianBridge_self (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    brownianBridge T W T ω = 0 :=
  brownianBridge_of_ge le_rfl W ω

/-- On `[0, T]` with `0 < T`, `brownianBridge T W t ω` agrees with `W t ω - (t / T) * W T ω`. -/
theorem brownianBridge_of_le {T t : ℝ≥0} (hT : 0 < T) (ht : t ≤ T) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    brownianBridge T W t ω = W t ω - (t : ℝ) / (T : ℝ) * W T ω := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact brownianBridge_of_lt hlt W ω
  · have hT_ne : (t : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hT).ne'
    rw [brownianBridge_self, div_self hT_ne, one_mul, sub_self]

end BridgeDefs

end ProbabilityTheory
