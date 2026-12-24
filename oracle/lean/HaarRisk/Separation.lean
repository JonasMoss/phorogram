module
public import HaarRisk.Polar
public import HaarRisk.Radial
public import HaarRisk.Fold
public import HaarRisk.Product
import Mathlib.Tactic

/-! The 40–60 Gaussian block constant, including the Gaussian integration. -/
open MeasureTheory ProbabilityTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk.Adaptive

def pairMean := ∫ p, pairLoss p ∂(gaussianReal 0 1).prod (gaussianReal 0 1)

theorem pairMean_eq : pairMean = 4/π * ∫ r in (0:ℝ)..1, angular r := by
  rw [pairMean, gauss_prod_eq, polar_pair]
  have h (t : ℝ) := radial (angularV t) (angularV_nonneg t)
  unfold angularV at h
  simp_rw [h]
  rw [show (∫ t in Ioo (-π) π, (√5 * |cos t| - |sin t|)^2 / 3 *
      (1-exp (-((446631/400000)/((√5 * |cos t| - |sin t|)^2 / 3))))) =
      8 * ∫ r in (0:ℝ)..1, angular r from fold_angle]
  ring

/-- Conditional on the standard Gaussian block model, strict separation
between choosing 40% or 60% locally and any low-information balanced geometry. -/
theorem gaussian_separation : risk pairMean < 0.681 ∧ 0.682 < haarK ∧ risk pairMean < haarK := by
  rw [pairMean_eq]
  exact ⟨angular_separation.1,haarK_lower,angular_separation.2⟩
end OracleCount.HaarRisk.Adaptive
