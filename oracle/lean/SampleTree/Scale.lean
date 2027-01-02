import SampleTree.Defs

/-! # Any noise level, from noise of size 1 -/

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace SampleTree

variable {σ τ : ℝ} {Θ : Set Coeff} {b : Coeff}

/-- The class in units of σ. -/
def scaled (σ : ℝ) (Θ : Set Coeff) : Set Coeff := {b | (fun I => σ * b I) ∈ Θ}

lemma Closed.scaled (hΘ : Closed Θ) : Closed (scaled σ Θ) :=
  ⟨fun _ hb _ h => hΘ.shrink _ hb _ fun I => by
    rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (h I) (abs_nonneg _), fun _ hb I => hΘ.swap _ hb I⟩

lemma treeCost_scale_le : ENNReal.ofReal (σ^2) * treeCost τ b ≤ treeCost (σ * τ) fun I => σ * b I := by
  refine le_iInf₂ fun T hT => (mul_le_mul_right (iInf₂_le T hT) _).trans_eq ?_
  rw [mul_add, ← ENNReal.tsum_mul_left, mul_pow, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
  congr 1
  refine tsum_congr fun I => ?_
  split_ifs
  · simp
  · rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]

lemma minimax_scale_le (hσ : σ ≠ 0) :
    ENNReal.ofReal (σ^2) * minimaxRisk τ (scaled σ Θ) ≤ minimaxRisk (σ * τ) Θ := by
  refine le_iInf₂ fun m hm => ?_
  have hm' : Measurable fun (y : Coeff) I => σ⁻¹ * m (fun J => σ * y J) I := by
    refine Measurable.of_eval fun I => ((measurable_pi_apply I).comp (hm.comp ?_)).const_mul _
    fun_prop
  refine (mul_le_mul_right (iInf₂_le _ hm') _).trans ?_
  simp only [ENNReal.mul_iSup]
  refine iSup₂_le fun b hb => le_iSup₂_of_le _ hb ?_
  rw [risk, risk, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun I => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, mul_sub, mul_inv_cancel_left₀ hσ]
  simp only [mul_add, mul_assoc, le_refl]

end SampleTree
