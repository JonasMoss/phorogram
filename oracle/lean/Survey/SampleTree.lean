import SampleTree.Lower
import SampleTree.Upper
import SampleTree.Scale
import SampleTree.Ball

/-! # What the sample can find is what a tree can approximate

We observe y_I = b_I + σ z_I for all dyadic intervals I in [0,1], with independent standard normal z_I. The model, the
risk, the cost of the best tree and the two conditions on the class are defined in `SampleTree.Defs`. -/

open scoped ENNReal
noncomputable section
namespace Survey
open SampleTree

/-- **The minimax risk is the worst cost of the best tree, up to constants.** Let Θ have with b every b' with |b'| ≤ |b|,
and every result of swapping the halves of a dyadic interval. Then the least worst risk ∑ (m(y)_I - b_I)² of a measurable
estimator m over Θ is between 1/261 and 184 times the largest cost over b in Θ of the best tree, which is the least
∑_{I ∉ T} b_I² + σ² |T|. Both sides can be infinite. -/
theorem sample_tree {σ : ℝ} (hσ : 0 < σ) {Θ : Set Coeff} (hΘ : Closed Θ) :
    ⨆ b ∈ Θ, treeCost σ b ≤ 261 * minimaxRisk σ Θ ∧ minimaxRisk σ Θ ≤ 184 * ⨆ b ∈ Θ, treeCost σ b := by
  have h0 := hσ.ne'
  have e0 : ENNReal.ofReal (σ^2) * ENNReal.ofReal (σ⁻¹^2) = 1 := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, mul_inv_cancel₀ h0, one_pow, ENNReal.ofReal_one]
  have hs : scaled σ⁻¹ (scaled σ Θ) = Θ := by
    ext b; simp only [scaled, Set.mem_ofPred_eq, mul_inv_cancel_left₀ h0]
  constructor
  · refine iSup₂_le fun b hb => ?_
    have h1 : treeCost 1 (fun I => σ⁻¹ * b I) ≤ 261 * minimaxRisk 1 (scaled σ Θ) := by
      have hb' : (fun I => σ⁻¹ * b I) ∈ scaled σ Θ := by
        simpa only [scaled, Set.mem_ofPred_eq, mul_inv_cancel_left₀ h0] using hb
      simp only [minimaxRisk, ENNReal.mul_iInf_of_ne (show (261:ℝ≥0∞) ≠ 0 by norm_num) ENNReal.ofNat_ne_top]
      exact le_iInf₂ fun m hm => lower_one hΘ.scaled hb' hm
    have h2 := treeCost_scale_le (σ := σ⁻¹) (τ := σ) (b := b)
    rw [inv_mul_cancel₀ h0] at h2
    have h3 := minimax_scale_le (τ := 1) (Θ := Θ) h0
    rw [mul_one] at h3
    calc treeCost σ b = ENNReal.ofReal (σ^2) * (ENNReal.ofReal (σ⁻¹^2) * treeCost σ b) := by rw [← mul_assoc, e0, one_mul]
      _ ≤ ENNReal.ofReal (σ^2) * (261 * minimaxRisk 1 (scaled σ Θ)) := mul_le_mul_right (h2.trans h1) _
      _ = 261 * (ENNReal.ofReal (σ^2) * minimaxRisk 1 (scaled σ Θ)) := by ring
      _ ≤ _ := mul_le_mul_right h3 _
  · have h1 := minimax_scale_le (σ := σ⁻¹) (τ := σ) (Θ := scaled σ Θ) (inv_ne_zero h0)
    rw [hs, inv_mul_cancel₀ h0] at h1
    have h2 : ENNReal.ofReal (σ^2) * ⨆ b ∈ scaled σ Θ, treeCost 1 b ≤ ⨆ b ∈ Θ, treeCost σ b := by
      simp only [ENNReal.mul_iSup]
      refine iSup₂_le fun b hb => le_iSup₂_of_le (fun I => σ * b I) hb ?_
      simpa only [mul_one] using treeCost_scale_le (σ := σ) (τ := 1) (b := b)
    calc minimaxRisk σ Θ = ENNReal.ofReal (σ^2) * (ENNReal.ofReal (σ⁻¹^2) * minimaxRisk σ Θ) := by
          rw [← mul_assoc, e0, one_mul]
      _ ≤ ENNReal.ofReal (σ^2) * (184 * ⨆ b ∈ scaled σ Θ, treeCost 1 b) := 
          mul_le_mul_right (h1.trans (upper_one _)) _
      _ = 184 * (ENNReal.ofReal (σ^2) * ⨆ b ∈ scaled σ Θ, treeCost 1 b) := by ring
      _ ≤ _ := mul_le_mul_right h2 _

/-- The theorem for the ball V_p ≤ v with dyadic intervals only, see `SampleTree.dyadicBall`. -/
theorem sample_tree_ball {σ p : ℝ} (hσ : 0 < σ) (hp : 0 ≤ p) (v : ℝ) :
    ⨆ b ∈ dyadicBall p v, treeCost σ b ≤ 261 * minimaxRisk σ (dyadicBall p v) ∧
      minimaxRisk σ (dyadicBall p v) ≤ 184 * ⨆ b ∈ dyadicBall p v, treeCost σ b :=
  sample_tree hσ (closed_dyadicBall hp)

end Survey
