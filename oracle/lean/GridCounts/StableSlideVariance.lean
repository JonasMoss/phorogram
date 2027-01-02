module
public import GridCounts.StableSlideDensity
public import GridCounts.StableSlideBridge
import Mathlib.Tactic

/-! # Comparing bridge heights at two nearby sites

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
On the first quarter of a bridge its variance increases by at least half the elapsed time. The increase absorbs the change in means under a bounded drift.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def slideVariance (b c p : ℝ) := ((p-b)*(c-p)/(c-b)).toNNReal

def slideLaw (W : ℝ → ℝ) (b c p : ℝ) :=
  gaussianReal (splitChord W p b c) (slideVariance b c p)

variable {b c p z v : ℝ}

theorem slide_variance (hp : b < p) (hpz : p < z) (hz : z-b ≤ (c-b)/4)
    (hne : z-b ≤ 4*(p-b)) :
    0 < slideVariance b c p ∧ slideVariance b c p < slideVariance b c z ∧
    (slideVariance b c z:ℝ) ≤ 4*(slideVariance b c p:ℝ) ∧
    z-p ≤ 2*((slideVariance b c z:ℝ) - (slideVariance b c p:ℝ)) := by
  have hzc : z < c := by linarith
  have hbc : 0 < c-b := sub_pos.mpr (hp.trans (hpz.trans hzc))
  have hp' := sub_pos.mpr hp
  have hz' := sub_pos.mpr (hp.trans hpz)
  have h₁ := sub_pos.mpr hzc
  have h₂ := sub_pos.mpr (hpz.trans hzc)
  have h₃ : 0 < (p-b)*(c-p)/(c-b) := by positivity
  have h₄ : 0 < (z-b)*(c-z)/(c-b) := by positivity
  unfold slideVariance
  rw [← NNReal.coe_lt_coe,← NNReal.coe_lt_coe,NNReal.coe_zero,Real.coe_toNNReal _ h₃.le,Real.coe_toNNReal _ h₄.le]
  have h₅ : z-p ≤ 2*((z-b)*(c-z)/(c-b) - (p-b)*(c-p)/(c-b)) := by
    rw [← sub_div, ← mul_div_assoc,le_div_iff₀ hbc]
    have he : c-b ≤ 2*(c+b-p-z) := by linarith
    linarith only [mul_le_mul_of_nonneg_right he (sub_pos.mpr hpz).le]
  refine ⟨h₃,by linarith only [hpz,h₅],?_,h₅⟩
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right hbc,← mul_assoc]
  exact mul_le_mul hne (by linarith) h₁.le (by positivity)

theorem slideLaw_move {W : ℝ → ℝ} (hp : b < p) (hpz : p < z) (hz : z-b ≤ (c-b)/4)
    (hne : z-b ≤ 4*(p-b)) (hv : (z-p)*(v-edgeSlope W b c)^2 ≤ 1)
    {E : Set ℝ} (he : MeasurableSet E) :
    (slideLaw W b c p).real E ≤ 2*exp 1 *
      (slideLaw W b c z).real {Y | Y-(z-p)*v ∈ E} := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := slide_variance hp hpz hz hne
  refine slide_density h₁ h₂ h₃ (le_trans ?_ h₄) he
  rw [show splitChord W p b c + (z-p)*v - splitChord W z b c =
      (z-p)*(v-edgeSlope W b c) by unfold splitChord edgeSlope; ring]
  linarith only [mul_le_mul_of_nonneg_left hv (sub_pos.mpr hpz).le]

end OracleCount.GridCone
