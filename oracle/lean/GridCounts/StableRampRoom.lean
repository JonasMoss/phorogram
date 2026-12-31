module
public import GridCounts.StableRampFailures
public import GridCounts.StableRampRun
import Mathlib.Tactic

/-! # The height and width scales between returns

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Take the long width below the scale of the ramp cells but above the possible height discrepancy in normalized units. The endpoint error then tends to zero in units of a fine bin.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


set_option maxRecDepth 4096 in
theorem ramp_match_scale {A s t B : ℝ} (hA : 0 < A) (hs : 0 < s) (ht : 0 < t)
    (hB : 4 ≤ B) (hH : 8*(A+4096) ≤ B) (hG : 32*(1+4*A^2/s) < B) :
    let H := B^72/t^4
    let D := B^120/t^2
    let b := 1/(B*t^2)
    let γ := (1+4*A^2/s)/t^6
    4*b ≤ D ∧ 8*(A/t^4+4096*H) ≤ b*D ∧ 32*γ < b*D^2 ∧
      1/t^6+4*(A/t^4)^2/(s/t^2) = γ := by
  intro H D b γ
  have h₁ : 1 ≤ B := by linarith
  have h₂ := zero_lt_one.trans_le h₁
  have h₃ := mul_le_mul_of_nonneg_right hH (by positivity : 0 ≤ B^72)
  have h₄ := le_mul_of_one_le_right hA.le (one_le_pow₀ (n:=72) h₁)
  unfold H D b γ
  refine ⟨?_,?_,?_,?_⟩
  · field_simp
    exact hB.trans (le_self_pow₀ h₁ (by norm_num))
  · field_simp
    have h₅ := pow_le_pow_right₀ h₁ (by norm_num : 73 ≤ 119)
    linarith only [h₃,h₄,h₅]
  · field_simp
    have h := hG.trans_le (le_self_pow₀ h₁ (by norm_num : 239 ≠ 0))
    field_simp at h
    exact h
  · field_simp

theorem ramp_match_budget {ε B u t L e : ℝ} {M : ℕ}
    (ht : 0 < t) (hu : u*t^5 = 1) (hL : 0 < L) (hB : 0 < B)
    (hM : (M:ℝ) = B^69) (hε : 4 ≤ ε*B) (he : e ≤ 1/B^70*L*u) :
    2*(M:ℝ)*e/(1/t^6) ≤ ε/2*L*t := by
  rw [hM]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity))
    (by positivity)).trans ?_
  rw [show u = 1/t^5 from (eq_div_iff (by positivity)).mpr hu]
  field_simp
  linarith only [hε]

end OracleCount.GridCone
