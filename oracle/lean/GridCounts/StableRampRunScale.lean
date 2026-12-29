module
public import GridCounts.StableRampLimit
public import GridCounts.StableLongScale
import Mathlib.Tactic

/-! # Scales for the ramp test along runs of bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The cell width is B to the sixteenth in units of the fine width. The number of bins charged to one cell can grow as B to the tenth. Reserve a further factor of B for summing the span errors.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {B G t K J ε : ℝ}

theorem ramp_run_scale (hB : 1 ≤ B) (hG : 0 < G) (hg : 8*G ≤ B) (ht : B^16 ≤ t) :
    let Z := B^16/t^2
    let H := B^10/t^4
    let γ := G/t^6
    Z ≤ 1 ∧ 2*γ ≤ H ∧ 8*γ*Z ≤ H^2 ∧ γ*√Z/H^2 = G*t/B^12 ∧ √Z = B^8/t := by
  have hB' := zero_lt_one.trans_le hB
  have ht₁ := (one_le_pow₀ hB).trans ht
  have ht' := zero_lt_one.trans_le ht₁
  have hs : √(B^16/t^2) = B^8/t := by
    rw [sqrt_div (by positivity),sqrt_sq ht'.le,show B^16 = (B^8)^2 by ring,
      sqrt_sq (by positivity)]
  refine ⟨(div_le_one (by positivity)).mpr (ht.trans (le_self_pow₀ ht₁ (by norm_num))),?_,?_,?_,hs⟩
  · have h : 2*G ≤ B^10*t^2 :=
      le_trans (by linarith only [hG,hg] : 2*G ≤ B)
        ((le_self_pow₀ hB (by norm_num : 10 ≠ 0)).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht₁)))
    field_simp
    linarith only [h]
  · have h := hg.trans (le_self_pow₀ hB (by norm_num : 4 ≠ 0))
    field_simp
    linarith only [h]
  · rw [hs]
    field_simp

theorem ramp_run_budget {P M : ℕ} (hB : 1 ≤ B) (hG : 0 < G) (ht : B^16 ≤ t)
    (hK : 0 < K) (hJ : 0 < J) (hP : (P:ℝ)+1 ≤ B^10) (hM : (M:ℝ) ≤ B^7)
    (he : (4*(K*G+1)+J)/ε ≤ B) (hε : 0 < ε) :
    4*((P:ℝ)+1)*(K*(G*t/B^12)+1) + J*M/(B^8/t) ≤ ε*t := by
  have hB' := zero_lt_one.trans_le hB
  have ht' := lt_of_lt_of_le (by positivity) ht
  have ht₁ : 1 ≤ t/B^12 := (one_le_div (by positivity)).mpr
    ((pow_le_pow_right₀ hB (by norm_num : 12 ≤ 16)).trans ht)
  have ha := (div_le_iff₀ hε).mp he
  calc
    _ ≤ 4*B^10*(K*(G*t/B^12)+t/B^12) + J*B^7/(B^8/t) := by gcongr
    _ = (4*(K*G+1)+J*B)*t/B^2 := by field_simp
    _ ≤ (4*(K*G+1)+J)*B*t/B^2 := by
      gcongr
      nlinarith [mul_le_mul_of_nonneg_left hB (show 0 ≤ 4*(K*G+1) by positivity)]
    _ ≤ B*ε*B*t/B^2 := by gcongr
    _ = _ := by field_simp

end OracleCount.GridCone
