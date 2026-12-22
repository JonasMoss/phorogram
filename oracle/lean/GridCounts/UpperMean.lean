module

public import GridCounts.UpperBound

/-! The upper bound for the mean of the largest number of occupied bins. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

theorem grid_max_upper : ∃ C : ℝ, 0 < C ∧ ∀ n G : ℕ, 4096 ≤ n → (n:ℝ)^(1/3:ℝ) ≤ G →
    (G:ℝ) ≤ (n:ℝ)^(3/4:ℝ) →
    ∫ X, gridMaxCount G X ∂iidLaw linearLaw n ≤ C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) := by
  obtain ⟨C,hC,h⟩ := grid_upper_majorant
  refine ⟨C,hC,fun n G hn hG hGn => ?_⟩
  obtain ⟨_,hc,_⟩ := cube_scale n
  have hn' : (4096:ℝ) ≤ n := by exact_mod_cast hn
  have hT : 16 ≤ (n:ℝ)^(1/3:ℝ) := by
    calc (16:ℝ) = (4096:ℝ)^(1/3:ℝ) := by
          rw [show (4096:ℝ) = 16^(3:ℕ) by norm_num,← rpow_natCast_mul (by norm_num)]; norm_num
      _ ≤ _ := rpow_le_rpow (by norm_num) hn' (by norm_num)
  have hG4 : (G:ℝ)^4 ≤ (n:ℝ)^3 := by
    calc _ ≤ ((n:ℝ)^(3/4:ℝ))^4 := by gcongr
      _ = _ := by rw [← rpow_mul_natCast (by positivity),← rpow_natCast]; norm_num
  have hG0 : 0 < G := by
    have : (0:ℝ) < G := by linarith
    exact_mod_cast this
  obtain ⟨M,hM,hMm,hMa⟩ := h n _ hT hc G hG hG4
  refine (integral_mono_ae (gridMaxCount_integrable n G) hM ?_).trans hMm
  filter_upwards [hMa] with X hX
  obtain ⟨_,B,_,hB,_,he⟩ := gridCounts_attained X hG0
  obtain ⟨m,g,s⟩ := hB.valid.gridSeq hG0
  rw [he]
  refine le_trans ?_ (hX B hB m g s)
  exact_mod_cast s.occupied_le X

end OracleCount
