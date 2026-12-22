module

public import Count.BlockFrequency
public import Count.GridRange
public import Count.Upper

/-! Both extremal counts have the same order in expectation on every
sufficiently fine grid. The upper bound permits selection over all grids. -/

open MeasureTheory Set ProbabilityTheory Real Filter
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount

/-- A lower bound for the minimum over ties, with an upper bound uniform
over grid resolutions and tied minimizers. -/
theorem expected_grid_counts :
    ∃ D c C : ℝ, 0 < D ∧ 0 < c ∧ 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, D*(n:ℝ)^2 ≤ G →
        c*(n:ℝ)^(2/3:ℝ) ≤ (∫ X, gridMinCount G X ∂iidLaw linearLaw n) ∧
        (∫ X, gridMinCount G X ∂iidLaw linearLaw n) ≤
          (∫ X, gridMaxCount G X ∂iidLaw linearLaw n) ∧
        (∫ X, gridMaxCount G X ∂iidLaw linearLaw n) ≤
          (∫ X, gridSup X ∂iidLaw linearLaw n) ∧
        (∫ X, gridSup X ∂iidLaw linearLaw n) ≤ C*(n:ℝ)^(2/3:ℝ) := by
  obtain ⟨D,c,hD,hc,h⟩ := occupied_lower
  obtain ⟨C,hC,hupper⟩ := expected_gridSup_upper
  refine ⟨D,c/2,C,hD,by positivity,hC,?_⟩
  filter_upwards [h (1/2) (by norm_num),eventually_gt_atTop 0] with n hn hn0
  obtain ⟨E,hm,hp,hE⟩ := hn
  rw [measureReal_compl hm,probReal_univ] at hp
  intro G hg
  have hG : (0:ℝ) < G := lt_of_lt_of_le (by positivity) hg
  exact ⟨gridMinCount_integral_lower hc.le (by exact_mod_cast hG) hg hm (by linarith) hE,
    integral_mono (gridMinCount_integrable n G) (gridMaxCount_integrable n G)
      (gridMinCount_le_gridMaxCount G),
    integral_mono (gridMaxCount_integrable n G) (hupper n).1 (gridMaxCount_le_gridSup G),
    (hupper n).2⟩

end OracleCount
