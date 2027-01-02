module
public import RegularSecond.AIC.LogCenter

/-! # The linear density in the log correlation theorem
See oracle/notes/regular-ranking.md section 15.4. -/
open MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

def lineDensity := (Icc (0:ℝ) 1).indicator (fun x => 1/2 + x)

theorem line_hypotheses : UnitH1 lineDensity (fun _ => 1) ∧
    (∀ x ∈ Ioc (0:ℝ) 1, 1/2 ≤ lineDensity x) ∧
    fisher lineDensity (fun _ => 1) = log 3 := by
  have e (x) (hx : x ∈ Icc (0:ℝ) 1) : lineDensity x = 1/2+x := indicator_of_mem hx _
  refine ⟨⟨fun _ hx => indicator_of_notMem hx _,?_,?_,memLp_const _,?_,?_⟩,?_,?_⟩
  · intro x
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · rw [e _ hx]; linarith [hx.1]
    rw [lineDensity,indicator_of_notMem hx]
  · rw [intervalIntegral.integral_congr (g := fun x => 1/2+x)
      (by rw [uIcc_of_le zero_le_one]; exact e),
      intervalIntegral.integral_add (by simp) (by simp),integral_id]
    norm_num
  · intro x hx
    rw [e x hx,e 0 ⟨le_rfl,zero_le_one⟩]
    simp
  · norm_num
  · intro x hx
    rw [e x (Ioc_subset_Icc_self hx)]
    linarith [hx.1]
  · rw [fisher,intervalIntegral.integral_congr (g := fun x => 1/(1/2+x))
      (by rw [uIcc_of_le zero_le_one]; intro x hx; simp [info,e x hx]),
      intervalIntegral.integral_comp_add_left (fun x : ℝ => 1/x) (1/2),
      integral_one_div_of_pos (by norm_num) (by norm_num)]
    norm_num

theorem line_limits {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    Tendsto (fun m => cross lineDensity m m) atTop (𝓝 (log 3/12)) ∧
    Tendsto (fun p => corr (whiteCov lineDensity) p.2.1 p.2.2) (Noise.farF a) (𝓝 0) ∧
    Tendsto (fun p => corr (centeredCov lineDensity) p.2.1 p.2.2) (Noise.farF a) (𝓝 0) := by
  obtain ⟨h,b,e⟩ := line_hypotheses
  have hc : (0:ℝ) < 1/2 := by norm_num
  rw [← e]
  exact ⟨cross_diag h hc b,(white_corr_far h hc b ha).2,(centered_corr_far h hc b ha).2⟩

end OracleCount.RegularSecond.AIC.LogScore
