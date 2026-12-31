module
public import GridCounts.GaussWindow
public import GridCounts.GaussRate
import Mathlib.Tactic

/-! # Uniform tolerances for the two grid comparisons

For oracle/notes/ratio-one-general.md §5, (5.2). With no change of
slope, consistency alone suffices. The stronger, grid-scaled slope
estimate pays for rescaling even when the window has many cells.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {G : ℕ → ℝ} {m D L R δ ε : ℝ}

theorem gauss_zero_limit (hg : SampleRegime cubeTime G) (m D L R : ℝ) :
    Tendsto (fun n => gaussError m D L R (cubeTime n) (G n/cubeTime n) 0) atTop (𝓝 0) := by
  have ht : Tendsto cubeTime atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have hv := (gauss_grid_rate hg).const_mul (4 * √R * (D*R/m))
  have hb := ((tendsto_const_nhds (x := R)).div_atTop ht).const_mul L
  simpa only [gaussError,zero_add,mul_zero,add_zero] using
    hv.add (hb.const_mul (4 * √(R*(R^2/m))))

/-- A common tolerance works for all windows and slopes. The relative
slope bound of 1/4 also allows a factor of two in the price in (5.3). -/
theorem gauss_tolerance (hg : SampleRegime cubeTime G) (m D L : ℝ)
    (hR : 0 ≤ R) (hδ : 0 < δ) (he : 0 < ε) :
    ∃ η > (0:ℝ), ∀ᶠ n in atTop,
      let T := cubeTime n
      let Λ := G n/T
      (∀ u ≤ η, gaussError m D L R T Λ u ≤ ε) ∧
      ∀ {s σ : ℝ} {k : ℕ}, (k:ℝ) ≤ 2*R*Λ → δ ≤ |σ| → √Λ*|s-σ| ≤ η →
        |s/σ-1| ≤ 1/4 ∧
        gaussError m D L R T Λ |s-σ| + 30*√(k:ℝ)*|s/σ-1| ≤ ε := by
  let A := 4 * √(R*(R^2/m))
  let B := 30 * √(2*R) / δ
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  let η := min (δ/4) ((ε/2)/(A+B+1))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hsmall : (A+B)*η ≤ ε/2 := by
    have ht := (le_div_iff₀' (by positivity : 0 < A+B+1)).mp
      (show η ≤ (ε/2)/(A+B+1) from min_le_right _ _)
    linarith
  refine ⟨η,hη,?_⟩
  filter_upwards [(gauss_zero_limit hg m D L R).eventually (gt_mem_nhds (half_pos he)),
    hg.fine.eventually_ge_atTop 1] with n hz hΛ
  intro T Λ
  have herr (u : ℝ) (hu : u ≤ η) :
      gaussError m D L R T Λ u + B*η ≤ ε := by
    change gaussError m D L R T Λ 0 < ε/2 at hz
    unfold gaussError at hz ⊢
    have h := mul_le_mul_of_nonneg_left hu hA
    unfold A at h hsmall
    linarith only [hsmall,h,hz]
  refine ⟨fun u hu => (le_add_of_nonneg_right (mul_nonneg hB hη.le)).trans (herr u hu),?_⟩
  intro s σ k hk hσ hs
  have hne := (abs_pos.mp (hδ.trans_le hσ))
  have hu : |s-σ| ≤ η :=
    (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_sqrt.mpr hΛ)).trans hs
  have hr : |s/σ-1| ≤ |s-σ|/δ := by
    rw [div_sub_one hne, abs_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hδ hσ
  refine ⟨hr.trans ((div_le_iff₀ hδ).mpr ?_), ?_⟩
  · exact hu.trans ((min_le_left _ _).trans_eq (by ring))
  refine le_trans (add_le_add le_rfl ?_) (herr _ hu)
  calc
    _ ≤ 30 * √(2*R*Λ) * (|s-σ|/δ) := by gcongr
    _ = B * (√Λ * |s-σ|) := by rw [Real.sqrt_mul (by positivity : 0 ≤ 2*R)]; unfold B; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs hB

end OracleCount.GridCone
