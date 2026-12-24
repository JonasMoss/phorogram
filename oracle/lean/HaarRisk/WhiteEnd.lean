module
public import Mathlib.Tactic

/-! Clamp arbitrary times to the observation interval. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

def whiteEnd (t : ℝ) := max 0 (min t 1)

theorem whiteEnd_mem (t : ℝ) : whiteEnd t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩

theorem whiteEnd_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : whiteEnd t = t := by
  rw [whiteEnd,min_eq_left ht.2,max_eq_right ht.1]

theorem whiteEnd_mono : Monotone whiteEnd := by
  intro s t h
  unfold whiteEnd
  gcongr

end OracleCount.HaarRisk
