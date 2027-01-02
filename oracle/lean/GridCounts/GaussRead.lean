module
public import GridCounts.GaussPrice
public import GridCounts.WindowCounts
public import GridCounts.ConeLine
import Mathlib.Tactic

/-! # Reading the finite grid in natural units

For oracle/notes/ratio-one-general.md §5, Step 2, (5.3). The lattice
starts at zero and has spacing 1/Λ. Values between sites play no role.
-/

open Real Set MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ} {Λ s σ : ℝ}

/-- Extend grid heights to an argument for the existing path cost. -/
def readGrid (Λ : ℝ) (z : Fin (k+1) → ℝ) (y : ℝ) :=
  z ⟨min ⌊y*Λ⌋₊ k, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem readGrid_knot (hΛ : 0 < Λ) (z : Fin (k+1) → ℝ) (i : Fin (k+1)) :
    readGrid Λ z (i.val/Λ) = z i := by
  unfold readGrid
  simp [div_mul_cancel₀ _ hΛ.ne',min_eq_left (Nat.le_of_lt_succ i.isLt)]

theorem readGrid_smul (Λ c : ℝ) (z : Fin (k+1) → ℝ) :
    readGrid Λ (c • z) = c • readGrid Λ z := rfl

theorem measurable_grid_fee (Λ s p a b : ℝ) :
    Measurable fun z : Fin (k+1) → ℝ => fee (readGrid Λ z) (fun t => s*t) p a b := by
  unfold fee energy readGrid
  fun_prop

theorem grid_sites (hk : 0 < k) (hΛ : 0 < Λ) :
    0 ∈ latticeSites 0 (1/Λ) ∧ (k:ℝ)/Λ ∈ latticeSites 0 (1/Λ) ∧ 0 < (k:ℝ)/Λ ∧
      (latticeSites 0 (1/Λ) ∩ Icc 0 ((k:ℝ)/Λ)).Finite := by
  refine ⟨⟨0,by simp⟩,⟨(k:ℤ),?_⟩,by positivity,?_⟩
  · push_cast
    ring
  · simpa using latticeSites_finite 0 0 ((k:ℝ)/Λ) (one_div_pos.mpr hΛ)

/-- Equality of the entire sets of optimal knot counts, including ties. -/
theorem optimalCounts_scale (hs : s ≠ 0) (hσ : σ ≠ 0) (p : ℝ)
    (W : ℝ → ℝ) (S : Set ℝ) (l r : ℝ) :
    optimalCounts S (fee (|σ/s| • W) (fun t => σ*t) ((σ/s)^2 * p)) l r =
      optimalCounts S (fee W (fun t => s*t) p) l r := by
  ext n
  simp only [optimalCounts,mem_ofPred_eq,bestPath_scale_slope (σ := σ) hs hσ]

end OracleCount.GridCone
