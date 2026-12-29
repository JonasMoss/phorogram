module
public import GridCounts.GaussAffinityProduct
import Mathlib.Tactic

/-! # Quadratic bound on the normal affinity deficit

For oracle/notes/ratio-one-general.md, §5, (5.2). Bound the variance and
mean contributions separately before summing over increments.
-/

open Real MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private lemma variance_factor {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    √(2 * √(v * w) / (v + w)) ≤ 1 ∧
      1 - √(2 * √(v * w) / (v + w)) ≤ (v - w) ^ 2 / (v + w) ^ 2 := by
  let a := 2 * √(v * w) / (v + w)
  have h : 1 - a ^ 2 = (v - w) ^ 2 / (v + w) ^ 2 := by
    dsimp [a]
    rw [div_pow, mul_pow, Real.sq_sqrt (mul_pos hv hw).le]
    field_simp
    ring
  have ha : 0 ≤ a := by unfold a; positivity
  have h1 : a ≤ 1 := by
    apply (sq_le_sq₀ ha zero_le_one).mp
    rw [one_pow]
    exact sub_nonneg.mp (h.symm ▸ div_nonneg (sq_nonneg _) (sq_nonneg _))
  have ha' : a ^ 2 ≤ a := by rw [sq]; exact mul_le_of_le_one_right ha h1
  have h2 : a ≤ √a := (sq_le_sq₀ ha (sqrt_nonneg _)).mp (ha'.trans_eq (sq_sqrt ha).symm)
  exact ⟨sqrt_le_one.mpr h1, (sub_le_sub_left (ha'.trans h2) 1).trans_eq h⟩

/-- The squared Hellinger distance of one increment from the centered reference law.
The first term bounds the relative variance error and the second the shift. -/
theorem normal_affinity_bound (m : ℝ) {v w : ℝ≥0} (hv : 0 < v) (hw : 0 < w) :
    1 - (∫ x : ℝ, √(gaussianPDFReal m v x) * √(gaussianPDFReal 0 w x)) ≤
      (((v : ℝ) - w) / w) ^ 2 + m ^ 2 / w := by
  rw [normal_affinity m hv hw, div_pow]
  have hv' : 0 < (v : ℝ) := hv
  have hw' : 0 < (w : ℝ) := hw
  obtain ⟨h₁, h₂⟩ := variance_factor hv' hw'
  have he := Real.add_one_le_exp (-m ^ 2 / (4 * (v + w : ℝ)))
  have he' : exp (-m ^ 2 / (4 * (v + w : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  have hmul := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr he')
  rw [neg_div] at he hmul ⊢
  calc
    _ ≤ ((v : ℝ) - w) ^ 2 / (v + w : ℝ) ^ 2 + m ^ 2 / (4 * (v + w : ℝ)) := by
      linarith only [he, hmul, h₂]
    _ ≤ _ := by gcongr <;> linarith

end OracleCount.GridCone
