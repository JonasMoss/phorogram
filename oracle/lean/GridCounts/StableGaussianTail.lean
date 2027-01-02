module
public import GridCounts.GaussProduct
import Mathlib.Tactic

/-! # A two-coordinate Gaussian cutoff

For oracle/notes/ratio-one-general.md §8, hypothesis (J).
The cutoff costs two one-dimensional tails regardless of the grid size.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ} {u H : ℝ}

theorem stable_gaussian_tail (i : Fin k) (hu : 0 < u) (hH : 0 < H) :
    (normalProduct 0 (fun _ : Fin k => u.toNNReal)).real {v | H < |v i|} ≤
      2 * exp (-(H^2/(2*u))) := by
  let μ := normalProduct (0 : Fin k → ℝ) (fun _ => u.toNNReal)
  let X := fun v : Fin k → ℝ => v i
  have hX : HasLaw X (gaussianReal 0 u.toNNReal) μ :=
    (measurePreserving_eval (fun _ : Fin k => gaussianReal 0 u.toNNReal) i).hasLaw
  have hi (r : ℝ) : 0 < mgf X μ r := by rw [mgf_gaussianReal hX]; positivity
  let t := H/u
  have ht : 0 ≤ t := (div_pos hH hu).le
  have hp := measure_ge_le_exp_mul_mgf H ht (mgf_pos_iff.mp (hi t))
  have hn := measure_le_le_exp_mul_mgf (-H) (neg_nonpos.mpr ht) (mgf_pos_iff.mp (hi (-t)))
  have hs : {v | H < |X v|} ⊆ {v | H ≤ X v} ∪ {v | X v ≤ -H} := by
    intro v h
    exact (le_abs.mp (le_of_lt (show H < |X v| from h))).imp id
      (fun h' => show X v ≤ -H by linarith)
  refine ((measureReal_mono hs).trans (measureReal_union_le _ _)).trans
    ((add_le_add hp hn).trans_eq ?_)
  simp only [mgf_gaussianReal hX,Real.coe_toNNReal _ hu.le,neg_neg,neg_sq,zero_mul,zero_add,
    mul_neg,neg_mul,neg_zero,← Real.exp_add]
  rw [two_mul]
  have he : -(t*H) + u*t^2/2 = -(H^2/(2*u)) := by
    unfold t
    field_simp
    ring
  rw [he]

theorem stable_two_tail (hu : 0 < u) (hH : 0 < H) :
    4 * exp (-(H^2/(2*u))) ≤ 32*u^2/H^4 := by
  rw [exp_neg,← div_eq_mul_inv]
  have he := Real.pow_div_factorial_le_exp (H^2/(2*u)) (by positivity) 2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num at he
  field_simp at he
  linarith only [he]

end OracleCount.GridCone
