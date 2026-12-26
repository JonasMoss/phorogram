module

public import PseudoRegular.WindowRows
public import PseudoRegular.WindowNoise
public import PseudoRegular.WindowTriangle
import Mathlib.Tactic

open MeasureTheory Finset
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk

/-- A single lower triangular row of a centered Gaussian quadratic form. -/
def lagForm (k : ℕ) (f : ℕ → ℝ) (g : ℕ → ℝ) :=
  ∑ d ∈ range (k+1), f d * lagNoise g k d

/-- Negative cumulative triangular correction, shared by all windows. -/
def windowB (x : ℝ) (g : ℕ → ℝ) (n : ℕ) := -(∑ k ∈ range n, lagForm k (tent x) g)

theorem lagForm_int (k : ℕ) (f : ℕ → ℝ) : Integrable (lagForm k f) gaussLaw :=
  integrable_finsetSum _ fun _d hd => (lagNoise_int (Nat.le_of_lt_succ (mem_range.mp hd))).const_mul _

theorem lagForm_mean (k : ℕ) (f : ℕ → ℝ) : (∫ g, lagForm k f g ∂gaussLaw) = 0 := by
  unfold lagForm
  rw [integral_finsetSum _ (fun d hd =>
    (lagNoise_int (Nat.le_of_lt_succ (mem_range.mp hd))).const_mul _)]
  refine sum_eq_zero fun d hd => ?_
  rw [integral_const_mul, lagNoise_mean (Nat.le_of_lt_succ (mem_range.mp hd)), mul_zero]

theorem windowB_int (x : ℝ) (m : ℕ) :
    Integrable (fun g => windowB x g m - windowB x g 0) gaussLaw := by
  simp only [windowB,range_zero,sum_empty,neg_zero,sub_zero]
  exact (integrable_finsetSum _ fun k _ => lagForm_int k (tent x)).neg

theorem windowB_mean (x : ℝ) (m : ℕ) :
    (∫ g, windowB x g m - windowB x g 0 ∂gaussLaw) = 0 := by
  simp only [windowB,range_zero,sum_empty,neg_zero,sub_zero]
  rw [integral_neg,integral_finsetSum _ (fun k _ => lagForm_int k (tent x))]
  simp [lagForm_mean]

private theorem lagForm_bin (g : ℕ → ℝ) (i w k : ℕ) :
    lagForm (i+k) (lagBin w k) g =
      (∑ d ∈ range (k+1), lagNoise g (i+k) d) / (w:ℝ) := by
  unfold lagForm
  rw [sum_div]
  refine (sum_subset (range_mono (show k+1 ≤ i+k+1 by omega))
    (f := fun d => lagBin w k d * lagNoise g (i+k) d) ?_).symm.trans ?_
  · intro d _ hd
    simp [lagBin,show ¬ d ≤ k from fun h => hd (mem_range.mpr (Nat.lt_succ_of_le h))]
  exact sum_congr rfl fun d hd => by
    simp [lagBin,Nat.le_of_lt_succ (mem_range.mp hd),div_eq_mul_inv,mul_comm]

theorem window_block (x : ℝ) (g : ℕ → ℝ) (i : ℕ) {w : ℕ} (hw : 0 < w) :
    (∑ k ∈ range w, lagForm (i+k) (fun d => tent x d - lagBin w k d) g) =
      1 - (∑ l ∈ Ico i (i+w), g l)^2 / (w:ℝ) - (windowB x g (i+w) - windowB x g i) := by
  have he (k : ℕ) : lagForm (i+k) (fun d => tent x d - lagBin w k d) g =
      lagForm (i+k) (tent x) g - lagForm (i+k) (lagBin w k) g := by
    simp [lagForm, sub_mul, sum_sub_distrib]
  simp_rw [he,lagForm_bin]
  rw [sum_sub_distrib, ← sum_div, lagNoise_block,sub_div,div_self (by positivity : (w:ℝ) ≠ 0)]
  unfold windowB
  rw [sum_range_add]
  ring

end OracleCount.PseudoRegular
