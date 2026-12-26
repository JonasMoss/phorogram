module

public import RegularSecond.Aggregate.PhaseCompare

/-! # The diagonal correction at arbitrary origins -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate
open Anchored LineSpline

namespace Phases

variable {δ h c : ℝ} {k : ℝ → ℝ → ℝ} {n m : ℕ}

/-- The kernel contribution left after bin averaging. -/
def diff (k : ℝ → ℝ → ℝ) (h b x y : ℝ) :=
  k x y - avg (fun z => k z y) h b x

theorem diff_le (K : Ker univ δ k) (hd : 0 < δ) (hh : 0 < h) (b x y : ℝ) :
    |diff k h b x y| ≤ 7 * h / δ ^ 2 := by
  exact Shift.dq_sup K (Or.inl rfl) hd hh (Or.inr rfl : Aligned univ b) x y

/-- For expected regret the diagonal can be handled pointwise. This is
the same scale already absorbed by Anchored.diagonal_gap. -/
theorem diagonal_le (hc : 0 < c) (hn : 0 < n) (hm : 0 < m)
    (K : Ker univ (gap4 c n) k) (b : ℝ) (X : Fin n → ℝ) :
    |(∑ i, diff k (1/m) b (X i) (X i)) / (n:ℝ)^2| ≤ fac c n m := by
  have hd : 0 < gap4 c n := by unfold gap4; positivity
  rw [abs_div, abs_of_pos (by positivity : 0 < (n:ℝ)^2)]
  refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans ?_
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    diff_le K hd (by positivity : 0 < (1:ℝ)/m) b (X i) (X i)) (sq_nonneg _)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, fac]
  exact le_of_eq (by field_simp)

end Phases
end OracleCount.RegularSecond.Aggregate
