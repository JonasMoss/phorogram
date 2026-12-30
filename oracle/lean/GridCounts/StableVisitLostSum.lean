module
public import GridCounts.StableVisitTrimSum
import Mathlib.Tactic

/-! # Paying for discarded sections

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Each of two exceptional sets costs at most the cap times its size.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visit_lost_sum {ι : Type} [Fintype ι] {X : ι → ℝ} {C H : ℝ}
    (hC : 0 ≤ C) (A B : Finset ι)
    (h : (∑ i : {i // i ∉ A ∪ B}, min C |X i|) ≤ H) :
    (∑ i, min C |X i|) ≤ H + C*((A.card:ℝ) + B.card) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ A ∪ B),add_comm]
  refine add_le_add h ?_
  refine le_trans (sum_le_sum fun i _ => min_le_left C |X i|) ?_
  simp only [sum_const,card_univ,Fintype.card_subtype,filter_mem_eq_inter,univ_inter,nsmul_eq_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_union_le A B) hC

end OracleCount.GridCone
