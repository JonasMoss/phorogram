module

public import PseudoRegular.MenuMatrix
import Mathlib.Tactic

noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open Finset

private theorem pair_block_sum {m w u : ℕ} {S T : Finset ℕ} (hS : S ⊆ range m) :
    (∑ a : Fin m, ∑ b : Fin m,
      (if a.val ∈ S ∧ b.val ∈ S then (w:ℝ)⁻¹ else 0) *
      (if b.val ∈ T ∧ a.val ∈ T then (u:ℝ)⁻¹ else 0)) =
      ((S ∩ T).card:ℝ)^2 / (w*u:ℝ) := by
  let v := fun k : ℕ => if k ∈ S ∩ T then (1:ℝ) else 0
  have hv : (∑ a : Fin m, v a.val) = ((S ∩ T).card:ℝ) := by
    rw [Fin.sum_univ_eq_sum_range v]
    unfold v
    rw [sum_boole, filter_mem_eq_inter,
      inter_eq_right.mpr (inter_subset_left.trans hS)]
  rw [← hv, sq, sum_mul_sum, sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun b _ => ?_
  by_cases ha : a.val ∈ S <;> by_cases hb : b.val ∈ S <;>
    by_cases hc : a.val ∈ T <;> by_cases hd : b.val ∈ T <;>
    simp [v,ha,hb,hc,hd,mul_comm]

private theorem pair_overlap {m q r w u : ℕ} (hr : 0 < r) (hw : 0 < w) (hu : 0 < u)
    (hm : q*w=m) (hm' : r*u=m) :
    (∑ a : Fin m, ∑ b : Fin m, gridMat m w q a b * gridMat m u r b a) =
      countOverlap q r := by
  rw [countOverlap_grid hr hw hu (hm.trans hm'.symm)]
  simp only [gridMat,sum_mul_sum]
  simp_rw [sum_comm (s := (univ : Finset (Fin m))) (t := range q)]
  rw [sum_comm (s := range r)]
  refine sum_congr rfl fun i hi => ?_
  simp_rw [sum_comm (s := (univ : Finset (Fin m))) (t := range r)]
  refine sum_congr rfl fun j _ => pair_block_sum ?_
  intro k hk
  rw [mem_range,← hm]
  exact (mem_Ico.mp hk).2.trans_le (Nat.mul_le_mul_right w (mem_range.mp hi))

/-- The trace of the product of two grid averaging matrices is the overlap
specified by the ordered pair of counts, including the diagonal. -/
theorem grid_pair_trace {n m : ℕ} {w q : Fin n → ℕ} (_hs : StrictMono q)
    (hq : ∀ i, 0 < q i ∧ 0 < w i ∧ q i*w i = m) (i j : Fin n) :
    (∑ a : Fin m, ∑ b : Fin m, gridMat m (w i) (q i) a b * gridMat m (w j) (q j) b a) =
      menuTrace q i j := by
  have h (a b : Fin n) := pair_overlap (hq b).1 (hq a).2.1 (hq b).2.1 (hq a).2.2 (hq b).2.2
  rcases lt_trichotomy i j with hij | hij | hij
  · rw [h]
    simp [menuTrace,hij.ne,min_eq_left hij.le,max_eq_right hij.le]
  · subst j
    rw [h,countOverlap_eq (hq i).1 le_rfl]
    simp [menuTrace]
  · rw [sum_comm]
    simp_rw [mul_comm (gridMat m (w i) (q i) _ _)]
    rw [h]
    simp [menuTrace,hij.ne',min_eq_right hij.le,max_eq_left hij.le]

end OracleCount.PseudoRegular
