module
public import GridCounts.StableVisitRealizedWindow
import Mathlib.Tactic

/-! # Extracting large terms of a signed sum

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Charge a fixed threshold only at nonzero terms. A relative threshold
costs at most its coefficient times the total weight.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visit_large_relative {ι : Type} [Fintype ι] {g w : ι → ℝ} {M σ N c η C : ℝ}
    (hM : 0 ≤ M) (hη : 0 ≤ η) (hc : ((univ.filter fun i => g i ≠ 0).card:ℝ) ≤ c)
    (hw : ∀ i, 0 ≤ w i) (hb : ∑ i, w i ≤ C) (h : N ≤ σ * ∑ i, g i) :
    N - c*M - η*C ≤ ∑ i with M < σ*g i ∧ η*w i < σ*g i, σ*g i := by
  let P (i : ι) := M < σ*g i ∧ η*w i < σ*g i
  have hi (i : ι) : σ*g i ≤ (if P i then σ*g i else 0) +
      (if g i ≠ 0 then M else 0) + η*w i := by
    have hn := mul_nonneg hη (hw i)
    by_cases hz : g i = 0
    · simpa [hz] using hn
    rw [ite_eq_left hz]
    by_cases hp : P i
    · rw [ite_eq_left hp]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hM) hn
    rw [ite_eq_right hp,zero_add]
    rcases le_or_gt (σ*g i) M with he|he
    · exact le_add_of_le_of_nonneg he hn
    exact le_add_of_nonneg_of_le hM (le_of_not_gt fun ht => hp ⟨he,ht⟩)
  have hs := sum_le_sum (s:=univ) fun i _ => hi i
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,sum_const,nsmul_eq_mul] at hs
  simp only [← mul_sum] at hs
  apply sub_le_iff_le_add.mpr
  apply sub_le_iff_le_add.mpr
  rw [add_right_comm,← mul_sum]
  exact (h.trans hs).trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hc hM)) (mul_le_mul_of_nonneg_left hb hη))

theorem visit_large_terms {ι : Type} [Fintype ι] {g : ι → ℝ} {M σ N c : ℝ}
    (hM : 0 ≤ M) (hc : ((univ.filter fun i => g i ≠ 0).card:ℝ) ≤ c)
    (h : N ≤ σ * ∑ i, g i) :
    N - c*M ≤ ∑ i with M < σ*g i, σ*g i := by
  have hs := visit_large_relative (w:=fun _ => 0) (η:=0) (C:=0) hM le_rfl hc
    (fun _ => le_rfl) (by simp) h
  rw [zero_mul,sub_zero] at hs
  refine hs.trans_eq (sum_congr (filter_congr fun i _ => ?_) fun _ _ => rfl)
  exact and_iff_left_of_imp (fun hi => hM.trans_lt hi)

end OracleCount.GridCone
