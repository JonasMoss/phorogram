module
public import Mathlib.Tactic

/-! # Comparable counts on ends with a large difference

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Apply the two local count bounds to the ends with extreme ratios.
The lower cutoff absorbs the two endpoint charges per end.
-/

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {ι : Type} {I : Finset ι} {X Y g : ι → ℝ} {A T : ℝ}

private theorem visit_end_excess (hA : 1 ≤ A)
    (hl : ∀ i ∈ I, 16*A ≤ g i) (hu : ∀ i ∈ I, g i ≤ X i + Y i)
    (hy : ∀ i ∈ I, 0 ≤ Y i)
    (hc : ∀ J ⊆ I, (∑ i ∈ J, X i) ≤ T + A*(2*(J.card:ℝ)+∑ i ∈ J, Y i)) :
    (∑ i ∈ I with 4*A*Y i < X i, g i) ≤ 4*T := by
  let J := I.filter fun i => 4*A*Y i < X i
  have h : ∑ i ∈ J, (g i + 4*A*(2 + Y i)) ≤ ∑ i ∈ J, 4*X i := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have hY := mul_le_mul_of_nonneg_right hA (hy i hi)
    linarith only [he,hY,hy i hi,hl i hi,hu i hi]
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h
  change (∑ i ∈ J, g i) ≤ 4*T
  linarith only [h,hc J (filter_subset _ _)]

theorem visit_end_ratio (hA : 1 ≤ A)
    (hl : ∀ i ∈ I, 16*A ≤ g i) (hu : ∀ i ∈ I, g i ≤ X i + Y i)
    (hx : ∀ i ∈ I, 0 ≤ X i) (hy : ∀ i ∈ I, 0 ≤ Y i)
    (hc : ∀ J ⊆ I, (∑ i ∈ J, X i) ≤ T + A*(2*(J.card:ℝ)+∑ i ∈ J, Y i))
    (hd : ∀ J ⊆ I, (∑ i ∈ J, Y i) ≤ T + A*(2*(J.card:ℝ)+∑ i ∈ J, X i)) :
    (∑ i ∈ I, g i) ≤ 8*T + ∑ i ∈ I with X i ≤ 4*A*Y i ∧ Y i ≤ 4*A*X i, g i := by
  have h₁ := visit_end_excess hA hl hu hy hc
  have h₂ := visit_end_excess hA hl (fun i hi => (hu i hi).trans_eq (add_comm _ _)) hx hd
  rw [show 8*T = 4*T + 4*T by ring]
  refine le_trans ?_ (add_le_add_left (add_le_add h₁ h₂) _)
  simp only [sum_filter,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hg := hl i hi
  split_ifs <;> grind

end OracleCount.GridCone
