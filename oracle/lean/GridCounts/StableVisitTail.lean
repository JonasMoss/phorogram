module
public import GridCounts.StableVisitSurplus
public import GridCounts.StableVisitLoad
public import GridCounts.StableVisitBlockCount
import Mathlib.Tactic

/-! # Absolute error outside blocks with comparable count differences

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Only keep blocks with a fixed relative difference and with a lower
bound on both counts. The ignored absolute differences are controlled
by the two inequalities for unions of blocks.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def visitRetained (I : Finset ℕ) (X Y : ℕ → ℝ) (s A c : ℝ) :=
  surplusBlocks I X Y s A c ∪ surplusBlocks I Y X s A c

variable {I : Finset ℕ} {X Y : ℕ → ℝ} {s A c e : ℝ}

private theorem visit_ignored {J : Finset ℕ} (hs : 0 ≤ s) (ha : 0 < A)
    (hc : 0 < c) (he : 0 ≤ e)
    (hx : ∀ i ∈ I, 0 ≤ X i) (hy : ∀ i ∈ I, 0 ≤ Y i)
    (h : ∀ U : Finset ℕ, U ⊆ I → ∑ i ∈ U, Y i ≤ e + A * ∑ i ∈ U, X i)
    (hJ : J ⊆ I) (hno : ∀ i ∈ J, i ∉ surplusBlocks I X Y s A c) :
    ∑ i ∈ J, (Y i-X i) ≤ 3*e + A*s*I.card + c * ∑ i ∈ I, X i := by
  have h₁ := visit_surplus (I:=J) hs ha hc he (fun i hi => hx i (hJ hi))
    (fun i hi => hy i (hJ hi)) (fun U hu => h U (hu.trans hJ))
  have hem : surplusBlocks J X Y s A c = ∅ := by
    refine eq_empty_of_forall_notMem fun i hi => ?_
    obtain ⟨hj,hp⟩ := mem_filter.mp hi
    exact hno i hj (mem_filter.mpr ⟨hJ hj,hp⟩)
  rw [hem,sum_empty,zero_add] at h₁
  exact h₁.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card hJ)) (by positivity))) (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hJ (fun i hi _ => hx i hi)) hc.le))

theorem visit_tail (hs : 0 ≤ s) (ha : 0 < A) (hc : 0 < c) (he : 0 ≤ e)
    (hx : ∀ i ∈ I, 0 ≤ X i) (hy : ∀ i ∈ I, 0 ≤ Y i)
    (h : ∀ U : Finset ℕ, U ⊆ I → ∑ i ∈ U, Y i ≤ e + A * ∑ i ∈ U, X i)
    (h' : ∀ U : Finset ℕ, U ⊆ I → ∑ i ∈ U, X i ≤ e + A * ∑ i ∈ U, Y i) :
    ∑ i ∈ I \ visitRetained I X Y s A c, |Y i-X i| ≤
      2*(3*e + A*s*I.card) + c * (∑ i ∈ I, X i) + c * (∑ i ∈ I, Y i) := by
  let J := I \ visitRetained I X Y s A c
  let P := fun i => X i ≤ Y i
  have h₁ := visit_ignored (J:=J.filter P) hs ha hc he hx hy h
    ((filter_subset _ _).trans sdiff_subset)
    (fun _ hi hm => (mem_sdiff.mp (mem_filter.mp hi).1).2 (mem_union_left _ hm))
  have h₂ := visit_ignored (J:=J.filter fun i => ¬ P i) hs ha hc he hy hx h'
    ((filter_subset _ _).trans sdiff_subset)
    (fun _ hi hm => (mem_sdiff.mp (mem_filter.mp hi).1).2 (mem_union_right _ hm))
  rw [← sum_filter_add_sum_filter_not J P]
  refine (add_le_add (le_trans (le_of_eq ?_) h₁) (le_trans (le_of_eq ?_) h₂)).trans_eq
    (by ring)
  · exact sum_congr rfl fun i hi => abs_of_nonneg (sub_nonneg.mpr (mem_filter.mp hi).2)
  exact sum_congr rfl fun i hi => (abs_sub_comm _ _).trans
    (abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge (mem_filter.mp hi).2)))

end OracleCount.GridCone
