module
public import GridCounts.StableVisitSparseComparison
import Mathlib.Tactic

/-! # Cutting out all returns to the reference band

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
An extra cut can destroy a return but cannot create one. Insert the
time of each returning rival vertex and keep the conclusion for every
further subdivision.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {ι : Type} {X Y : VisitSections ι} {Z Z' : Finset ℝ}
    {W : ℝ → ℝ} {B E : ℝ}

private theorem visit_return_parent (hz : Z ⊆ Z') (i : ι × VisitRegion Z') :
    ∃ j : ι × VisitRegion Z, ∀ A : VisitSections ι, A.piece Z' i ⊆ A.piece Z j := by
  refine ⟨(i.1,⟨i.2.val ∩ Z,mem_powerset.mpr inter_subset_right⟩),?_⟩
  intro A n hn
  obtain ⟨ha,hn,he⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨ha,fun h => hn (hz h),Subtype.ext ?_⟩
  change Z.filter (· < A.x n) = i.2.val ∩ Z
  rw [← he]
  ext t
  change t ∈ Z.filter (· < A.x n) ↔ t ∈ Z'.filter (· < A.x n) ∩ Z
  simp only [mem_filter,mem_inter]
  exact ⟨fun h => ⟨⟨hz h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

theorem visit_return_cuts [Fintype ι]
    (he : (∑ i, ((visitReturns W B 0 X Y Z i).card:ℝ)) ≤ E) :
    ∃ C : Finset ℝ, (C.card:ℝ) ≤ E ∧ ∀ Z' : Finset ℝ, Z ⊆ Z' → C ⊆ Z' →
      ∀ i, visitReturns W B 0 X Y Z' i = ∅ := by
  let U := visitReturns W B 0 X Y Z
  let C := (univ.biUnion U).image Y.x
  refine ⟨C,?_,?_⟩
  · have h : C.card ≤ ∑ i, (U i).card := card_image_le.trans card_biUnion_le
    exact (Nat.cast_le (α:=ℝ) |>.mpr h).trans (by rw [Nat.cast_sum]; exact he)
  intro Z' hz hc i
  obtain ⟨j,h⟩ := visit_return_parent hz i
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro n hn
  obtain ⟨hy,a,hx,hx',ht⟩ := mem_filter.mp hn
  have hj : n ∈ U j := mem_filter.mpr ⟨h Y hy,a,h X hx,h X hx',ht⟩
  exact (mem_filter.mp hy).2.1 (hc (mem_image_of_mem _ (mem_biUnion.mpr ⟨j,mem_univ _,hj⟩)))

end OracleCount.GridCone
