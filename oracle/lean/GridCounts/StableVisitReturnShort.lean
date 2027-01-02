module
public import GridCounts.StableVisitReturns
public import GridCounts.StableVisitOneSide
import Mathlib.Tactic

/-! # Counting the returns that span no knot

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
If the returning knots all lie inside one edge, use the subinterval
count bound with an empty opposite set. On all other pieces the
returning indices give distinct sites for the simultaneous splice.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {ι : Type} {X Y : VisitSections ι} {Z : Finset ℝ} {i : ι × VisitRegion Z}
    {W : ℝ → ℝ} {H s L R : ℝ} {S : Set ℝ}


theorem VisitSections.piece_charge [Fintype ι] {b : ℝ}
    (hy : Route S L R Y.x Y.j)
    (hd : Pairwise (fun i l => Disjoint (Finset.Icc (Y.a i) (Y.b i)) (Finset.Icc (Y.a l) (Y.b l))))
    (hm : ∀ i, Y.b i ≤ Y.j) (hι : (Fintype.card ι:ℝ) ≤ b) (hz : (Z.card:ℝ) ≤ b)
    {I : Finset (ι × VisitRegion Z)} (hi : ∀ i ∈ I, (Y.piece Z i).Nonempty) :
    (I.card:ℝ) ≤ 2*b := by
  have hsub : I ⊆ univ.filter fun i => (Y.piece Z i).Nonempty :=
    fun _ h => mem_filter.mpr ⟨mem_univ _,hi _ h⟩
  have h := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card hsub).trans (Y.piece_card hy hd hm Z))
  rw [Nat.cast_add] at h
  exact h.trans ((add_le_add hι hz).trans_eq (two_mul _).symm)

theorem VisitSections.return_short [Fintype ι] {b A G : ℝ}
    (hy : Route S L R Y.x Y.j)
    (hd : Pairwise (fun i l => Disjoint (Finset.Icc (Y.a i) (Y.b i)) (Finset.Icc (Y.a l) (Y.b l))))
    (hm : ∀ i, Y.b i ≤ Y.j) (hι : (Fintype.card ι:ℝ) ≤ b) (hz : (Z.card:ℝ) ≤ b)
    (he : Y.endBound X Z A G) (hA : 0 ≤ A) (U : ι × VisitRegion Z → Finset ℕ)
    (hu : ∀ i, U i ⊆ Y.piece Z i) :
    ∑ i, ((U i).card:ℝ) ≤
      (∑ i with visitSpans X Y (U i), ((U i).card:ℝ)) + (G + A*(4*b)) := by
  let P i := visitSpans X Y (U i)
  let I := univ.filter fun i => ¬ P i
  let J := I.filter fun i => (U i).Nonempty
  have hcard : (J.card:ℝ) ≤ 2*b := Y.piece_charge hy hd hm hι hz
    (fun i hi => (mem_filter.mp hi).2.mono (hu i))
  have hJ : (∑ i ∈ J, ((U i).card:ℝ)) = ∑ i ∈ I, ((U i).card:ℝ) := by
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    simp [not_nonempty_iff_eq_empty.mp (fun h => hn (mem_filter.mpr ⟨hi,h⟩))]
  have hc := he U (fun _ => ∅) J (fun i _ => hu i) (by
    intro i hi l hl r hr n hn h₁ h₂
    exact False.elim ((mem_filter.mp (mem_filter.mp hi).1).2 ⟨l,hl,r,hr,n,hn,h₁,h₂⟩))
  simp only [hJ,card_empty,Nat.cast_zero,sum_const_zero,add_zero] at hc
  rw [← sum_filter_add_sum_filter_not univ P]
  exact add_le_add le_rfl (hc.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (by linarith only [hcard]) hA)))

theorem VisitSections.return_times {I : Finset (ι × VisitRegion Z)}
    (hy : Route S L R Y.x Y.j)
    (hd : Pairwise (fun i l => Disjoint (Finset.Icc (Y.a i) (Y.b i)) (Finset.Icc (Y.a l) (Y.b l))))
    (hm : ∀ i, Y.b i ≤ Y.j) (U : ι × VisitRegion Z → Finset ℕ)
    (hu : ∀ i, U i ⊆ Y.piece Z i) :
    (((I.biUnion U).image Y.x).card:ℝ) = ∑ i ∈ I, ((U i).card:ℝ) := by
  have hk {n} (hn : n ∈ I.biUnion U) : n ≤ Y.j := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hn
    exact Y.piece_le (hm i.1) (hu i hi)
  rw [card_image_of_injOn (fun _ hn _ hn' => hy.mono.injOn (hk hn) (hk hn')),
    card_biUnion (fun i _ l _ h => (Y.piece_disjoint hd Z h).mono (hu i) (hu l)),Nat.cast_sum]

end OracleCount.GridCone
