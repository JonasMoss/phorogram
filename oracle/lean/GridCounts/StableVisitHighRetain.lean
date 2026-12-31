module
public import GridCounts.StableVisitBoundedEnds
import Mathlib.Tactic

/-! # Keeping the signed difference on the inner rival run

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Remove the exterior vertices and up to two shared endpoints.
Keep the pairs where at least half the original signed difference
remains. Charge omitted pairs to the same loss.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {ι : Type} {X Y : VisitSections ι} {Z : Finset ℝ} {W W' : ℝ → ℝ}
    {S : Set ℝ} {L b B E G F ζ M σ A η N T : ℝ}
    {Z' : Finset ℝ} {K t ρ d : ℝ} {P : ℕ}


private theorem visit_signed_shrink {α : Type} {I : Finset α} {g f l : α → ℝ}
    (hg : ∀ i ∈ I, g i ≤ f i + l i) (hl : ∀ i ∈ I, 0 ≤ l i)
    (ht : T/16 ≤ ∑ i ∈ I, g i) (he : (∑ i ∈ I, l i) ≤ T/48) :
    T/48 ≤ ∑ i ∈ I with g i/2 ≤ f i, f i := by
  have h : (∑ i ∈ I, g i) ≤ ∑ i ∈ I, ((if g i/2 ≤ f i then f i else 0) + 2*l i) := by
    refine sum_le_sum fun i hi => ?_
    split <;> linarith [hg i hi,hl i hi]
  rw [sum_add_distrib,← sum_filter,← mul_sum] at h
  linarith only [h,ht,he]

theorem visit_high_retain {I : Finset (ι × VisitRegion Z)}
    {U V : ι × VisitRegion Z → Finset ℕ}
    (hx : Route S 0 L X.x X.j) (hy : Route S 0 L Y.x Y.j)
    (hj : ∀ i, X.b i ≤ X.j) (hm : ∀ i, Y.b i ≤ Y.j)
    (hu : ∀ i ∈ I, U i ⊆ X.piece Z i) (hv : ∀ i ∈ I, V i ⊆ Y.piece Z i)
    (hf : ∀ i ∈ I, visitFreeEnd W' X.x Y.x X.j Y.j (U i) (V i))
    (hl : ∀ i, visitReturns W B 0 X Y Z i = ∅)
    (hc : (I.card:ℝ) ≤ 13*E) (hF : 1 ≤ F) (hσ : |σ| ≤ 1)
    (h₂ : Y.endBound X Z F G) (he : T/16 + 2*(3*G+F*(20*(12*E))) ≤ T/8)
    (ht : T/16 ≤ ∑ i ∈ I, σ*visitVertexGap (U i) (V i)) :
    let g i := σ*visitVertexGap (U i) (V i)
    let f i := σ*visitVertexGap (U i) (visitHigh W B X Y (U i) (V i))
    T/48 ≤ ∑ i ∈ I with g i/2 ≤ f i, f i := by
  intro g f
  let H i := visitHigh W B X Y (U i) (V i)
  let l i := ((V i).card:ℝ) - (H i).card
  have h₀ (i) (_ : i ∈ I) : 0 ≤ l i := sub_nonneg.mpr
    (Nat.cast_le.mpr (card_le_card (show H i ⊆ V i from filter_subset _ _)))
  refine visit_signed_shrink (g:=g) (f:=f) ?_ h₀ ht ?_
  · intro i hi
    have h := mul_le_mul_of_nonneg_right ((neg_le_abs σ).trans hσ) (h₀ i hi)
    change σ*visitVertexGap (U i) (V i) ≤ σ*visitVertexGap (U i) (H i) + l i
    unfold visitVertexGap l
    unfold l at h
    linarith only [h]
  have ha := visit_inner_rival h₂ I U V hv hf
  have hi : (∑ i ∈ I, ((visitInnerEnd X Y (U i) (V i)).card:ℝ)) ≤
      ∑ i ∈ I, (((H i).card:ℝ)+2) := by
    refine sum_le_sum fun i hi => ?_
    have h := visit_inner_high (W:=W) (B:=B) hx hy (hj i.1) (hm i.1) (hu i hi) (hv i hi) (hf i hi)
    simpa only [hl i,card_empty,Nat.cast_zero,add_zero] using h
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hi
  unfold l
  rw [sum_sub_distrib]
  linarith only [ha,hi,mul_le_mul_of_nonneg_left hc (zero_le_one.trans hF),
    mul_le_mul_of_nonneg_right hF (Nat.cast_nonneg I.card),he,Nat.cast_nonneg (α:=ℝ) I.card]

end OracleCount.GridCone
