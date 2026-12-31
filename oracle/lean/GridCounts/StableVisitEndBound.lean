module
public import GridCounts.StableVisitEndPack
public import GridCounts.StableVisitRegionCount
import Mathlib.Tactic

/-! # Comparing arbitrary subintervals after cutting

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The same near and far budgets work on all subfamilies of pieces,
with a fixed charge for each of their two extremes.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


/-- Each selected stretch can be compared to the opposite one
using just its own extremes and the knots in that opposite stretch. -/
def VisitSections.endBound {ι : Type} (X Y : VisitSections ι)
    (Z : Finset ℝ) (A G : ℝ) : Prop :=
  ∀ (U V : ι × VisitRegion Z → Finset ℕ) (I : Finset (ι × VisitRegion Z)),
    (∀ i ∈ I, U i ⊆ X.piece Z i) →
    (∀ i ∈ I, ∀ l ∈ U i, ∀ r ∈ U i, ∀ n ≤ Y.j,
      X.x l ≤ Y.x n → Y.x n ≤ X.x r → n ∈ V i) →
    (∑ i ∈ I, ((U i).card:ℝ)) ≤
      G + A*(2*(I.card:ℝ)+∑ i ∈ I, ((V i).card:ℝ))

theorem VisitSections.end_bound {ι : Type} {X Y : VisitSections ι} {S : Set ℝ}
    {L b d G : ℝ} (hx : Route S 0 L X.x X.j)
    (hd : Pairwise (fun i l => Disjoint (Finset.Icc (X.a i) (X.b i)) (Finset.Icc (X.a l) (X.b l))))
    (hj : ∀ i, X.b i < X.j) (Z : Finset ℝ)
    (hfar : ∀ I : Finset ℕ, I ⊆ range X.j → (∀ i ∈ I, ∃ s, i ∈ X.piece Z s) →
      (∀ i ∈ I, ∀ n ≤ Y.j, b < |X.x i - Y.x n|) → (I.card:ℝ) ≤ G)
    (hb : 0 < b) (hd' : 0 < d) (t : ℝ) (hclip : (X.j:ℝ) - bridgeClip t d X.x X.j ≤ G/2) :
    X.endBound Y Z ((1+2*b*t^2/d)*2) (G+G/2) := by
  intro U V I hi hc
  have h₁ : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → Disjoint (U i) (U i') :=
    fun i h i' h' hne => (X.piece_disjoint hd Z hne).mono (hi i h) (hi i' h')
  have h₂ : ∀ i ∈ I, U i ⊆ range X.j := by
    intro i h l hl
    exact mem_range.mpr ((mem_Icc.mp (mem_filter.mp (hi i h hl)).1).2.trans_lt (hj i.1))
  refine (visit_end_pack (G:=G) (y:=Y.x) (m:=Y.j) (V:=V) hx h₁ h₂ hc ?_ hb hd' t).trans ?_
  · exact fun A hA hh => hfar A hA (fun l hl => by
      obtain ⟨i,hm,hu⟩ := hh l hl
      exact ⟨i,hi i hm hu⟩)
  rw [← add_assoc]
  exact add_le_add (add_le_add le_rfl hclip) le_rfl

end OracleCount.GridCone
