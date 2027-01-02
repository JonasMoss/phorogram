module
public import GridCounts.StableVisitHighEnd
import Mathlib.Tactic

/-! # Counting knots inside the time span of a partner

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Each of the two exterior parts of a rival end contains no reference knot
between any two of its vertices. Apply the end bound to the two parts
separately, then to the full reference end against the inner rival knots.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visit_inner_rival {ι : Type} {X Y : VisitSections ι} {Z : Finset ℝ}
    {W : ℝ → ℝ} {F G : ℝ}
    (h₂ : Y.endBound X Z F G)
    (I : Finset (ι × VisitRegion Z)) (U V : ι × VisitRegion Z → Finset ℕ)
    (hv : ∀ i ∈ I, V i ⊆ Y.piece Z i)
    (hfree : ∀ i ∈ I, visitFreeEnd W X.x Y.x X.j Y.j (U i) (V i)) :
    ∑ i ∈ I, ((V i).card:ℝ) ≤
      2*G + F*(4*(I.card:ℝ)) + ∑ i ∈ I, ((visitInnerEnd X Y (U i) (V i)).card:ℝ) := by
  let M i := visitInnerEnd X Y (U i) (V i)
  let L i := (V i).filter fun n => ∀ a ∈ U i, Y.x n < X.x a
  let R i := (V i).filter fun n => ∀ a ∈ U i, X.x a < Y.x n
  have hl : (∑ i ∈ I, ((L i).card:ℝ)) ≤ G + F*(2*(I.card:ℝ)) := by
    suffices h : ∀ i ∈ I, visitContains Y.x X.x X.j (L i) ∅ by
      simpa using h₂ L (fun _ => ∅) I
        (fun i hi _ hn => hv i hi (mem_filter.mp hn).1) h
    intro i hi l hl r hr n hn h₃ h₄
    have hn' := (hfree i hi).2.1 l (mem_filter.mp hl).1 r (mem_filter.mp hr).1 n hn h₃ h₄
    exact (h₄.not_gt ((mem_filter.mp hr).2 n hn')).elim
  have hr : (∑ i ∈ I, ((R i).card:ℝ)) ≤ G + F*(2*(I.card:ℝ)) := by
    suffices h : ∀ i ∈ I, visitContains Y.x X.x X.j (R i) ∅ by
      simpa using h₂ R (fun _ => ∅) I
        (fun i hi _ hn => hv i hi (mem_filter.mp hn).1) h
    intro i hi l hl r hr n hn h₃ h₄
    have hn' := (hfree i hi).2.1 l (mem_filter.mp hl).1 r (mem_filter.mp hr).1 n hn h₃ h₄
    exact (h₃.not_gt ((mem_filter.mp hl).2 n hn')).elim
  have hcount (i) (_ : i ∈ I) : ((V i).card:ℝ) ≤
      ((L i).card:ℝ) + (R i).card + (M i).card := by
    have hcov : V i ⊆ (L i ∪ R i) ∪ M i := by
      intro n hn
      by_cases h : ∃ l ∈ U i, X.x l ≤ Y.x n
      · obtain ⟨l,hl,h₃⟩ := h
        by_cases h : ∃ r ∈ U i, Y.x n ≤ X.x r
        · obtain ⟨r,hr,h₄⟩ := h
          exact mem_union_right _ (mem_filter.mpr ⟨hn,l,hl,r,hr,h₃,h₄⟩)
        push Not at h
        exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hn,h⟩))
      push Not at h
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hn,h⟩))
    exact_mod_cast (card_le_card hcov).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hs := sum_le_sum hcount
  simp only [sum_add_distrib] at hs
  change _ ≤ 2*G + F*(4*(I.card:ℝ)) + ∑ i ∈ I, ((M i).card:ℝ)
  linarith only [hs,hl,hr]

theorem visit_inner_total {ι : Type} {X Y : VisitSections ι} {Z : Finset ℝ}
    {W : ℝ → ℝ} {F G : ℝ} (hF : 1 ≤ F)
    (h₁ : X.endBound Y Z F G) (h₂ : Y.endBound X Z F G)
    (I : Finset (ι × VisitRegion Z)) (U V : ι × VisitRegion Z → Finset ℕ)
    (hu : ∀ i ∈ I, U i ⊆ X.piece Z i) (hv : ∀ i ∈ I, V i ⊆ Y.piece Z i)
    (hfree : ∀ i ∈ I, visitFreeEnd W X.x Y.x X.j Y.j (U i) (V i)) :
    ∑ i ∈ I, (((U i).card:ℝ) + (V i).card) ≤
      3*G + F*(6*(I.card:ℝ) + 2*∑ i ∈ I, ((visitInnerEnd X Y (U i) (V i)).card:ℝ)) := by
  let M i := visitInnerEnd X Y (U i) (V i)
  have hm := h₁ U M I hu (fun i hi l hl r hr n hn h₃ h₄ =>
    mem_filter.mpr ⟨(hfree i hi).1 l hl r hr n hn h₃ h₄,l,hl,r,hr,h₃,h₄⟩)
  have hs := visit_inner_rival h₂ I U V hv hfree
  rw [sum_add_distrib]
  have hnonneg : 0 ≤ ∑ i ∈ I, ((M i).card:ℝ) := by positivity
  change _ ≤ 3*G + F*(6*(I.card:ℝ) + 2*∑ i ∈ I, ((M i).card:ℝ))
  linarith only [hs,hm,mul_le_mul_of_nonneg_right hF hnonneg]

end OracleCount.GridCone
