module
public import GridCounts.StableSparseReturns
public import GridCounts.StableRim
import Mathlib.Tactic

/-! # Low knots on an ordered run

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Account separately for removed knots, endpoint contacts, failed rises and well-spaced returns. The rim and height tests both use the original rival.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {S : Set ℝ} {r h A s : ℝ} {W : ℝ → ℝ}
  {x y w : ℕ → ℝ} {j m n M : ℕ} {g : ℕ → ℕ}

theorem Route.sparse_loss (hx : Route S 0 r x j) (hw : Route S 0 r w n)
    (hg : ∀ e ≤ m, g e ≤ n ∧ w (g e) = y e)
    (hmono : StrictMonoOn g (Set.Iic m)) (hn : g m = n) (B : Finset ℕ) :
    (orderedKnots W h M w n x j).card ≤
      (heightOff W A w n x j).card + (rimKnots W s A x j w n).card +
      (n-m) + B.card + (sparseReturns W h A s M B g x j y m w n).card := by
  let J := (range m).image g
  let I := sparseReturns W h A s M B g x j y m w n
  have hj : J ⊆ range n := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    have hem := mem_range.mp he
    exact mem_range.mpr ((hmono hem.le (le_refl m) hem).trans_eq hn)
  have hc : (range n \ J).card = n-m := by
    rw [card_sdiff_of_subset hj,card_range]
    have hJ : J.card = m := by
      refine (card_image_of_injOn (f:=g) ?_).trans (card_range m)
      exact fun _ he _ hf => hmono.injOn (mem_range.mp he).le (mem_range.mp hf).le
    rw [hJ]
  let V := heightOff W A w n x j ∪ rimKnots W s A x j w n
  let L := orderedKnots W h M w n x j \ V
  have hl : L.image Nat.succ ⊆ (range n \ J) ∪ (B ∪ I).image g := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨hi,hv⟩ := mem_sdiff.mp hi
    have hmiss := (mem_filter.mp hi).1
    have hi' := (mem_filter.mp hmiss).2.1
    by_cases he : i+1 ∈ J
    · obtain ⟨e,he,heq⟩ := mem_image.mp he
      refine mem_union_right _ (mem_image.mpr ⟨e,?_,heq⟩)
      by_cases hb : e ∈ B
      · exact mem_union_left _ hb
      obtain ⟨a,ha,h₁,h₂⟩ := hx.missing_bracket hw hmiss
      have hA : |W (w (i+1))-splitChord W (w (i+1)) (x a) (x (a+1))| ≤ A := by
        by_contra! h
        exact hv (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),a,ha,h₁,h₂,h⟩))
      have hr : ¬ (w (i+1)-x a ≤ s ∨ x (a+1)-w (i+1) ≤ s) := by
        intro h
        exact hv (mem_union_right _ (mem_filter.mpr
          ⟨mem_range.mpr (by omega),hi',a,ha,h₁,h₂,h,hA⟩))
      rw [not_or,not_le,not_le] at hr
      refine mem_union_right _ (mem_filter.mpr ⟨he,hb,⟨i,hi,heq⟩,a,ha,?_⟩)
      rw [← (hg e (mem_range.mp he).le).2,heq]
      exact ⟨hr.1.le,hr.2.le,hA⟩
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_range.mpr (by omega),he⟩)
  have hL : L.card ≤ n-m + (B.card + I.card) := by
    rw [← card_image_of_injective L Nat.succ_injective,← hc]
    exact (card_le_card hl).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_image_le.trans (card_union_le _ _)) _))
  have ho : (orderedKnots W h M w n x j).card ≤ V.card + L.card := by
    refine (card_le_card (show orderedKnots W h M w n x j ⊆ V ∪ L from ?_)).trans
      (card_union_le _ _)
    intro i hi
    by_cases h : i ∈ V
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩)
  have := card_union_le (heightOff W A w n x j) (rimKnots W s A x j w n)
  unfold V at ho
  unfold I at hL
  omega

end OracleCount.GridCone
