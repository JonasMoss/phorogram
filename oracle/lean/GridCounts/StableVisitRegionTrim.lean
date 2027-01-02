module
public import GridCounts.StableVisitRegion
import Mathlib.Tactic

/-! # Counting the two remaining ends by their vertices

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Count each remaining bin by its starting vertex. The two sets of
starts are disjoint even when the removed section is empty.
-/

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visitTrim.vertices {R : ℕ → ℕ → Prop} {a b c d l h r t : ℕ}
    (ht : visitTrim R a b c d l h r t) :
    ∃ A B C D : Finset ℕ, A ⊆ Finset.Icc a b ∧ B ⊆ Finset.Icc a b ∧
      C ⊆ Finset.Icc c d ∧ D ⊆ Finset.Icc c d ∧ Disjoint A B ∧ Disjoint C D ∧
      (∀ i ∈ A, i+1 ∈ A → ∀ n ∈ C, n+1 ∈ C → ¬ R i n) ∧
      (∀ i ∈ B, i+1 ∈ B → ∀ n ∈ D, n+1 ∈ D → ¬ R i n) ∧
      ((A.card:ℝ) - C.card + ((B.card:ℝ) - D.card)) =
        visitGapBins a l c r + visitGapBins h b t d := by
  obtain ⟨ha,hl,hb,hc,hr,hd,h₁,h₂,_⟩ := ht
  refine ⟨Ico a l,Ico h b,Ico c r,Ico t d,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact mem_Icc.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.le.trans (hl.trans hb)⟩
  · intro i hi
    exact mem_Icc.mpr ⟨(ha.trans hl).trans (mem_Ico.mp hi).1,(mem_Ico.mp hi).2.le⟩
  · intro i hi
    exact mem_Icc.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.le.trans (hr.trans hd)⟩
  · intro i hi
    exact mem_Icc.mpr ⟨(hc.trans hr).trans (mem_Ico.mp hi).1,(mem_Ico.mp hi).2.le⟩
  · exact disjoint_left.mpr fun _ hi hi' =>
      (mem_Ico.mp hi).2.not_ge (hl.trans (mem_Ico.mp hi').1)
  · exact disjoint_left.mpr fun _ hi hi' =>
      (mem_Ico.mp hi).2.not_ge (hr.trans (mem_Ico.mp hi').1)
  · exact fun i hi _ n hn _ => h₁ i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2 n
      (mem_Ico.mp hn).1 (mem_Ico.mp hn).2
  · exact fun i hi _ n hn _ => h₂ i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2 n
      (mem_Ico.mp hn).1 (mem_Ico.mp hn).2
  simp only [Nat.card_Ico,visitGapBins]

end OracleCount.GridCone
