module
public import GridCounts.StableVisitCore
import Mathlib.Tactic

/-! # Counting the starts lost on passing to the two cores

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A start has a unique block. Subtract the core counts on any chosen
subfamily to charge precisely the discarded starts, including those
outside the subfamily.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visitCore_sum (b : ℝ) (N r : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ)
    (I : Finset ℕ) :
    (∑ i ∈ I, ((visitCore b N r x j y m i).card:ℝ)) =
      (((range j).filter fun n =>
        let i := visitBlock b N r (x n)
        i ∈ I ∧ n ∈ visitCore b N r x j y m i).card:ℝ) := by
  let C := visitCore b N r x j y m
  have hm {i n : ℕ} (hn : n ∈ C i) : n ∈ range j ∧ visitBlock b N r (x n) = i :=
    mem_filter.mp (mem_filter.mp hn).1
  have he : ((range j).filter fun n =>
      let i := visitBlock b N r (x n)
      i ∈ I ∧ n ∈ C i) = I.biUnion C := by
    ext n
    constructor
    · intro hn
      exact mem_biUnion.mpr ⟨_,(mem_filter.mp hn).2⟩
    intro hn
    obtain ⟨i,hi,hn⟩ := mem_biUnion.mp hn
    obtain ⟨hj,rfl⟩ := hm hn
    exact mem_filter.mpr ⟨hj,hi,hn⟩
  have hd : Set.PairwiseDisjoint (↑I) C := by
    intro i _ l _ hil
    exact disjoint_left.mpr fun _ hi hl => hil ((hm hi).2.symm.trans (hm hl).2)
  rw [he,card_biUnion hd,Nat.cast_sum]

def visitCoreLost (b : ℝ) (N r : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ)
    (I J : Finset ℕ) :=
  (range j).filter fun n =>
    let i := visitBlock b N r (x n)
    i ∈ I ∧ ¬ (i ∈ J ∧ n ∈ visitCore b N r x j y m i)

theorem visitCore_loss (b : ℝ) (N r : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ)
    {I J : Finset ℕ} (hJ : J ⊆ I) :
    (∑ i ∈ I, visitLoad b N r x j i) - (∑ i ∈ J, ((visitCore b N r x j y m i).card:ℝ)) =
      (visitCoreLost b N r x j y m I J).card := by
  let A := (range j).filter fun n => visitBlock b N r (x n) ∈ I
  let B := (range j).filter fun n =>
    let i := visitBlock b N r (x n)
    i ∈ J ∧ n ∈ visitCore b N r x j y m i
  have hs : B ⊆ A := by
    intro n hn
    obtain ⟨hj,hi,_⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hj,hJ hi⟩
  have he : visitCoreLost b N r x j y m I J = A \ B := by
    ext n
    simp only [visitCoreLost,A,B,mem_filter,mem_sdiff]
    tauto
  rw [visitLoad_sum,visitCore_sum,he,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]

end OracleCount.GridCone
