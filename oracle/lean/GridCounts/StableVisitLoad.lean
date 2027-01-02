module
public import GridCounts.StableVisitOffset
public import GridCounts.StableVisitDomination
import Mathlib.Tactic

/-! # Charging disjoint blocks through the same reference

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A shift makes few rival starts straddle boundaries. Then every union
of blocks pays for its interior starts using the reference knots in
that same union. The terminal knot contributes at most once.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def visitLoad (b : ℝ) (N r : ℕ) (x : ℕ → ℝ) (j i : ℕ) : ℝ :=
  ((range j).filter fun l => visitBlock b N r (x l) = i).card

variable {S : Set ℝ} {x y : ℕ → ℝ} {j m N r : ℕ} {L b A e : ℝ}

theorem visitLoad_sum (b : ℝ) (N r : ℕ) (x : ℕ → ℝ) (j : ℕ) (J : Finset ℕ) :
    ∑ i ∈ J, visitLoad b N r x j i =
      (((range j).filter fun l => visitBlock b N r (x l) ∈ J).card:ℝ) := by
  have h (i : ℕ) : visitLoad b N r x j i =
      ∑ l ∈ range j, if visitBlock b N r (x l) = i then (1:ℝ) else 0 := by
    simp only [visitLoad,sum_boole]
  simp_rw [h]
  rw [sum_comm]
  simp [sum_boole]

theorem visitLoad_total {I : Finset ℕ} (h : (range j).image (fun i => visitBlock b N r (x i)) ⊆ I) :
    ∑ i ∈ I, visitLoad b N r x j i = j := by
  rw [visitLoad_sum,filter_eq_self.mpr (fun l hl => h (mem_image_of_mem _ hl)),card_range]

theorem visitDomination.blocks (h : visitDomination x j y m b A e)
    (hx : Route S 0 L x j) (hy : Route S 0 L y m) (hb : 0 < b) (hA : 0 < A)
    (hN : 0 < N) (r : ℕ) (J : Finset ℕ) :
    ∑ i ∈ J, visitLoad b N r y m i ≤ e + A + (visitBoundary b N r y m).card +
      A*∑ i ∈ J, visitLoad b N r x j i := by
  let I := (range m).filter fun i => visitBlock b N r (y i) ∈ J
  let U := (range j).filter fun s => visitBlock b N r (x s) ∈ J
  let V := visitBoundary b N r y m
  have hc : ((I \ V).card:ℝ) ≤ e + A*(insert j U).card := by
    refine h _ _ (sdiff_subset.trans (filter_subset _ _)) ?_
    intro i hi s hs hdist
    rcases hs.eq_or_lt with rfl|hs
    · exact mem_insert_self _ _
    obtain ⟨hi,hv⟩ := mem_sdiff.mp hi
    obtain ⟨hi,hj⟩ := mem_filter.mp hi
    have hf := visitBlock_eq hb hN (hy.site (mem_range.mp hi).le).2.1
      (hx.site hs.le).2.1 hdist (r:=r)
      (fun h => hv (mem_filter.mpr ⟨hi,.inl h⟩)) (fun h => hv (mem_filter.mpr ⟨hi,.inr h⟩))
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr hs,hf ▸ hj⟩)
  have hu : ((insert j U).card:ℝ) ≤ U.card + (1:ℝ) := by exact_mod_cast card_insert_le j U
  have hi : (I.card:ℝ) ≤ (I \ V).card + (V.card:ℝ) := by
    exact_mod_cast (card_le_card (show I ⊆ I \ V ∪ V from fun i hi =>
      mem_union.mpr (or_iff_not_imp_right.mpr fun h => mem_sdiff.mpr ⟨hi,h⟩))).trans
      (card_union_le _ _)
  rw [visitLoad_sum,visitLoad_sum]
  change (I.card:ℝ) ≤ e + A + V.card + A*U.card
  linarith only [hc,hi,mul_le_mul_of_nonneg_left hu hA.le]

end OracleCount.GridCone
