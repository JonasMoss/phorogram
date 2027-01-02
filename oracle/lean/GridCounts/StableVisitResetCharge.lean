module
public import GridCounts.StableVisitResetPrice
import Mathlib.Tactic

/-! # Accounting for disjoint improvements by their knot times

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the times of the selected knots, excluding the final endpoint,
to sum over both paths without aligning the index sets.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r v γ s R : ℝ} {W : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {x y z : ℕ → ℝ} {j m n a b c d : ℕ} {N : Finset ℝ}

def visitInside (A : Finset ℝ) (l r : ℝ) := A.filter fun p => l ≤ p ∧ p ≤ r

theorem visitInside.sum {ι : Type} {I : Finset ι} {L U : ι → ℝ}
    (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → U i < L j ∨ U j < L i) (A : Finset ℝ) :
    ∑ i ∈ I, ((visitInside A (L i) (U i)).card:ℝ) ≤ A.card := by
  have hd : (↑I : Set ι).PairwiseDisjoint (fun i => visitInside A (L i) (U i)) := by
    intro i hi j hj hn
    refine disjoint_left.mpr fun p hp hp' => ?_
    obtain ⟨_,hl,hr⟩ := mem_filter.mp hp
    obtain ⟨_,hl',hr'⟩ := mem_filter.mp hp'
    exact (h i hi j hj hn).elim (fun he => he.not_ge (hl'.trans hr)) (fun he => he.not_ge (hl.trans hr'))
  rw [← Nat.cast_sum,← card_biUnion hd]
  exact Nat.cast_le.mpr (card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _))

theorem Route.visit_inside_card (hx : Route S l r x j) (hab : a ≤ b) (hb : b ≤ j) :
    (↑(b-a):ℝ) ≤ (visitInside ((range j).image x) (x a) (x b)).card := by
  have hsub : (Finset.Ico a b).image x ⊆ visitInside ((range j).image x) (x a) (x b) := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨hl,hr⟩ := mem_Ico.mp hi
    have hij := hr.trans_le hb
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_range.mpr hij),
      hx.mono.monotoneOn (hab.trans hb) hij.le hl,(hx.mono hij.le hb hr).le⟩
  have hh := card_le_card hsub
  rw [card_image_of_injOn (hx.mono.injOn.mono
    (show (↑(Finset.Ico a b) : Set ℕ) ⊆ Set.Iic j from
      fun _ h => (mem_Ico.mp h).2.le.trans hb)),Nat.card_Ico] at hh
  exact Nat.cast_le.mpr hh

theorem visitTurnCover.reset_charge (hc : visitTurnCover S l r v s R γ W N)
    (hs : (S ∩ Icc l r).Finite) (hg : 0 < γ)
    (hx : Route S l r x j) (ox : BestPath S (fee W id v) x j)
    (hy : Route S l r y m) (hab : a ≤ b) (hb : b ≤ j) (hcd : c ≤ d) (hd : d ≤ m)
    (hl : y c = x a) (hr : y d = x b)
    (ho : BestPath S (fee W id 0) (fun i => y (c+i)) (d-c))
    (hn : ¬ BestPath S (fee W id 0) (fun i => x (a+i)) (b-a)) :
    let A := N ∪ visitFaultTimes W s R x j ∪ visitFaultTimes W s R y m
    let count (U : Finset ℝ) := ((visitInside U (x a) (x b)).card:ℝ)
    γ ≤ count A * γ + (count ((range j).image x) + count ((range m).image y))*|v| := by
  intro A count
  rcases (visitInside A (x a) (x b)).eq_empty_or_nonempty with he|he
  · have hh (z) (hz : z ∈ A) : z < x a ∨ x b < z := by
      by_contra! h
      have hz' : z ∈ visitInside A (x a) (x b) := mem_filter.mpr ⟨hz,h⟩
      rw [he] at hz'
      exact notMem_empty _ hz'
    have hc₁ := hx.visit_reset_clean (a:=a) (N:=N) (W:=W) (s:=s) (R:=R) hb
      (fun z hz => hh z (mem_union_left _ hz))
    have hc₂ := hy.visit_reset_clean (a:=c) (N:=N) (W:=W) (s:=s) (R:=R) hd (by
      intro z hz
      rw [hl,hr]
      exact hh z ((mem_union.mp hz).elim
        (fun h => mem_union_left _ (mem_union_left _ h)) (mem_union_right _)))
    have h₁ := hx.visit_inside_card hab hb
    have h₂ := hy.visit_inside_card hcd hd
    rw [hl,hr] at h₂
    exact (hc.reset_price hs hg hx ox hab hb hcd hl hr hc₁ hc₂ ho hn).le.trans
      ((mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) (abs_nonneg v)).trans
        (le_add_of_nonneg_left (by unfold count; positivity)))
  have h₁ : 1 ≤ count A := Nat.one_le_cast.mpr (card_pos.mpr he)
  exact (le_mul_of_one_le_left hg.le h₁).trans (le_add_of_nonneg_right (by unfold count; positivity))

end OracleCount.GridCone
