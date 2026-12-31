module
public import GridCounts.StableVisitDomination
public import GridCounts.StableVisitRatio
public import GridCounts.StableVisitSparse
import Mathlib.Tactic

/-! # Comparing multiplicities in equal neighborhoods

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The ratio test centers both counts at the same rival start. A single
set of reference knots pays for all centers with a large forward ratio.
A reverse ratio needs only the geometry of intervals.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def visitExceptions (Z r C : ℝ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (range m).filter fun i =>
    let A := visitMultiplicity Z (y i) x j
    let B := visitMultiplicity Z (y i) y m
    B < r ∨ C*A < B ∨ C*B < A

theorem visitDomination.multiplicity {S : Set ℝ} {x y : ℕ → ℝ} {j m : ℕ}
    {L b K e Z C r : ℝ} (h : visitDomination x j y m b K e)
    (hx : Route S 0 L x j) (hy : Route S 0 L y m) (hZ : 0 < Z) (hb : b ≤ Z)
    (hK : 0 < K) (hC : 0 < C) (hs : ((sparseVisitStarts (2*Z) r y m).card:ℝ) ≤ e) :
    ((visitExceptions (2*Z) r C x j y m).card:ℝ) ≤ 2*e + K + 5*(K*m+j)/C := by
  let I := excessVisits Z C x j y m
  let J := scarceVisits Z C x j y m
  let U := sparseVisitStarts (2*Z) r y m
  have hsub : visitExceptions (2*Z) r C x j y m ⊆ U ∪ (I ∪ J) := by
    intro i hi
    obtain ⟨hi,h'⟩ := mem_filter.mp hi
    rcases h' with h'|h'|h'
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_lt
        (mem_range.mp hi)),h'⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hi,h'⟩))
    exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hi,h'⟩))
  obtain ⟨V,hv,hc⟩ := hy.visit_ratio x j hZ hC
  have h₁ : (I.card:ℝ) ≤ e + K*V.card :=
    h I V (filter_subset _ _) (fun i hi s hs hl => hv i hi s hs (hl.trans hb))
  have h₂ : C*(J.card:ℝ) ≤ 5*(j:ℝ) := hy.visit_reverse_ratio hx hZ hC
  have hsum := (card_le_card hsub).trans
    ((card_union_le U (I ∪ J)).trans (Nat.add_le_add_left (card_union_le I J) _))
  have hsum' := Nat.cast_le (α:=ℝ) |>.mpr hsum
  rw [Nat.cast_add,Nat.cast_add] at hsum'
  refine hsum'.trans ?_
  rw [← sub_le_iff_le_add',le_div_iff₀ hC]
  change (U.card:ℝ) ≤ e at hs
  linarith only [mul_le_mul_of_nonneg_right hs hC.le,mul_le_mul_of_nonneg_right h₁ hC.le,
    mul_le_mul_of_nonneg_left hc hK.le,h₂]

end OracleCount.GridCone
