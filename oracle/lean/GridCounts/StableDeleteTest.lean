module
public import GridCounts.StableMarkCost
import Mathlib.Tactic

/-! # Exceptional triples for the deletion test

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Account for short adjacent bins and turns close to either of the
two values at which deleting an interior knot preserves cost.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

open Finset

def deleteTest (W : ℝ → ℝ) (s d l p r : ℝ) : Prop :=
  p-l ≤ s ∨ r-p ≤ s ∨ abs (|edgeTurn W l p r| - (r-l)/2) ≤ d

def deleteExceptions (W : ℝ → ℝ) (s d : ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  (range (j-1)).filter fun i => deleteTest W s d (x i) (x (i+1)) (x (i+2))

variable {W : ℝ → ℝ} {x : ℕ → ℝ} {j : ℕ} {t a : ℝ}

theorem deleteExceptions_cover (ht : 0 < t)
    {P N : Finset ℕ}
    (hp : ∀ i < j-1, |edgeTurn W (x i) (x (i+1)) (x (i+2)) - (x (i+2)-x i)/2| ≤ a/t^2 → i ∈ P)
    (hn : ∀ i < j-1, |edgeTurn W (x i) (x (i+1)) (x (i+2)) + (x (i+2)-x i)/2| ≤ a/t^2 → i ∈ N) :
    (deleteExceptions W (a^2/t^2) (a/t^2) x j).card ≤
      P.card + N.card + 2*(markTiny t a x j).card := by
  let T := markTiny t a x j
  have hT (i : ℕ) (hi : i < j) (hw : x (i+1)-x i ≤ a^2/t^2) : i ∈ T :=
    mem_filter.mpr ⟨mem_range.mpr hi,(le_div_iff₀ (by positivity)).mp hw⟩
  have hs : deleteExceptions W (a^2/t^2) (a/t^2) x j ⊆ P ∪ N ∪ (T ∪ T.image Nat.pred) := by
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    have hij := mem_range.mp hi
    rcases h with hl|hr|h
    · exact mem_union_right _ (mem_union_left _ (hT i (by omega) hl))
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
        ⟨i+1,hT (i+1) (by omega) hr,rfl⟩))
    apply Finset.mem_union_left
    rcases le_total 0 (edgeTurn W (x i) (x (i+1)) (x (i+2))) with hv|hv
    · rw [abs_of_nonneg hv] at h
      exact mem_union_left _ (hp i hij h)
    · rw [abs_of_nonpos hv,sub_eq_add_neg,← neg_add,abs_neg] at h
      exact mem_union_right _ (hn i hij h)
  rw [two_mul]
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
    (Finset.card_union_le _ _) ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_image_le _))))

end OracleCount.GridCone
