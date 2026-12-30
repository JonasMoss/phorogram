module
public import GridCounts.StableVisitClean
import Mathlib.Tactic

/-! # The signed difference on blocks of ordered runs

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Keep blocks only if each of their starts on either path has
the required number of ordered bins in front of it.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def visitOrdered (b : ℝ) (P r : ℕ) (W : ℝ → ℝ) (h : ℝ) (M : ℕ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m i : ℕ) : Prop :=
  visitClean b P r W h M x j y m i ∧ visitClean b P r W h M y m x j i

def visitOrderedSum (b : ℝ) (N F r : ℕ) (s A c η : ℝ) (W : ℝ → ℝ) (h : ℝ) (M : ℕ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  ∑ i ∈ visitCoherent b N F r s A c η x j y m with visitOrdered b (N*F) r W h M x j y m i,
    (visitLoad b (N*F) r y m i - visitLoad b (N*F) r x j i)

def visitOrderedError (b : ℝ) (P r : ℕ) (W : ℝ → ℝ) (h : ℝ) (M : ℕ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) (I : Finset ℕ) :=
  ∑ i ∈ I with ¬visitOrdered b P r W h M x j y m i,
    |visitLoad b P r y m i - visitLoad b P r x j i|

theorem visitOrderedSum_error {b s A c η h : ℝ} {N F r M : ℕ} {W : ℝ → ℝ}
    {x y : ℕ → ℝ} {j m : ℕ} :
    |visitCoherentSum b N F r s A c η x j y m - visitOrderedSum b N F r s A c η W h M x j y m| ≤
      visitOrderedError b (N*F) r W h M x j y m (visitCoherent b N F r s A c η x j y m) := by
  unfold visitCoherentSum visitOrderedSum visitOrderedError
  rw [← sum_filter_add_sum_filter_not _ (visitOrdered b (N*F) r W h M x j y m),add_sub_cancel_left]
  exact abs_sum_le_sum_abs _ _

theorem visitLoss_card (W : ℝ → ℝ) (h : ℝ) (M : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :
    ((visitLoss W h M x j y m).card:ℝ) =
      ((missedKnots x j y m).card:ℝ) - (orderedKnots W h M x j y m).card := by
  have hs : orderedKnots W h M x j y m ⊆ missedKnots x j y m := filter_subset _ _
  rw [visitLoss,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]

end OracleCount.GridCone
