module
public import GridCounts.StableVisitApartError
public import GridCounts.StableVisitFlagBlocks
import Mathlib.Tactic

/-! # Count error after discarding marked blocks

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The separated blocks have bounded weight, so removing all blocks
incident with a marked bin costs at most a fixed multiple of the mark count.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def visitClear (b : ℝ) (P r : ℕ) (W : ℝ → ℝ) (D K : ℝ) (Q : BinTest)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m i : ℕ) : Prop :=
  visitSeparate b P r W D K x j y m i ∧
    visitUnmarked b P r Q W x j i ∧ visitUnmarked b P r Q W y m i

theorem visit_clean_error {b D K : ℝ} {P r j m : ℕ} {W : ℝ → ℝ} {Q : BinTest}
    {x y : ℕ → ℝ} (hK : 0 < K) (I : Finset ℕ) :
    (∑ i ∈ I with ¬visitClear b P r W D K Q x j y m i,
      |visitLoad b P r y m i - visitLoad b P r x j i|) ≤
      visitApartError b P r W D K x j y m I +
      K*(4+2*((ruleMarks Q W x j).card:ℝ)+2*((ruleMarks Q W y m).card:ℝ)) := by
  refine le_trans ?_ (add_le_add le_rfl (visitUnmarked_loss (b:=b) (P:=P) (r:=r) hK I))
  unfold visitApartError
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h₁ : 0 ≤ visitLoad b P r x j i := Nat.cast_nonneg _
  have h₂ : 0 ≤ visitLoad b P r y m i := Nat.cast_nonneg _
  have hw : 0 ≤ visitWeight b P r x j y m i := add_nonneg h₁ h₂
  by_cases hs : visitSeparate b P r W D K x j y m i
  · rw [ite_eq_right (not_not.mpr hs),zero_add]
    by_cases hc : visitClear b P r W D K Q x j y m i
    · rw [ite_eq_right (not_not.mpr hc)]
      exact ite_nonneg hw le_rfl
    rw [ite_eq_left hc,ite_eq_left (And.intro hs.1 (fun hu => hc ⟨hs,hu⟩))]
    unfold visitWeight
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂]
  have hc : ¬visitClear b P r W D K Q x j y m i := fun h => hs h.1
  rw [ite_eq_left hc,ite_eq_left hs]
  exact le_add_of_nonneg_right (ite_nonneg hw le_rfl)

end OracleCount.GridCone
