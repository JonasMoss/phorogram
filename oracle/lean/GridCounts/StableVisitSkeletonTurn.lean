module
public import GridCounts.StableMark
public import GridCounts.StableVariation
import Mathlib.Tactic

/-! # Sharp turn bound for any three retained knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Merging two consecutive edges changes each slope by at most half
the width of the other edge. Thus the turn bound between adjacent
edges survives the removal of any number of intermediate knots.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem visit_merge_slopes {W : ℝ → ℝ} {a b c : ℝ} (ha : a < b) (hb : b < c)
    (ht : |edgeTurn W a b c| ≤ (c-a)/2) :
    |edgeSlope W b c - edgeSlope W a c| ≤ (b-a)/2 ∧
    |edgeSlope W a c - edgeSlope W a b| ≤ (c-b)/2 := by
  have h₁ := sub_pos.mpr ha
  have h₂ := sub_pos.mpr hb
  have h₃ := sub_pos.mpr (ha.trans hb)
  have he : edgeSlope W b c - edgeSlope W a c = (b-a)/(c-a) * edgeTurn W a b c ∧
      edgeSlope W a c - edgeSlope W a b = (c-b)/(c-a) * edgeTurn W a b c := by
    unfold edgeTurn edgeSlope
    constructor <;> field_simp <;> ring
  rw [he.1,he.2,abs_mul,abs_mul,abs_of_pos (div_pos h₁ h₃),abs_of_pos (div_pos h₂ h₃)]
  constructor
  · refine (mul_le_mul_of_nonneg_left ht (div_pos h₁ h₃).le).trans_eq ?_
    field_simp
  · refine (mul_le_mul_of_nonneg_left ht (div_pos h₂ h₃).le).trans_eq ?_
    field_simp

theorem BestPath.visit_skeleton_turn {S : Set ℝ} {W : ℝ → ℝ} {x : ℕ → ℝ} {j a b c : ℕ}
    (ox : BestPath S (fee W id 0) x j) (ha : a < b) (hb : b < c) (hc : c ≤ j) :
    |edgeTurn W (x a) (x b) (x c)| ≤ (x c-x a)/2 := by
  rcases (show a+1 ≤ b from ha).eq_or_lt with rfl|ha'
  · rcases (show a+2 ≤ c from hb).eq_or_lt with rfl|hb'
    · exact (ox.turn_le_avg hc).trans_eq (by ring)
    have h₁ := ox.turn_le_avg (show a+2 ≤ j by omega)
    have h₂ := ox.visit_skeleton_turn (show a+1 < a+2 by omega) hb' hc
    have hm := (visit_merge_slopes (ox.inc _ (by omega : a+1 < j)) (ox.mono hb' hc) h₂).2
    unfold edgeTurn at h₁ ⊢
    exact (abs_sub_le _ (edgeSlope W (x (a+1)) (x (a+2))) _).trans
      (by linarith only [h₁,hm])
  · have h₁ := ox.visit_skeleton_turn (Nat.lt_succ_self a) ha' (hb.le.trans hc)
    have h₂ := ox.visit_skeleton_turn ha' hb hc
    have hm := (visit_merge_slopes (ox.inc a (by omega)) (ox.mono ha' (hb.le.trans hc)) h₁).1
    unfold edgeTurn at h₂ ⊢
    exact (abs_sub_le _ (edgeSlope W (x (a+1)) (x b)) _).trans
      (by linarith only [h₂,hm])
termination_by c-a
decreasing_by all_goals omega

end OracleCount.GridCone
