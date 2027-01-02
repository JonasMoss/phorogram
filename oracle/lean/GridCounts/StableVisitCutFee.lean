module
public import GridCounts.StableVisitCut
public import GridCounts.StableVisitSignedSplit
public import GridCounts.StableVisitNestedFee
public import GridCounts.StableVisitTurnLoss
import Mathlib.Tactic

/-! # The price of an actual crossing

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The cut costs at most a quarter of the section price unit. The
width ratio matters only when the competing price is positive.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {W V : ℝ → ℝ} {a b c d p v z : ℝ}

theorem visitInterleave.fee_bound (h : visitInterleave W p v a b c d)
    (hf : splitGain (b-a) (c-b) |edgeTurn W a b c| ≤ max p 0)
    (hg : splitGain (c-b) (d-c) |edgeTurn W b c d| ≤ max p 0) :
    visitCrossFee (fee W id p) a c b d ≤ v/4 := by
  obtain ⟨ha,hb,hc,ht,hs⟩ := h
  have hh := visit_turn_loss (sub_pos.mpr ha) (sub_pos.mpr hb) (sub_pos.mpr hc)
    (abs_nonneg _) (abs_nonneg _) (le_max_right p 0) hf hg
  have he : crossGain (b-a) (c-b) (d-c) |edgeTurn W a b c| |edgeTurn W b c d| =
      crossGain (b-a) (c-b) (d-c) (edgeTurn W a b c) (edgeTurn W b c d) := by
    unfold crossGain
    rw [sq_abs,sq_abs,mul_assoc 2,← abs_mul,abs_of_nonneg (edgeTurn_cross ha hb hc hs),
      mul_assoc 2]
  rw [he,← fee_crossGain W ha hb hc] at hh
  unfold visitCrossFee
  unfold fee at hh ⊢
  linarith only [hh,ht]

variable {S : Set ℝ} {x y : ℕ → ℝ} {j m i l : ℕ} {e f : ℝ}

theorem visitCut.fee_bound (h : visitCut V p v (x i) (x (i+1)) (y l) (y (l+1)))
    (hv : 0 < v) (hx : BestPath S (fee W id 0) x j) (hy : BestPath S (fee V id p) y m)
    (hi : i < j) (hl : l < m)
    (ha : V (x i) = W (x i) - (e + f*x i))
    (hb : V (x (i+1)) = W (x (i+1)) - (e + f*x (i+1)))
    (hc : V (y l) = W (y l) - (e + f*y l))
    (hd : V (y (l+1)) = W (y (l+1)) - (e + f*y (l+1))) :
    visitCrossFee (fee V id p) (x i) (x (i+1)) (y l) (y (l+1)) ≤ v/4 := by
  have hs (t : ℝ) : V t = V t - (0 + 0*t) := by ring
  have hz : (0:ℝ) ≤ v/4 := by positivity
  rcases h with h|h|h|h|⟨s,hw,h₁,h₂,h₃,h₄⟩|⟨s,hw,h₁,h₂,h₃,h₄⟩
  · unfold visitCrossFee
    rw [h,add_comm,sub_self]
    exact hz
  · unfold visitCrossFee
    rw [h,sub_self]
    exact hz
  · exact h.fee_bound ((hx.visit_split hi (hy.mem l hl.le) h.1 h.2.1 ha hc hb).trans
      (le_max_right _ _)) ((hy.visit_split hl (hx.mem _ hi) h.2.1 h.2.2.1 (hs _) (hs _)
        (hs _)).trans (le_max_left _ _))
  · rw [visit_fee_symm]
    exact h.fee_bound ((hy.visit_split hl (hx.mem i hi.le) h.1 h.2.1 (hs _) (hs _)
      (hs _)).trans (le_max_left _ _)) ((hx.visit_split hi (hy.mem _ hl) h.2.1 h.2.2.1
        ha hd hb).trans (le_max_right _ _))
  · exact (visit_nested_fee p (sub_pos.mp (hw.trans_le h₁)) (sub_pos.mp (hw.trans_le h₂))
      (sub_pos.mp (hw.trans_le h₃)) h₄).trans hz
  rw [visit_fee_symm]
  exact (visit_nested_fee p (sub_pos.mp (hw.trans_le h₁)) (sub_pos.mp (hw.trans_le h₂))
    (sub_pos.mp (hw.trans_le h₃)) h₄).trans hz

end OracleCount.GridCone
