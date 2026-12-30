module
public import GridCounts.StableVisitCutFee
public import GridCounts.StableVisitTurnSmall
public import GridCounts.StableVisitRimBin
import Mathlib.Tactic

/-! # Height control for a costly crossing

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
For a cut with positive cost the nonnegative mixed term leaves
each height error bounded in terms of just the two edge widths.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {W V : ℝ → ℝ} {a b c d p v s u e f D : ℝ}

theorem visit_interleave_small (ha : a < b) (hb : b < c) (hc : c < d)
    (hs : 0 ≤ (V b - splitChord V b a c)*(V c - splitChord V c b d))
    (hl : c-a ≤ D) (hr : d-b ≤ D) (hp : 0 ≤ visitCrossFee (fee V id p) a c b d) :
    (b-a)*(c-b)/(b-a+(c-b))*|edgeTurn V a b c| ≤ 2*D^2 ∧
    (c-b)*(d-c)/(c-b+(d-c))*|edgeTurn V b c d| ≤ 2*D^2 := by
  have hg : crossGain (b-a) (c-b) (d-c) |edgeTurn V a b c| |edgeTurn V b c d| ≤ 0 := by
    have he := fee_crossGain V ha hb hc
    unfold crossGain at he ⊢
    rw [sq_abs,sq_abs,mul_assoc 2,← abs_mul,abs_of_nonneg (edgeTurn_cross ha hb hc hs),
      ← mul_assoc 2,← he]
    unfold visitCrossFee at hp
    unfold fee at hp ⊢
    linarith only [hp]
  constructor
  · exact visit_turn_small (sub_pos.mpr ha) (sub_pos.mpr hb) (sub_pos.mpr hc)
      (abs_nonneg _) (abs_nonneg _) (by linarith only [hl]) (by linarith only [hr]) hg
  rw [crossGain_symm] at hg
  rw [mul_comm (c-b),add_comm (c-b)]
  exact visit_turn_small (sub_pos.mpr hc) (sub_pos.mpr hb) (sub_pos.mpr ha)
    (abs_nonneg _) (abs_nonneg _) (by linarith only [hr]) (by linarith only [hl]) hg

end OracleCount.GridCone
