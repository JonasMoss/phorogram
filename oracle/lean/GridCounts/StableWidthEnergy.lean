module
public import GridCounts.TieMinimum
public import GridCounts.ConeLattice
public import GridCounts.PathEmpirical
import Mathlib.Tactic

/-! # The bridge energy of a near minimizer

For oracle/notes/ratio-one-general.md §8, zero-price stability.
Subtract the chord after rescaling to [0,1]. The change of the
quadratic edge cost telescopes to the quadratic cost of the entire
window. This removes the random terminal height from the bound.
-/

open Set MeasureTheory Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open scoped NNReal
open OracleCount.Penalised

def widthScaled (L : ℝ) (W : ℝ≥0 → ℝ) (t : ℝ) : ℝ := √L * W (t/L).toNNReal

variable {S : Set ℝ} {x : ℕ → ℝ} {j : ℕ} {a b L R : ℝ} {W : ℝ≥0 → ℝ}

private def correction (W : ℝ≥0 → ℝ) (t : ℝ) : ℝ := 2*W 1*W t.toNNReal - (W 1)^2*t

private theorem bridge_edge (hL : 0 < L) (hab : a < b) (W : ℝ≥0 → ℝ) :
    (bridgeAt W (b/L) - bridgeAt W (a/L))^2/(b/L-a/L) +
      (correction W (b/L) - correction W (a/L)) ≤
        fee (widthScaled L W) id 0 a b := by
  rw [fee,energy,targetBias_id hab,add_zero]
  refine le_add_of_le_of_nonneg (le_of_eq ?_) (by have := sub_pos.mpr hab; positivity)
  have hd := sub_pos.mpr hab
  simp only [bridgeAt,correction,widthScaled,← mul_sub (√L),mul_pow,sq_sqrt hL.le]
  rw [← sub_div b a L]
  field_simp
  ring

theorem Route.stable_bridge_energy (hx : Route S 0 L x j) (hL : 0 < L) (hR : L ≤ R)
    (hW : W 0 = 0)
    (hc : pathCost (fee (widthScaled L W) id 0) x 0 j ≤ fee (widthScaled L W) id 0 0 L + 1/4) :
    ∑ i ∈ Finset.range j,
      (bridgeAt W (x (i+1)/L) - bridgeAt W (x i/L))^2/(x (i+1)/L - x i/L)
        ≤ R^3/12 + 1/4 := by
  have he := Finset.sum_le_sum (s := Finset.range j) fun i hi =>
    bridge_edge hL (hx.inc i (Finset.mem_range.mp hi)) W
  rw [Finset.sum_add_distrib,Finset.sum_range_sub (fun i => correction W (x i/L)),
    hx.left,hx.right,Finset.range_eq_Ico] at he
  have h := he.trans hc
  rw [fee,energy,targetBias_id hL] at h
  simp only [widthScaled,correction,div_self hL.ne',zero_div,toNNReal_zero,
    toNNReal_one,hW,mul_zero,sub_zero,mul_pow,sq_sqrt hL.le,mul_div_cancel_left₀ _ hL.ne',
    ← Finset.range_eq_Ico] at h
  linarith only [h,pow_le_pow_left₀ hL.le hR 3]

end OracleCount.GridCone
