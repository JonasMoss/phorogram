module
public import GridCounts.WindowAdjacent
import Mathlib.Tactic

/-! # What a single rejected split says about the true density

For oracle/notes/ratio-one-general.md, §2, long bins. At price zero,
the change in loss factors into two contrasts. A rejected split
bounds the true contrast in terms of the sampling and pilot errors.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {f q F : ℝ → ℝ} {u t v ε r : ℝ}

private theorem rejected_contrast {X Q P : ℝ} (h : Q^2 ≤ (X-Q)^2)
    (hx : |X-P| ≤ 2*ε) (hq : |Q-P| ≤ r) : |P| ≤ 2*ε+2*r := by
  have he : |Q| ≤ |X-Q| := by
    apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    rwa [sq_abs,sq_abs]
  have h₁ := abs_sub_le X P Q
  have h₂ := abs_sub_abs_le_abs_sub P Q
  rw [abs_sub_comm P Q] at h₁ h₂
  linarith only [he,hx,hq,h₁,h₂]

theorem long_split_bound (hut : u < t) (htv : t < v) (hq : ContinuousOn q (Icc u v))
    (h : histogramFee F q 0 u v ≤ histogramFee F q 0 u t + histogramFee F q 0 t v)
    (hl : |chordSlope F u t - binMean f u t| ≤ ε)
    (hr : |chordSlope F t v - binMean f t v| ≤ ε)
    (he : |(binMean q u t - binMean q t v) - (binMean f u t - binMean f t v)| ≤ r) :
    |binMean f u t - binMean f t v| ≤ 2*ε+2*r := by
  have hf := sub_nonpos.mpr h
  rw [histogramFee_merge F 0 hut htv hq,sub_zero] at hf
  have hp := div_pos (mul_pos (sub_pos.mpr hut) (sub_pos.mpr htv))
    (sub_pos.mpr (hut.trans htv))
  have hs := sub_nonpos.mp (nonpos_of_mul_nonpos_right hf hp)
  refine rejected_contrast hs ?_ he
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith only [hl,hr])

theorem BestPath.long_split {S : Set ℝ} {x : ℕ → ℝ} {j i : ℕ}
    (hx : BestPath S (histogramFee F q 0) x j) (hi : i < j) (ht : t ∈ S)
    (hut : x i < t) (htv : t < x (i+1)) (hq : ContinuousOn q (Icc (x i) (x (i+1))))
    (hl : |chordSlope F (x i) t - binMean f (x i) t| ≤ ε)
    (hr : |chordSlope F t (x (i+1)) - binMean f t (x (i+1))| ≤ ε)
    (he : |(binMean q (x i) t - binMean q t (x (i+1))) -
      (binMean f (x i) t - binMean f t (x (i+1)))| ≤ r) :
    |binMean f (x i) t - binMean f t (x (i+1))| ≤ 2*ε+2*r := by
  have hn := hx.two (Nat.lt_succ_self i) hi ht hut htv
  rw [pathCost_single] at hn
  exact long_split_bound hut htv hq hn hl hr he

end OracleCount.GridCone
