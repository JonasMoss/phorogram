module
public import GridCounts.LongMean
import Mathlib.Tactic

/-! # Three cuts rule out a steep stretch inside a bin

For oracle/notes/ratio-one-general.md, §2. If all three cuts have small
contrast, both interior pieces have mean close to the whole-bin mean.
Only those pieces need to lie in the steep interval.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {u v t x y z d k A B δ : ℝ} {f : ℝ → ℝ}

private def residual (f : ℝ → ℝ) (u v t : ℝ) :=
  (∫ s in u..t, f s) - (t-u)*binMean f u v

private theorem residual_le (hf : ContinuousOn f (Icc u v)) (hu : u < t) (hv : t < v)
    (hw : v-u ≤ 1) (h : |binMean f u t - binMean f t v| ≤ k) :
    |residual f u v t| ≤ k := by
  have ht := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hf.mono (Icc_subset_Icc le_rfl hv.le)).intervalIntegrable_of_Icc hu.le)
    ((hf.mono (Icc_subset_Icc hu.le le_rfl)).intervalIntegrable_of_Icc hv.le)
  have hl := sub_pos.mpr hu
  have hr := sub_pos.mpr hv
  have hp := sub_pos.mpr (hu.trans hv)
  have he : residual f u v t = (t-u)*(v-t)/(v-u)*(binMean f u t - binMean f t v) := by
    unfold residual binMean
    rw [← ht]
    field_simp
    ring
  have hc : (t-u)*(v-t)/(v-u) ≤ 1 := by
    rw [div_le_one hp]
    exact (mul_le_of_le_one_right hl.le (by linarith)).trans (by linarith)
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < (t-u)*(v-t)/(v-u))]
  exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans h

private theorem piece_mean (hf : ContinuousOn f (Icc u v)) (hu : u < x) (hv : y < v)
    (hd : 0 < d) (hxy : x+d ≤ y) (hx : |residual f u v x| ≤ k)
    (hy : |residual f u v y| ≤ k) : |binMean f x y - binMean f u v| ≤ 2*k/d := by
  have hxy' : x < y := by linarith
  have ht := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hf.mono (Icc_subset_Icc le_rfl (hxy'.trans hv).le)).intervalIntegrable_of_Icc hu.le)
    ((hf.mono (Icc_subset_Icc hu.le hv.le)).intervalIntegrable_of_Icc hxy'.le)
  have he : (binMean f x y - binMean f u v)*(y-x) = residual f u v y - residual f u v x := by
    rw [sub_mul,binMean,div_mul_cancel₀ _ (sub_pos.mpr hxy').ne']
    unfold residual
    linarith only [ht]
  rw [le_div_iff₀ hd]
  calc
    _ ≤ |binMean f x y - binMean f u v| * (y-x) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = |residual f u v y - residual f u v x| := by
      rw [← he,abs_mul,abs_of_pos (sub_pos.mpr hxy')]
    _ ≤ _ := (abs_sub _ _).trans (by linarith only [hx,hy])

theorem SteepOn.three_cuts (hs : SteepOn A B δ f) (hf : ContinuousOn f (Icc u v))
    (hδ : 0 < δ) (hd : 0 < d) (hw : v-u ≤ 1)
    (hu : u < x) (hv : z < v) (ha : A ≤ x) (hb : z ≤ B)
    (hxy : x+d ≤ y) (hyz : y+d ≤ z)
    (hx : |binMean f u x - binMean f x v| ≤ k)
    (hy : |binMean f u y - binMean f y v| ≤ k)
    (hz : |binMean f u z - binMean f z v| ≤ k) :
    δ*d^2 ≤ 4*k := by
  have hxy' : x < y := by linarith
  have hyz' : y < z := by linarith
  have hx' := residual_le hf hu ((hxy'.trans hyz').trans hv) hw hx
  have hy' := residual_le hf (hu.trans hxy') (hyz'.trans hv) hw hy
  have hz' := residual_le hf ((hu.trans hxy').trans hyz') hv hw hz
  have hl := piece_mean hf hu (hyz'.trans hv) hd hxy hx' hy'
  have hr := piece_mean hf (hu.trans hxy') hv hd hyz hy' hz'
  rw [abs_sub_comm] at hr
  have hgap := (hs.mean_gap ha hxy' hyz' hb).trans
    ((abs_sub_le _ (binMean f u v) _).trans (add_le_add hl hr))
  have he : δ*d ≤ (2*k+2*k)/d := by
    rw [add_div]
    have hspan := mul_le_mul_of_nonneg_left (show 2*d ≤ z-x by linarith) hδ.le
    linarith only [hspan,hgap]
  linarith only [(le_div_iff₀ hd).mp he]

end OracleCount.GridCone
